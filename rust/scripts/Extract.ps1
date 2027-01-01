#requires -Version 7.4
[CmdletBinding()]
param(
    [Parameter(Mandatory)][string]$ToolDir,
    [switch]$Regenerate
)

$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
. "$PSScriptRoot/Pins.ps1"
$rust = Split-Path -Parent $PSScriptRoot
$kernel = Join-Path $rust 'katlang-kernel'
$ToolDir = (Resolve-Path -LiteralPath $ToolDir).Path
foreach ($file in $Tools.Keys) {
    if ((Get-FileHash -LiteralPath (Join-Path $ToolDir $file)).Hash -ne $Tools[$file]) {
        throw "Unexpected Windows bundle file $file"
    }
}

# Check the actual inputs to Cargo. The two compilers expose different reserved
# cfg values. Seven modules have out-of-line unit tests, which are absent on
# both production paths. No production item may select behavior by cfg.
$overrides = Get-ChildItem Env: | Where-Object Name -Match '^(?:RUSTC(?:_.*)?|RUSTFLAGS|RUSTDOCFLAGS|CARGO_(?:ENCODED_RUSTFLAGS|BUILD_.*|PROFILE_.*|TARGET_.*_RUSTFLAGS)|CHARON_.*)$'
if ($overrides) { throw "Unset compiler overrides for replay ($($overrides.Name -join ', '))" }
$cargoHome = if ($env:CARGO_HOME) { $env:CARGO_HOME } else { Join-Path $HOME '.cargo' }
$configDirs = @($cargoHome)
for ($dir = Get-Item -LiteralPath $kernel; $null -ne $dir; $dir = $dir.Parent) {
    $configDirs += Join-Path $dir.FullName '.cargo'
}
foreach ($dir in $configDirs) {
    foreach ($name in 'config','config.toml') {
        if (Test-Path -LiteralPath (Join-Path $dir $name)) { throw "Review Cargo overrides in $dir/$name before extraction" }
    }
}
$tested = 'admission','evaluation','exposure','materialization','projection','reports','structure'
$gate = '(?m)^#\[cfg\(test\)\]\r?\nmod tests;\r?$'
$files = @{}
foreach ($src in Get-ChildItem "$kernel/src" -Recurse -Filter '*.rs') {
    $files[[IO.Path]::GetRelativePath("$kernel/src", $src.FullName).Replace('\', '/')] = $src
}
$units = @($files.Keys | Where-Object { $_ -cmatch '(?:^|/)tests\.rs$' } | Sort-Object -CaseSensitive)
if (($units -join ' ') -cne ($tested.ForEach({ "$_/tests.rs" }) -join ' ')) { throw "Unexpected unit tests ($units)" }
foreach ($path in $files.Keys | Sort-Object -CaseSensitive) {
    $src = $files[$path]
    $code = Get-Content $src -Raw
    if ($path -cin $tested.ForEach({ "$_.rs" })) {
        if ([regex]::Matches($code, $gate).Count -ne 1) { throw "Expected one unit test module in $src" }
        $code = $code -creplace $gate, ''
    }
    # include is also an ordinary method name in the written-count pass.
    # A macro invocation requires ! and may use any delimiter.
    if ($code -match '\b(?:cfg|cfg_attr|target_feature)\s*\(|\b(?:cfg|include|include_bytes|include_str|env|option_env)\s*!|#\s*!?\s*\[\s*path\s*=') {
        throw "Conditional or external source in $src needs a new extraction review"
    }
}
foreach ($tc in $Compilers.Keys) {
    $version = rustup run $tc rustc -vV
    if ($LASTEXITCODE -or "commit-hash: $($Compilers[$tc])" -cnotin $version -or
        "host: $Target" -cnotin $version) { throw "Unexpected rustc for $tc" }
    $cfg = rustup run $tc rustc --target $Target --print cfg
    if ($LASTEXITCODE -or 'target_pointer_width="64"' -cnotin $cfg) { throw "Unexpected target width for $tc" }
    Write-Output "$($version[0]) $Target, 64-bit, no features"
}

$oldToolchain = $env:RUSTUP_TOOLCHAIN
$oldTarget = $env:CARGO_TARGET_DIR
$scratch = [IO.Directory]::CreateTempSubdirectory('katlang-extract-').FullName
Push-Location $kernel
try {
    $env:RUSTUP_TOOLCHAIN = $Stable
    & "$PSScriptRoot/Check-Workspace.ps1"
    $env:RUSTUP_TOOLCHAIN = $Nightly
    $sources = Get-ChildItem -LiteralPath (Join-Path $kernel 'src') -File -Recurse -Filter '*.rs' |
        ForEach-Object { [IO.Path]::GetRelativePath($rust, $_.FullName).Replace('\', '/') } |
        Sort-Object -CaseSensitive
    foreach ($inputFile in (@('Cargo.toml','Cargo.lock','katlang-kernel/Cargo.toml') + $sources)) {
        Write-Output "$inputFile SHA-256 $((Get-FileHash -LiteralPath (Join-Path $rust $inputFile)).Hash)"
    }
    $generated = Join-Path $rust 'proofs' 'Generated'
    $name = 'KatlangKernel.lean'
    foreach ($profile in 'dev','release') {
        $out = New-Item -ItemType Directory -Path (Join-Path $scratch $profile)
        $env:CARGO_TARGET_DIR = Join-Path $out 'target'
        $llbc = Join-Path $out 'katlang_kernel.llbc'
        $cargoArgs = @('--locked', '--lib', '--target', $Target, '--profile', $profile)
        & "$ToolDir/charon.exe" cargo --preset=aeneas --sysroot default --abort-on-error --error-on-warnings --dest-file $llbc -- @cargoArgs
        if ($LASTEXITCODE -or !(Test-Path -LiteralPath $llbc)) { throw "Charon failed in $profile" }
        $doc = Get-Content -Raw -LiteralPath $llbc | ConvertFrom-Json -AsHashtable -Depth 500
        $unit = $doc.translated
        if ($doc.has_errors -or $doc.charon_version -cne '0.1.329' -or
            $unit.crate_name -cne 'katlang_kernel' -or $unit.preset -cne 'Aeneas' -or
            $unit.target_information.Count -ne 1 -or $unit.target_information[0].key -cne $Target -or
            $unit.target_information[0].value.target_pointer_size -ne 8 -or !$unit.runtime_checks.overflow_checks) {
            throw "Unexpected LLBC configuration in $profile"
        }
        $entries = foreach ($fn in $unit.fun_decls) {
            if (!$fn -or !$fn.item_meta.is_local) { continue }
            if ($fn.item_meta.has_errors -or $fn.item_meta.is_extern -or
                $fn.item_meta.opacity -ne 'Transparent' -or !$fn.body.Structured) {
                throw 'Expected a translated body for every local Rust function'
            }
            $last = $fn.item_meta.name[-1]
            $destructor = $last.Contains('Builtin') -and $last.Builtin[0] -ceq 'DropGlue'
            if ($fn.signature.is_unsafe -ne $destructor -or $fn.signature.is_variadic -or
                $fn.signature.abi -cne 'Rust') { throw 'Unexpected LLBC function signature' }
            $parts = foreach ($part in $fn.item_meta.name) {
                if ($part.Contains('Ident')) { $part.Ident[0] }
                elseif ($part.Contains('Builtin')) { $part.Builtin[0] }
                elseif (!$part.Contains('Impl')) { throw 'Unknown LLBC name component' }
            }
            if ($parts[0] -cne 'katlang_kernel') { throw 'Unexpected local crate' }
            ($parts | Select-Object -Skip 1) -join '.'
        }
        # Include every occurrence, even for identically named methods,
        # compiler-generated destructors, clones and promoted constants.
        $sorted = [string[]]$entries
        [Array]::Sort($sorted, [StringComparer]::Ordinal)
        $expected = Get-Content -LiteralPath "$PSScriptRoot/KernelFunctions.txt"
        $names = $sorted -join ','
        if (!$sorted.Count -or $names -cne ($expected -join ',')) {
            throw "Review extraction and theorem coverage for [$names]"
        }
        Write-Output "$profile LLBC ($names) $($unit.runtime_checks | ConvertTo-Json -Compress)"
        # Array.make checks the 760 UCD cuts in the generated file itself.
        & "$ToolDir/aeneas.exe" -backend lean -sequential -abort-on-error -warnings-as-errors -no-progress-bar -max-recdepth 8192 -max-heartbeats 4000000 -loops-to-rec -dest $out.FullName $llbc
        if ($LASTEXITCODE) { throw "Aeneas failed in $profile" }
        $files = @(Get-ChildItem -LiteralPath $out -Filter '*.lean' -File)
        if ($files.Count -ne 1 -or $files[0].Name -cne $name) { throw "Unexpected extraction output in $profile" }
        $model = $files[0].FullName
        if (Select-String -LiteralPath $model -Pattern '\b(axiom|opaque|extern|sorry|admit|unsafe)\b') {
            throw 'Unexpected external declaration or missing body in the extracted kernel'
        }
        $hash = (Get-FileHash -LiteralPath $model).Hash
        Write-Output "$profile $name SHA-256 $hash"
        if ($profile -eq 'dev') { $devHash = $hash }
        elseif ($hash -ne $devHash) { throw 'Release and dev translations differ' }
    }

    if ($Regenerate) {
        New-Item -ItemType Directory -Force -Path $generated | Out-Null
        Copy-Item -LiteralPath $model -Destination (Join-Path $generated $name)
    }
    if (!(Test-Path -LiteralPath $generated -PathType Container)) {
        throw 'Missing generated Lean directory. Regenerate explicitly.'
    }
    $checked = @(Get-ChildItem -LiteralPath $generated -Recurse -File -Force)
    if ($checked.Count -ne 1 -or $checked[0].FullName -cne (Join-Path $generated $name) -or
        (Get-FileHash $checked[0]).Hash -ne $devHash) {
        throw 'Missing, stale or extra generated Lean. Review the inputs, then regenerate explicitly.'
    }
} finally {
    Pop-Location
    $env:RUSTUP_TOOLCHAIN = $oldToolchain
    $env:CARGO_TARGET_DIR = $oldTarget
    $path = (Resolve-Path -LiteralPath $scratch).Path
    if ($path -eq $scratch -and (Split-Path $path -Parent) -eq [IO.Path]::TrimEndingDirectorySeparator([IO.Path]::GetTempPath()) -and
        (Split-Path $path -Leaf) -like 'katlang-extract-*') {
        Remove-Item -LiteralPath $path -Recurse -Force
    }
}
