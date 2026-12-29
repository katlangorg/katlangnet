#requires -Version 7.4
[CmdletBinding()]
param([Parameter(Mandatory)][string]$ToolDir, [switch]$Fresh, [switch]$ReplayOnly)

$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
. "$PSScriptRoot/ProofInventory.ps1"
& "$PSScriptRoot/Extract.ps1" -ToolDir $ToolDir
$proofs = Join-Path (Split-Path -Parent $PSScriptRoot) 'proofs'
$previousCI = $env:CI
$previousCache = $env:MATHLIB_NO_CACHE_ON_UPDATE
Push-Location $proofs
try {
    if ((Get-Content 'lean-toolchain' -Raw).Trim() -cne 'leanprover/lean4:v4.36.0') { throw 'Unexpected Lean toolchain' }
    $version = lean --version
    if ($LASTEXITCODE -or $version -notmatch '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9') { throw "Unexpected Lean $version" }
    $lockHash = (Get-FileHash 'lake-manifest.json').Hash
    $lock = Get-Content 'lake-manifest.json' -Raw | ConvertFrom-Json
    $pins = @{
        aeneas = '95baf674552ed4872d51d1ca54966d9a12cb8eaf'
        katlang = 'c7bf4f8a3ac3b38305fde200cc176287e0d3d4b5'
        mathlib = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
    }
    foreach ($pkg in $lock.packages) {
        if ($pkg.type -ne 'git' -or $pkg.rev -cnotmatch '^[0-9a-f]{40}$') { throw "Unpinned package $($pkg.name)" }
        if ($pkg.name -ceq 'katlang') {
            if ($pkg.inputRev -cne $pins.katlang -or $pkg.subDir -cne 'lean' -or
                $pkg.url -cne 'https://github.com/katlangorg/katlangnet.git') { throw 'Unexpected KatLang dependency' }
        }
        if ($pins.ContainsKey($pkg.name)) {
            if ($pkg.rev -cne $pins[$pkg.name]) { throw "Unexpected revision for $($pkg.name)" }
            $pins.Remove($pkg.name)
        }
        $dir = Join-Path '.lake/packages' $pkg.name
        $head = git -C $dir rev-parse HEAD
        if ($LASTEXITCODE -or $head -cne $pkg.rev) { throw "Resolve the locked dependency $($pkg.name) first" }
        $dirty = git -c core.autocrlf=false -c core.longpaths=true -C $dir status --porcelain --untracked-files=all
        if ($LASTEXITCODE -or $dirty) { throw "Modified dependency $($pkg.name)" }
    }
    if ($pins.Count -ne 0) { throw 'Missing required Lake packages' }
    if ((Get-Content '.lake/packages/aeneas/charon-pin' -Tail 1).Trim() -cne 'f8b1659f26417a745ee187003f862de338cf89a4') {
        throw 'The pinned backend requires a different Charon'
    }

    $env:CI = 'true'
    $env:MATHLIB_NO_CACHE_ON_UPDATE = '1'
    $options = @('--no-cache','--rehash')
    if ($Fresh) {
        # The only override is a new, empty root output directory. The pinned
        # dependency worktrees, package config and lock stay where they are.
        $replay = [IO.Directory]::CreateTempSubdirectory('katlang-replay-').FullName
        $build = Join-Path $replay 'build'
        $config = Join-Path $replay 'lakefile.toml'
        $setting = 'buildDir = ' + ($build.Replace('\', '/') | ConvertTo-Json -Compress)
        [IO.File]::WriteAllText($config, $setting + [Environment]::NewLine + (Get-Content 'lakefile.toml' -Raw))
        $options += @('-f', $config)
        Write-Output "Fresh root build $build"
    }
    lake @options build KatLangRust 2>&1 | ForEach-Object { "$_" } | Tee-Object -Variable messages
    $code = $LASTEXITCODE
    if ($code) { throw "Rust correspondence checks failed ($code)" }
    if ($Fresh) {
        $lib = Join-Path $build 'lib/lean'
        $sources = @(Get-ChildItem 'Proofs','Relations','Generated' -Recurse -File -Filter '*.lean') + @(Get-Item 'KatLangRust.lean')
        foreach ($file in $sources) {
            $module = [IO.Path]::ChangeExtension([IO.Path]::GetRelativePath($proofs, $file.FullName), 'olean')
            if (!(Test-Path -LiteralPath (Join-Path $lib $module) -PathType Leaf)) { throw "No fresh build for $module" }
        }
        Write-Output "Freshly built $($sources.Count) local modules"
    }
    if ((Get-FileHash 'lake-manifest.json').Hash -ne $lockHash) { throw 'The proof lock changed' }
    $warnings = @($messages -match '^warning:')
    if ($warnings.Count) {
        throw 'Unexpected Lean warning. Review the proof package and its dependencies.'
    }
    Write-Output "Lean build warnings $($warnings.Count)"

    Assert-ProofInventory -Messages $messages
    $argsForClaims = @('-X', 'utf8', '-B', (Join-Path $PSScriptRoot 'ClaimSurface.py'))
    $argsForGoals = @('-X', 'utf8', '-B', (Join-Path $PSScriptRoot 'GoalSurface.py'))
    if ($Fresh) {
        $argsForClaims += @('--library', $lib)
        $argsForGoals += @('--library', $lib, '--controls')
        & "$PSScriptRoot/Test-ProofAudit.ps1" -Library $lib
        & "$PSScriptRoot/Test-Completion.ps1"
    }
    lake env python @argsForClaims
    if ($LASTEXITCODE) { throw "M3 statement and definition check failed ($LASTEXITCODE)" }
    lake env python @argsForGoals
    if ($LASTEXITCODE) { throw "M4 statement and definition check failed ($LASTEXITCODE)" }
    Assert-M4Completion -Messages $messages -ReplayOnly:$ReplayOnly
} finally {
    $env:CI = $previousCI
    $env:MATHLIB_NO_CACHE_ON_UPDATE = $previousCache
    Pop-Location
}
