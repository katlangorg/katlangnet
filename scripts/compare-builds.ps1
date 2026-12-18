# Run in a fresh pwsh process. Exit 0 identical, 1 different, 2 not comparable.
[CmdletBinding()]
param(
    [Parameter(Mandatory)][string]$Before,
    [string]$After,
    [string[]]$Forms = @('plain', 'module', 'wrapped'),
    [string[]]$Folders = @()
)

$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
$root = (Resolve-Path (Join-Path $PSScriptRoot '..')).Path
$name = "compare-$([guid]::NewGuid().ToString('N'))"
$out = [IO.Path]::GetFullPath((Join-Path $root "artifacts/validation/$name"))
$timer = [Diagnostics.Stopwatch]::StartNew()
$exitCode = 2
$temp = $null
$workingBuild = $null
$savedEnv = @{}

function Set-ProcessEnv([string]$key, $value) {
    if (-not $savedEnv.ContainsKey($key)) {
        $savedEnv[$key] = [Environment]::GetEnvironmentVariable($key, 'Process')
    }
    if ($null -eq $value) {
        Remove-Item -LiteralPath "Env:$key" -ErrorAction SilentlyContinue
    } else {
        [Environment]::SetEnvironmentVariable($key, [string]$value, 'Process')
    }
}

function Build-ComparisonReader([string]$side, [string]$revision) {
    $source = $root
    if ($revision) {
        $commit = git -C $root rev-parse --verify --end-of-options "$revision^{commit}"
        if ($LASTEXITCODE -ne 0) { throw "Cannot resolve $revision" }
        $zip = Join-Path $temp "$side.zip"
        git -C $root archive --format=zip --output=$zip $commit
        if ($LASTEXITCODE -ne 0) { throw "Cannot export $commit" }
        $source = Join-Path $temp $side
        [IO.Compression.ZipFile]::ExtractToDirectory($zip, $source)
    } else {
        $head = git -C $root rev-parse HEAD
        if ($LASTEXITCODE -ne 0) { throw 'Cannot resolve HEAD' }
        $commit = "working tree at $head"
    }

    "$side $commit" | Tee-Object -FilePath "$out/revisions.txt" -Append | Out-Host
    # The corpus owners locate their revision above the test output directory.
    $build = [IO.Path]::GetFullPath((Join-Path $source "artifacts/validation/$name/$side-build"))
    if (-not $revision) { $script:workingBuild = $build }
    $targets = Join-Path $root 'dotnet/tools/BuildComparison/BuildComparison.targets'
    $project = Join-Path $source 'dotnet/tests/KatLang.Tests/KatLang.Tests.csproj'
    dotnet build $project -c Release --artifacts-path $build -p:UseSharedCompilation=false `
        "-p:CustomAfterMicrosoftCommonTargets=$targets" *> "$out/build-$side.log"
    if ($LASTEXITCODE -ne 0) { throw "Build failed. See $out/build-$side.log" }
    return Join-Path $build 'bin/KatLang.Tests/release/KatLang.Tests.dll'
}

try {
    New-Item -ItemType Directory -Path $out | Out-Null
    Write-Host "Reports in $out"
    $temp = [IO.Directory]::CreateTempSubdirectory('katlang-compare-').FullName
    foreach ($item in Get-ChildItem Env:KATLANG_REGENERATE_*, Env:KATLANG_FORCE_INVOCATION_PLANS -ErrorAction SilentlyContinue) {
        Set-ProcessEnv $item.Name $null
    }

    $beforeDll = Build-ComparisonReader 'before' $Before
    $afterDll = Build-ComparisonReader 'after' $After
    Set-ProcessEnv 'DOTNET_GCgen0size' '0x10000000'
    Set-ProcessEnv 'DOTNET_TieredCompilation' '0'
    dotnet $afterDll plan $out ($Forms -join ',') @Folders | Tee-Object -FilePath "$out/plan.txt" | Out-Host
    if ($LASTEXITCODE -ne 0) { throw 'Input generation failed' }
    foreach ($side in 'before', 'after') {
        $dll = if ($side -eq 'before') { $beforeDll } else { $afterDll }
        $elapsed = [Diagnostics.Stopwatch]::StartNew()
        dotnet $dll run $out $side
        if ($LASTEXITCODE -ne 0) { throw "$side exited $LASTEXITCODE" }
        Write-Host "$side took $($elapsed.Elapsed)"
    }

    dotnet $afterDll compare $out
    $compareExit = $LASTEXITCODE
    if ($compareExit -notin 0, 1) { throw 'Comparison failed' }
    $hasDiffs = (Get-Item -LiteralPath "$out/differences.jsonl").Length -gt 0
    if (($compareExit -eq 1) -ne $hasDiffs) { throw 'Comparison result did not match differences.jsonl' }
    $exitCode = $compareExit
} catch {
    [Console]::Error.WriteLine($_)
} finally {
    foreach ($entry in $savedEnv.GetEnumerator()) {
        if ($null -eq $entry.Value) {
            Remove-Item -LiteralPath "Env:$($entry.Key)" -ErrorAction SilentlyContinue
        } else {
            [Environment]::SetEnvironmentVariable($entry.Key, [string]$entry.Value, 'Process')
        }
    }
    if ($workingBuild -and (Split-Path $workingBuild -Parent) -eq $out -and (Test-Path -LiteralPath $workingBuild)) {
        Remove-Item -LiteralPath $workingBuild -Recurse -Force
    }
    if ($temp -and (Split-Path $temp -Leaf).StartsWith('katlang-compare-') -and
        (Split-Path $temp -Parent) -eq [IO.Path]::TrimEndingDirectorySeparator([IO.Path]::GetTempPath())) {
        Remove-Item -LiteralPath $temp -Recurse -Force
    }
}
Write-Host "$(@('identical', 'different', 'not comparable')[$exitCode]) in $($timer.Elapsed)"
exit $exitCode
