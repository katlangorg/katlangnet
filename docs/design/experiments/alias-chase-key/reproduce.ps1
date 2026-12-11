# Rebuilds the alias chase key census from a repository checkout. Nothing in the repository changes: the tracked
# sources are copied to a scratch directory, instrumented there (instrument.py) and built there.
#   pwsh -NoProfile -File ./reproduce.ps1 -Repository D:\Projects\katlangnet
# -Phase CSharp builds the instrumented test project and runs the census in both arms (nearest = production, chain =
# mutant), writing csharp-*.tsv, lean-cases.tsv and the generated Lean driver. -Phase Lean builds the instrumented
# KatLang.lean (the KatLang target only) and runs the driver. -Phase Summarize prints the tables and the verdict.
# -Phase All runs the three in order. -Scratch reuses a scratch directory of an earlier phase.
param([Parameter(Mandatory)][string]$Repository, [ValidateSet('All', 'CSharp', 'Lean', 'Summarize')][string]$Phase = 'All',
      [string]$Scratch)
$ErrorActionPreference = 'Stop'
$repo = (Resolve-Path -LiteralPath $Repository).Path
$dest = if ($Scratch) { $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Scratch) } else { Join-Path ([IO.Path]::GetTempPath()) ('katlang-akey-' + [Guid]::NewGuid().ToString('N')) }
$initialize = $Phase -in 'All', 'CSharp'
if ($initialize -and (Test-Path -LiteralPath $dest) -and (Get-ChildItem -LiteralPath $dest -Force | Select-Object -First 1)) {
    throw "Choose an empty scratch directory for the $Phase phase: $dest"
}
if (-not $initialize -and -not (Test-Path -LiteralPath (Join-Path $dest 'BASE_COMMIT.txt'))) {
    throw "Supply the scratch directory from the CSharp phase."
}
$out = Join-Path $dest 'out'
[IO.Directory]::CreateDirectory($out) | Out-Null
Write-Output "Scratch tree and logs in $dest"

if ($initialize) {
    $files = git -C $repo ls-files -- dotnet conformance global.json KatLangVersion.props KatLang.ebnf .editorconfig
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    foreach ($file in $files) {
        $target = Join-Path $dest $file
        [IO.Directory]::CreateDirectory([IO.Path]::GetDirectoryName($target)) | Out-Null
        Copy-Item -LiteralPath (Join-Path $repo $file) -Destination $target
    }
    [IO.Directory]::CreateDirectory((Join-Path $dest 'lean')) | Out-Null
    python -I (Join-Path $PSScriptRoot 'instrument.py') $repo $dest
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    Copy-Item -LiteralPath (Join-Path $PSScriptRoot 'CrossExposure.lean') -Destination (Join-Path $dest 'lean')
    git -C $repo rev-parse HEAD > (Join-Path $dest 'BASE_COMMIT.txt')
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}

if ($Phase -in 'All', 'CSharp') {
    foreach ($item in Get-ChildItem Env:KATLANG_REGENERATE_*) { Remove-Item -LiteralPath ('Env:' + $item.Name) }
    $pwshArguments = @(& "$PSScriptRoot/../../../../scripts/get-test-pwsh-arguments.ps1")
    $project = Join-Path $dest 'dotnet/tests/KatLang.Tests/KatLang.Tests.csproj'
    dotnet build $project -c Debug -nologo -v q *> (Join-Path $dest 'build.log')
    if ($LASTEXITCODE -ne 0) { Get-Content (Join-Path $dest 'build.log') -Tail 30; exit $LASTEXITCODE }
    $env:ALIAS_CHASE_KEY_OUT = $out
    foreach ($mode in 'nearest', 'chain') {
        $env:ALIAS_CHASE_KEY_MODE = $mode
        dotnet test $project --no-build @pwshArguments -c Debug -nologo --filter 'FullyQualifiedName=KatLang.Tests.AliasChaseKeyCensus.Census' *> (Join-Path $dest "test-$mode.log")
        if ($LASTEXITCODE -ne 0) { Get-Content (Join-Path $dest "test-$mode.log") -Tail 30; exit $LASTEXITCODE }
        # A filter that matches nothing also exits 0: require the output.
        if (-not (Test-Path -LiteralPath (Join-Path $out "csharp-$mode.tsv"))) { throw "The census wrote no csharp-$mode.tsv. See $dest/test-$mode.log" }
    }
    Remove-Item Env:ALIAS_CHASE_KEY_MODE
}

if ($Phase -in 'All', 'Lean') {
    $leanDir = Join-Path $dest 'lean'
    Push-Location $leanDir
    try {
        lake build KatLang *> (Join-Path $dest 'lean-build.log')
        if ($LASTEXITCODE -ne 0) { Get-Content (Join-Path $dest 'lean-build.log') -Tail 30; exit $LASTEXITCODE }
        $pair = Get-Content -Raw -LiteralPath (Join-Path $out 'cross-exposure-nearest.lean')
        if ($pair -cne (Get-Content -Raw -LiteralPath (Join-Path $out 'cross-exposure-chain.lean'))) { throw 'C3 inputs differ between arms' }
        $fixture = [IO.File]::ReadAllText((Join-Path $leanDir 'CrossExposure.lean'))
        [IO.File]::WriteAllText((Join-Path $leanDir 'CrossExposureReplay.lean'), $fixture + [Environment]::NewLine + $pair)
        lake env lean CrossExposureReplay.lean *> (Join-Path $dest 'cross-exposure.log')
        if ($LASTEXITCODE -ne 0) { Get-Content (Join-Path $dest 'cross-exposure.log') -Tail 30; exit $LASTEXITCODE }
        Copy-Item -LiteralPath (Join-Path $out 'AliasChaseKeyDriver.lean') -Destination $leanDir
        lake env lean --run AliasChaseKeyDriver.lean 1> (Join-Path $out 'lean-out.tsv') 2> (Join-Path $out 'lean-trace.log')
        if ($LASTEXITCODE -ne 0) { Get-Content (Join-Path $out 'lean-trace.log') -Tail 30; exit $LASTEXITCODE }
    }
    finally { Pop-Location }
}

if ($Phase -in 'All', 'Summarize') {
    python -I (Join-Path $PSScriptRoot 'summarize.py') $out | Tee-Object -FilePath (Join-Path $out 'summary.txt')
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
