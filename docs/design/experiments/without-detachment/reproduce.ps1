# Replays the witnesses and corpora of the without-detachment comparison (December 2026) through today's C#, the C#
# experiment switches (none, tiers and, since 2026-12-13, fresh: owner decision B1 (ii)), today's Lean, the Lean model
# without detachment in its three variants and the C1-c2 model with required owners.
#   pwsh -NoProfile -File ./reproduce.ps1 -Repository D:\Projects\katlangnet -Scratch C:\Temp\wd
# The default Counterexample phase verifies the two failing host shapes and their controls, then stops.
# Nothing in the repository changes. -Phase CSharp exports the working tree (tracked and untracked, ignored files
# excluded) to the scratch directory, instruments the export (instrument.py), builds its test project and writes
# out/*.jsonl: the explicit witnesses (oe, rh, cf, hp, c1, c5), every program DetachedExportedEvaluationTests and
# DetachedPlannedLoopModeTests evaluate (capture.jsonl), and the maintained corpora (conformance, tutorial, generator,
# explorer, generated, reentry and the test literals extracted by extract_literals.py). -Phase Pins runs the two test
# classes in the export today and with every run forced into each rule (KATLANG_EXPERIMENT_DETACHMENT none, tiers,
# fresh), writing TRX files; -FullPins also runs the whole fast tier of KatLang.Tests forced into tiers and into fresh,
# then re-runs every method either run failed in today's mode, so that a failure the export or the machine causes is
# set apart (pins-fast.txt).
# -Phase Lean builds the Lean modules the drivers import IN THE REPOSITORY (build output only) and runs the generated
# drivers from its lean directory (replay.py lean). -Phase Summarize writes out/summary.md and out/table.tsv.
param([Parameter(Mandatory)][string]$Repository, [ValidateSet('Counterexample', 'All', 'CSharp', 'Pins', 'Lean', 'Summarize')][string]$Phase = 'Counterexample',
      [string]$Scratch, [int]$Chunk = 20, [int]$Workers = 1, [switch]$FullPins)
$ErrorActionPreference = 'Stop'
$repo = (Resolve-Path -LiteralPath $Repository).Path
$dest = if ($Scratch) { $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Scratch) } else { Join-Path ([IO.Path]::GetTempPath()) ('katlang-without-' + [Guid]::NewGuid().ToString('N')) }
$export = Join-Path $dest 'export'
$out = Join-Path $dest 'out'
$initialize = $Phase -in 'Counterexample', 'All', 'CSharp'
if ($initialize -and (Test-Path -LiteralPath $dest) -and (Get-ChildItem -LiteralPath $dest -Force | Select-Object -First 1)) {
    throw "Choose an empty scratch directory for the $Phase phase: $dest"
}
if (-not $initialize -and -not (Test-Path -LiteralPath (Join-Path $export 'BASE_COMMIT.txt'))) {
    throw "Supply the scratch directory of the CSharp phase."
}
[IO.Directory]::CreateDirectory($out) | Out-Null
Write-Output "Scratch tree and logs in $dest"
$project = Join-Path $export 'dotnet/tests/KatLang.Tests/KatLang.Tests.csproj'
$pwshArguments = @(& "$PSScriptRoot/../../../../scripts/get-test-pwsh-arguments.ps1")
foreach ($item in Get-ChildItem Env:KATLANG_REGENERATE_*) { Remove-Item -LiteralPath ('Env:' + $item.Name) }
foreach ($item in Get-ChildItem Env:WITHOUT_DETACHMENT_*) { Remove-Item -LiteralPath ('Env:' + $item.Name) }
Remove-Item Env:KATLANG_EXPERIMENT_DETACHMENT -ErrorAction SilentlyContinue
Remove-Item Env:KATLANG_FORCE_INVOCATION_PLANS -ErrorAction SilentlyContinue

function Invoke-Replay([string]$Parts, [string]$Log, [hashtable]$Environment) {
    $saved = @{}
    foreach ($name in $Environment.Keys) { $saved[$name] = [Environment]::GetEnvironmentVariable($name); [Environment]::SetEnvironmentVariable($name, $Environment[$name]) }
    try {
        $trx = [IO.Path]::ChangeExtension($Log, 'trx')
        dotnet test $project --no-build @pwshArguments -c Debug -nologo --filter $Parts --logger "trx;LogFileName=$trx" --results-directory $out *> (Join-Path $dest $Log)
        if ($LASTEXITCODE -ne 0) { Get-Content (Join-Path $dest $Log) -Tail 40; exit $LASTEXITCODE }
        $result = [xml](Get-Content -LiteralPath (Join-Path $out $trx) -Raw)
        if ([int]$result.TestRun.ResultSummary.Counters.executed -lt 1) { throw "No tests executed for $Parts" }
    }
    finally { foreach ($name in $saved.Keys) { [Environment]::SetEnvironmentVariable($name, $saved[$name]) } }
}

if ($initialize) {
    [IO.Directory]::CreateDirectory($export) | Out-Null
    $files = git -C $repo ls-files -co --exclude-standard
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    foreach ($file in $files) {
        $target = Join-Path $export $file
        [IO.Directory]::CreateDirectory([IO.Path]::GetDirectoryName($target)) | Out-Null
        Copy-Item -LiteralPath (Join-Path $repo $file) -Destination $target
    }
    python -I (Join-Path $PSScriptRoot 'instrument.py') $PSScriptRoot $export
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    git -C $repo rev-parse HEAD > (Join-Path $export 'BASE_COMMIT.txt')
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    dotnet build $project -c Debug -nologo -v q -p:UseSharedCompilation=false *> (Join-Path $dest 'build.log')
    if ($LASTEXITCODE -ne 0) { Get-Content (Join-Path $dest 'build.log') -Tail 30; exit $LASTEXITCODE }
}

$record = 'FullyQualifiedName=KatLang.Tests.WithoutDetachmentReplay.Record'
if ($Phase -eq 'Counterexample') {
    Invoke-Replay $record 'counterexample.log' @{ WITHOUT_DETACHMENT_OUT = $out; WITHOUT_DETACHMENT_PARTS = 'counterexample' }
    Write-Output (Get-Content (Join-Path $out 'record.log'))
}
if ($Phase -in 'All', 'CSharp') {
    Invoke-Replay $record 'witnesses.log' @{ WITHOUT_DETACHMENT_OUT = $out; WITHOUT_DETACHMENT_PARTS = 'oe,rh,cf,hp,c1,c5' }
    $classes = 'FullyQualifiedName~KatLang.Tests.DetachedExportedEvaluationTests|FullyQualifiedName~KatLang.Tests.DetachedPlannedLoopModeTests'
    Invoke-Replay $classes 'capture.log' @{ WITHOUT_DETACHMENT_OUT = $out; WITHOUT_DETACHMENT_CAPTURE = 'DetachedExportedEvaluationTests,DetachedPlannedLoopModeTests' }
    $literals = Join-Path $dest 'literals.tsv'
    python -I (Join-Path $PSScriptRoot 'extract_literals.py') $repo $literals dotnet/tests
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    Invoke-Replay $record 'corpora.log' @{ WITHOUT_DETACHMENT_OUT = $out; WITHOUT_DETACHMENT_LITERALS = $literals
        WITHOUT_DETACHMENT_PARTS = 'conformance,tutorial,generator,explorer,generated,reentry,literals' }
    Write-Output (Get-Content (Join-Path $out 'record.log'))
}

if ($Phase -in 'All', 'Pins') {
    $classes = 'FullyQualifiedName~KatLang.Tests.DetachedExportedEvaluationTests|FullyQualifiedName~KatLang.Tests.DetachedPlannedLoopModeTests'
    $runs = @(@{ Name = 'today'; Mode = '' }, @{ Name = 'none'; Mode = 'none' }, @{ Name = 'tiers'; Mode = 'tiers' }, @{ Name = 'fresh'; Mode = 'fresh' })
    foreach ($run in $runs) {
        foreach ($scope in @(@{ Name = 'classes'; Filter = $classes }) + @(if ($FullPins) { @{ Name = 'fast'; Filter = 'Tier!=Slow' } })) {
            # The whole fast tier runs forced into the two narrower rules; the candidate's run is in the earlier survey.
            if ($scope.Name -eq 'fast' -and $run.Name -notin 'tiers', 'fresh') { continue }
            $env:KATLANG_EXPERIMENT_DETACHMENT = $run.Mode
            try {
                $trx = "pins-$($scope.Name)-$($run.Name).trx"
                dotnet test $project --no-build @pwshArguments -c Debug -nologo --filter $scope.Filter --logger "trx;LogFileName=$trx" --results-directory $out *> (Join-Path $dest "pins-$($scope.Name)-$($run.Name).log")
                $code = $LASTEXITCODE
                $result = [xml](Get-Content -LiteralPath (Join-Path $out $trx) -Raw)
                $counts = $result.TestRun.ResultSummary.Counters
                if ([int]$counts.executed -lt 1 -or ($code -ne 0 -and ($run.Name -eq 'today' -or [int]$counts.failed -lt 1))) {
                    throw "Missing or failed baseline, or invalid forced run in $trx (exit $code)"
                }
                Write-Output "pins $($scope.Name) $($run.Name): exit $code, $($counts.failed) failures before attribution"
            }
            finally { Remove-Item Env:KATLANG_EXPERIMENT_DETACHMENT -ErrorAction SilentlyContinue }
        }
    }
    if ($FullPins) {
        # Attribution: every method the forced fast-tier runs failed, re-run whole in today's mode in the same build.
        $settings = Join-Path $dest 'pins-fast-rerun.runsettings'
        python -I (Join-Path $PSScriptRoot 'rerun_filter.py') (Join-Path $out 'pins-fast-tiers.trx') (Join-Path $out 'pins-fast-fresh.trx') $settings
        if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
        dotnet test $project --no-build @pwshArguments -c Debug -nologo --settings $settings --logger "trx;LogFileName=pins-fast-today-rerun.trx" --results-directory $out *> (Join-Path $dest 'pins-fast-today-rerun.log')
        $code = $LASTEXITCODE
        $result = [xml](Get-Content -LiteralPath (Join-Path $out 'pins-fast-today-rerun.trx') -Raw)
        if ([int]$result.TestRun.ResultSummary.Counters.executed -lt 1) { throw "No tests executed by the attribution re-run (exit $code)" }
        Write-Output "pins fast today re-run: exit $code, $($result.TestRun.ResultSummary.Counters.failed) failures (the export's or the machine's)"
    }
    foreach ($scope in @('classes') + @(if ($FullPins) { 'fast' })) {
        if ($scope -eq 'classes') {
            python -I (Join-Path $PSScriptRoot 'pins.py') (Join-Path $out 'pins-classes-today.trx') (Join-Path $out 'pins-classes-none.trx') (Join-Path $out 'pins-classes-tiers.trx') (Join-Path $out 'pins-classes-fresh.trx') > (Join-Path $dest "pins-$scope.txt")
        }
        else {
            python -I (Join-Path $PSScriptRoot 'pins.py') (Join-Path $out 'pins-fast-today-rerun.trx') (Join-Path $out 'pins-fast-tiers.trx') (Join-Path $out 'pins-fast-fresh.trx') --partial-baseline > (Join-Path $dest "pins-$scope.txt")
        }
        if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
        Write-Output "pins $scope listed in $(Join-Path $dest "pins-$scope.txt")"
    }
}

if ($Phase -in 'Counterexample', 'All', 'Lean') {
    $leanDir = Join-Path $repo 'lean'
    Push-Location $leanDir
    try {
        lake build CoreTests.HostParentDifferential KatLangArityLaws.WithoutDetachmentModel KatLangArityLaws.OwnerEstablishmentModel *> (Join-Path $dest 'lean-build.log')
        if ($LASTEXITCODE -ne 0) { Get-Content (Join-Path $dest 'lean-build.log') -Tail 30; exit $LASTEXITCODE }
    }
    finally { Pop-Location }
    python -I (Join-Path $PSScriptRoot 'replay.py') lean $out $leanDir --chunk $Chunk --workers $Workers
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}

if ($Phase -in 'Counterexample', 'All', 'Summarize') {
    python -I (Join-Path $PSScriptRoot 'replay.py') summarize $out
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    python -I -B (Join-Path $PSScriptRoot 'tables.py') $out (Join-Path $out 'results.md')
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
