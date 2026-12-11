# Replays the witnesses of the owner establishment model (C1-c2) through today's C#, today's Lean and the model.
#   pwsh -NoProfile -File ./reproduce.ps1 -Repository D:\Projects\katlangnet
# Nothing in the repository changes. -Phase CSharp copies the tracked C# tree to a new scratch directory, instruments
# its test project there (instrument.py) and runs the explicit witnesses (OwnerEstablishmentWitnesses.Record) and every
# DetachedExportedEvaluationTests program (captured as it runs), writing out/witnesses.jsonl. -Phase Lean builds the
# Lean modules the drivers import IN THE REPOSITORY (lake build of CoreTests.HostParentDifferential and
# KatLangArityLaws.OwnerEstablishmentModel, build output only) and runs the generated drivers from its lean directory
# (replay.py lean), writing out/lean.tsv. -Phase Summarize writes out/table.md and out/summary.md. -Phase All runs the
# three in order; -Scratch reuses the scratch directory of an earlier phase.
param([Parameter(Mandatory)][string]$Repository, [ValidateSet('All', 'CSharp', 'Lean', 'Summarize')][string]$Phase = 'All',
      [string]$Scratch, [int]$Chunk = 25)
$ErrorActionPreference = 'Stop'
$repo = (Resolve-Path -LiteralPath $Repository).Path
$dest = if ($Scratch) { $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Scratch) } else { Join-Path ([IO.Path]::GetTempPath()) ('katlang-owner-' + [Guid]::NewGuid().ToString('N')) }
$initialize = $Phase -in 'All', 'CSharp'
if ($initialize -and (Test-Path -LiteralPath $dest) -and (Get-ChildItem -LiteralPath $dest -Force | Select-Object -First 1)) {
    throw "Choose an empty scratch directory for the $Phase phase: $dest"
}
if (-not $initialize -and -not (Test-Path -LiteralPath (Join-Path $dest 'BASE_COMMIT.txt'))) {
    throw "Supply the scratch directory of the CSharp phase."
}
$out = Join-Path $dest 'out'
[IO.Directory]::CreateDirectory($out) | Out-Null
Write-Output "Scratch tree and logs in $dest"

if ($initialize) {
    $files = git -C $repo ls-files -- dotnet conformance docs/design/experiments/receiver-head global.json KatLangVersion.props KatLang.ebnf .editorconfig
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    foreach ($file in $files) {
        $target = Join-Path $dest $file
        [IO.Directory]::CreateDirectory([IO.Path]::GetDirectoryName($target)) | Out-Null
        Copy-Item -LiteralPath (Join-Path $repo $file) -Destination $target
    }
    [IO.Directory]::CreateDirectory((Join-Path $dest 'lean')) | Out-Null
    python -I (Join-Path $PSScriptRoot 'instrument.py') $PSScriptRoot $dest
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    git -C $repo rev-parse HEAD > (Join-Path $dest 'BASE_COMMIT.txt')
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}

if ($Phase -in 'All', 'CSharp') {
    foreach ($item in Get-ChildItem Env:KATLANG_REGENERATE_*) { Remove-Item -LiteralPath ('Env:' + $item.Name) }
    $pwshArguments = @(& "$PSScriptRoot/../../../../scripts/get-test-pwsh-arguments.ps1")
    $project = Join-Path $dest 'dotnet/tests/KatLang.Tests/KatLang.Tests.csproj'
    dotnet build $project -c Debug -nologo -v q *> (Join-Path $dest 'build.log')
    if ($LASTEXITCODE -ne 0) { Get-Content (Join-Path $dest 'build.log') -Tail 30; exit $LASTEXITCODE }
    $env:OWNER_ESTABLISHMENT_OUT = $out
    try {
        $filter = 'FullyQualifiedName=KatLang.Tests.OwnerEstablishmentWitnesses.Record|FullyQualifiedName~KatLang.Tests.DetachedExportedEvaluationTests'
        dotnet test $project --no-build @pwshArguments -c Debug -nologo --filter $filter *> (Join-Path $dest 'test.log')
        if ($LASTEXITCODE -ne 0) { Get-Content (Join-Path $dest 'test.log') -Tail 40; exit $LASTEXITCODE }
    }
    finally { Remove-Item Env:OWNER_ESTABLISHMENT_OUT }
    # A filter that matches nothing also exits 0: require the output.
    if (-not (Test-Path -LiteralPath (Join-Path $out 'witnesses.jsonl'))) { throw "The C# phase wrote no witnesses.jsonl. See $dest/test.log" }
    Write-Output ("C# phase: {0} witnesses recorded" -f (Get-Content (Join-Path $out 'witnesses.jsonl')).Count)
}

if ($Phase -in 'All', 'Lean') {
    $leanDir = Join-Path $repo 'lean'
    Push-Location $leanDir
    try {
        lake build CoreTests.HostParentDifferential KatLangArityLaws.OwnerEstablishmentModel *> (Join-Path $dest 'lean-build.log')
        if ($LASTEXITCODE -ne 0) { Get-Content (Join-Path $dest 'lean-build.log') -Tail 30; exit $LASTEXITCODE }
    }
    finally { Pop-Location }
    python -I (Join-Path $PSScriptRoot 'replay.py') lean $out $leanDir --chunk $Chunk
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}

if ($Phase -in 'All', 'Summarize') {
    python -I (Join-Path $PSScriptRoot 'replay.py') summarize $out
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
