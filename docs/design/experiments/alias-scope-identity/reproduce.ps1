# Rebuilds the alias scope identity census from a repository checkout. Nothing in the repository changes: the tracked
# .NET sources and KatLang.lean are copied to a scratch directory, instrumented there (instrument.py) and built there.
# The replays of ScopeIdentity.lean and CrossExposure.lean run against the repository's own build of the KatLang target,
# which must be up to date; the traced driver runs against the instrumented scratch build.
#   pwsh -NoProfile -File ./reproduce.ps1 -Repository D:\Projects\katlangnet
# -Phase CSharp builds the instrumented test project and runs the census, writing csharp.tsv, csharp-events.tsv, the
# encoded witnesses, the encoded C3 pair and the generated Lean driver. -Phase Lean replays ScopeIdentity.lean with the
# encoded witnesses and CrossExposure.lean with the encoded C3 pair and runs the driver against the repository's build
# (lean-out-repository.tsv), then builds the instrumented KatLang.lean and runs the driver there, writing lean-out.tsv
# and the decision trace lean-trace.log. -Phase Summarize prints the tables, the per-decision comparison and the
# verdict. -Phase All runs the three in order. -Scratch reuses a scratch directory of an earlier phase.
param([Parameter(Mandatory)][string]$Repository, [ValidateSet('All', 'CSharp', 'Lean', 'Summarize')][string]$Phase = 'All',
      [string]$Scratch)
$ErrorActionPreference = 'Stop'
$repo = (Resolve-Path -LiteralPath $Repository).Path
$dest = if ($Scratch) { $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Scratch) } else { Join-Path ([IO.Path]::GetTempPath()) ('katlang-ascope-' + [Guid]::NewGuid().ToString('N')) }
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
    git -C $repo rev-parse HEAD > (Join-Path $dest 'BASE_COMMIT.txt')
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}

if ($Phase -in 'All', 'CSharp') {
    foreach ($item in Get-ChildItem Env:KATLANG_REGENERATE_*) { Remove-Item -LiteralPath ('Env:' + $item.Name) }
    $pwshArguments = @(& "$PSScriptRoot/../../../../scripts/get-test-pwsh-arguments.ps1")
    $project = Join-Path $dest 'dotnet/tests/KatLang.Tests/KatLang.Tests.csproj'
    dotnet build $project -c Debug -nologo -v q *> (Join-Path $dest 'build.log')
    if ($LASTEXITCODE -ne 0) { Get-Content (Join-Path $dest 'build.log') -Tail 30; exit $LASTEXITCODE }
    $env:ALIAS_SCOPE_IDENTITY_OUT = $out
    dotnet test $project --no-build @pwshArguments -c Debug -nologo --filter 'FullyQualifiedName=KatLang.Tests.AliasScopeIdentityCensus.Census' *> (Join-Path $dest 'test.log')
    if ($LASTEXITCODE -ne 0) { Get-Content (Join-Path $dest 'test.log') -Tail 30; exit $LASTEXITCODE }
    # A filter that matches nothing also exits 0: require the output.
    foreach ($name in 'csharp.tsv', 'csharp-events.tsv') {
        if (-not (Test-Path -LiteralPath (Join-Path $out $name))) { throw "The census wrote no $name. See $dest/test.log" }
    }
}

if ($Phase -in 'All', 'Lean') {
    # Both driver runs write UTF-8; decode it as such rather than in the console's code page, so they compare equal.
    [Console]::OutputEncoding = [Text.UTF8Encoding]::new($false)
    $leanDir = Join-Path $repo 'lean'
    Push-Location $leanDir
    try {
        # The repository's build, unchanged: refuse a stale one rather than rebuild it here.
        lake build --no-build KatLang *> (Join-Path $dest 'lean-build-check.log')
        if ($LASTEXITCODE -ne 0) { Get-Content (Join-Path $dest 'lean-build-check.log') -Tail 10; throw 'Build the KatLang Lean target first (cd lean; lake build KatLang).' }
        $nl = "`n"
        $replays = @(
            @{ Name = 'ScopeIdentityReplay.lean'; Fixture = (Join-Path $PSScriptRoot 'ScopeIdentity.lean'); Emitted = 'witness-encoded.lean'; Log = 'witness.log' },
            @{ Name = 'CrossExposureReplay.lean'; Fixture = (Join-Path $PSScriptRoot '../alias-chase-key/CrossExposure.lean'); Emitted = 'cross-exposure.lean'; Log = 'cross-exposure.log' })
        foreach ($replay in $replays) {
            $fixture = [IO.File]::ReadAllText($replay.Fixture)
            $emitted = [IO.File]::ReadAllText((Join-Path $out $replay.Emitted))
            $path = Join-Path $out $replay.Name
            [IO.File]::WriteAllText($path, $fixture + $nl + $emitted)
            lake env lean $path *> (Join-Path $out $replay.Log)
            if ($LASTEXITCODE -ne 0) { Get-Content (Join-Path $out $replay.Log) -Tail 30; exit $LASTEXITCODE }
        }
        # The driver against the uninstrumented build too: its output must equal the traced run's (summarize.py).
        lake env lean --run (Join-Path $out 'AliasScopeIdentityDriver.lean') 1> (Join-Path $out 'lean-out-repository.tsv') 2> (Join-Path $out 'lean-repository.log')
        if ($LASTEXITCODE -ne 0) { Get-Content (Join-Path $out 'lean-repository.log') -Tail 30; exit $LASTEXITCODE }
    }
    finally { Pop-Location }

    # The instrumented copy of KatLang.lean: its own build, then the traced driver (traces on stderr).
    Push-Location (Join-Path $dest 'lean')
    try {
        lake build KatLang *> (Join-Path $dest 'lean-build.log')
        if ($LASTEXITCODE -ne 0) { Get-Content (Join-Path $dest 'lean-build.log') -Tail 30; exit $LASTEXITCODE }
        lake env lean --run (Join-Path $out 'AliasScopeIdentityDriver.lean') 1> (Join-Path $out 'lean-out.tsv') 2> (Join-Path $out 'lean-trace.log')
        if ($LASTEXITCODE -ne 0) { Get-Content (Join-Path $out 'lean-trace.log') -Tail 30; exit $LASTEXITCODE }
    }
    finally { Pop-Location }
}

if ($Phase -in 'All', 'Summarize') {
    python -I (Join-Path $PSScriptRoot 'summarize.py') $out | Tee-Object -FilePath (Join-Path $out 'summary.txt')
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
