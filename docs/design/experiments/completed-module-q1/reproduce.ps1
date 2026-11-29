# Rebuilds the Q1 probe from a repository checkout and runs both sweeps. Nothing in the repository is changed:
# the tracked library sources are copied to a new temporary directory, instrumented there and built there.
#   pwsh -NoProfile -File ./reproduce.ps1 -Repository D:\Projects\katlangnet
param([Parameter(Mandatory)][string]$Repository, [switch]$WitnessOnly)
$ErrorActionPreference = 'Stop'
$repo = (Resolve-Path -LiteralPath $Repository).Path
$dest = Join-Path ([IO.Path]::GetTempPath()) ('katlang-q1-' + [Guid]::NewGuid().ToString('N'))
[IO.Directory]::CreateDirectory($dest) | Out-Null
$files = git -C $repo ls-files -- dotnet/src/KatLang global.json KatLangVersion.props
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
foreach ($file in $files) {
    $target = Join-Path $dest $file
    [IO.Directory]::CreateDirectory([IO.Path]::GetDirectoryName($target)) | Out-Null
    Copy-Item -LiteralPath (Join-Path $repo $file) -Destination $target
}
Copy-Item -LiteralPath (Join-Path $PSScriptRoot 'instrument.py') -Destination $dest
[IO.Directory]::CreateDirectory((Join-Path $dest 'probe')) | Out-Null
foreach ($file in 'probe/probe.csproj', 'probe/Program.cs') {
    Copy-Item -LiteralPath (Join-Path $PSScriptRoot $file) -Destination (Join-Path $dest $file)
}
Copy-Item -LiteralPath (Join-Path $PSScriptRoot 'Q1Probe.cs') -Destination (Join-Path $dest 'dotnet/src/KatLang/Q1Probe.cs')
"commit $(git -C $repo rev-parse HEAD)" | Set-Content -LiteralPath (Join-Path $dest 'BASE_COMMIT.txt')
python (Join-Path $dest 'instrument.py') $repo
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
foreach ($item in Get-ChildItem Env:KATLANG_REGENERATE_*) { Remove-Item -LiteralPath ('Env:' + $item.Name) }
Set-Location $dest
dotnet build probe/probe.csproj -c Release -nologo -v q *> build.log
if ($LASTEXITCODE -ne 0) { Get-Content build.log | Select-Object -Last 30; exit $LASTEXITCODE }
$probe = Join-Path $dest 'probe/bin/Release/net11.0/KatLang.Tests.dll'
Write-Output "Scratch tree and full logs in $dest"
dotnet $probe detail minimal/literal/lazy-second-read *> witness.log
if ($LASTEXITCODE -ne 0) { Get-Content witness.log -Tail 30; exit $LASTEXITCODE }
$witness = Get-Content -Raw -LiteralPath witness.log
foreach ($route in 'Existing', 'Redirect') {
    $expected = if ($route -eq 'Existing') { '368,.*?frames 10;' } else { '366,.*?frames 8;' }
    if ($witness -notmatch "(?m)^== $route/Shared[^\r\n]*\r?\n[^\r\n]*\r?\n[^\r\n]*\r?\n   selection 1: ledger \($expected") {
        throw "Missing expected later-selection charge for $route. See $dest/witness.log"
    }
}
if ($WitnessOnly) { exit 0 }
dotnet $probe core *> core.log
$coreExit = $LASTEXITCODE
dotnet $probe conformance (Join-Path $repo 'conformance/features') *> conformance.log
$conformanceExit = $LASTEXITCODE
Write-Output "Scratch tree and full logs in $dest (core exit $coreExit, conformance exit $conformanceExit)"
foreach ($log in 'core.log', 'conformance.log') {
    Write-Output "== $log"
    Get-Content $log | Select-String -Pattern 'programs ==|DIFFERENT|: same|static work|FINDING|== findings|owner-free/|request/' | ForEach-Object { $_.Line }
}
if ($coreExit -ne 0) { exit $coreExit }
if ($conformanceExit -ne 0) { exit $conformanceExit }
foreach ($suite in 'core', 'conformance') {
    $log = Get-Content -Raw -LiteralPath "$suite.log"
    $count = if ($suite -eq 'core') { 2324 } else { 1160 }
    foreach ($metric in 'A/A control (existing twice)', 'owner-free speculative redirect / existing',
             'oracle pass perturbs nothing (existing)', 'oracle pass perturbs nothing (redirect)') {
        if ($log -notmatch "(?m)^\s*$count  $([regex]::Escape($metric)): same\s*$") { throw "Unexpected $suite comparison for $metric" }
    }
    if ($log -notmatch '(?m)^\s*[1-9]\d*  oracle/provider-slots-at-read-addresses\s*$') { throw "$suite observed no provider slots" }
    $allowedDifferences = '(?m)^\s*\d+  .*: DIFFERENT (?!static ledger\s*$).+$'
    if ($log -match $allowedDifferences) { throw "Unexpected $suite result: $($Matches[0])" }
}
if ((Get-Content -Raw core.log) -notmatch '(?m)^\s*40  redirect \(bounded class\) / existing: DIFFERENT static ledger\s*$') {
    throw 'The hand corpus did not reproduce the forty static-ledger differences.'
}
if ((Get-Content -Raw conformance.log) -notmatch '(?m)^\s*1160  redirect \(bounded class\) / existing: same\s*$') {
    throw 'The conformance corpus differs from the recorded result.'
}
exit 0
