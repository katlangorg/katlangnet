# Rebuilds the Q1 probe from a repository checkout and runs both sweeps. Nothing in the repository is changed:
# the tracked library sources are copied to a new temporary directory, instrumented there and built there.
#   pwsh -NoProfile -File ./reproduce.ps1 -Repository D:\Projects\katlangnet
# -WitnessOnly stops after the minimal witness. -Direct runs, after that witness, only the follow-up experiment of
# November 29, 2026: the direct empty-seed shortcut for the bounded class against today's route (both corpora and
# the two-width counters), instead of the Q1 sweeps.
param([Parameter(Mandatory)][string]$Repository, [switch]$WitnessOnly, [switch]$Direct)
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
# The probe's project file is tracked as a template. It builds only in this instrumented temporary tree, and every
# tracked *.csproj outside the solution has to be a declared standalone tool (ContinuousIntegrationPolicyTests).
Copy-Item -LiteralPath (Join-Path $PSScriptRoot 'probe/probe.csproj.template') -Destination (Join-Path $dest 'probe/probe.csproj')
Copy-Item -LiteralPath (Join-Path $PSScriptRoot 'probe/Program.cs') -Destination (Join-Path $dest 'probe/Program.cs')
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
if ($Direct) {
    # The smallest counterexample: 213 units of static work at each later selection on today's route, 211 when the
    # resolved view is not walked. Values, exposure metadata and every other ledger field are the same.
    dotnet $probe direct w3/literal *> direct-witness.log
    if ($LASTEXITCODE -ne 0) { Get-Content direct-witness.log -Tail 30; exit $LASTEXITCODE }
    $directWitness = Get-Content -Raw -LiteralPath direct-witness.log
    foreach ($route in 'Direct', 'DirectOwnHolder') {
        $line = "w3/literal [$route]: work 445 213 213 213 -> 445 211 211 211; reference 445 213 213 213"
        if (-not $directWitness.Contains($line)) { throw "Missing expected charge of the smallest witness for $route. See $dest/direct-witness.log" }
    }
    dotnet $probe direct-controls *> direct-controls.log
    if ($LASTEXITCODE -ne 0) { Get-Content direct-controls.log -Tail 30; exit $LASTEXITCODE }
    $controls = Get-Content -Raw -LiteralPath direct-controls.log
    foreach ($route in 'Direct', 'DirectOwnHolder') {
        foreach ($expected in "2  $route / existing: DIFFERENT static ledger", "6  static work, $route minus existing, per selection: -2 (all)",
                "2  $route verified / $($route): same") {
            if ($controls -notmatch "(?m)^\s*$([regex]::Escape($expected))\s*$") { throw "Missing direct control: $expected" }
        }
    }
    if ($controls -notmatch '(?m)^\s*[1-9]\d*  direct/keep-window-walk-confirmed\s*$' -or
        $controls -match '(?m)^\s*\d+  .*: DIFFERENT (?!static ledger\s*$).+$' -or
        $controls -match 'a ledger field other than work differs') {
        throw "Unexpected result in $dest/direct-controls.log"
    }
    dotnet $probe direct *> direct-core.log
    $directCoreExit = $LASTEXITCODE
    dotnet $probe direct-conformance (Join-Path $repo 'conformance/features') *> direct-conformance.log
    $directConformanceExit = $LASTEXITCODE
    dotnet $probe direct-widths *> direct-widths.log
    $directWidthsExit = $LASTEXITCODE
    Write-Output "Scratch tree and full logs in $dest (direct core exit $directCoreExit, conformance exit $directConformanceExit, widths exit $directWidthsExit)"
    foreach ($log in 'direct-core.log', 'direct-conformance.log') {
        Write-Output "== $log"
        Get-Content $log | Select-String -Pattern 'programs ==|DIFFERENT|: same|static work.*\(all\)|ledger field|member evaluations|kept,|adoptions,|direct/' | ForEach-Object { $_.Line }
    }
    Write-Output '== direct-widths.log'
    Get-Content direct-widths.log
    if ($directCoreExit -ne 0) { exit $directCoreExit }
    if ($directConformanceExit -ne 0) { exit $directConformanceExit }
    # Nonzero when a run differs from the reference without the share: the wide modules hold no owner-bound member.
    if ($directWidthsExit -ne 0) { exit $directWidthsExit }
    $core = Get-Content -Raw -LiteralPath direct-core.log
    $conformance = Get-Content -Raw -LiteralPath direct-conformance.log
    # The only difference from today's route is the static ledger, and in it only the work field.
    foreach ($log in $core, $conformance) {
        if ($log -match '(?m)^\s*\d+  .*: DIFFERENT (?!static ledger\s*$).+$') { throw "Unexpected direct result: $($Matches[0])" }
        if ($log -match 'a ledger field other than work differs') { throw 'A ledger field other than work differs.' }
    }
    foreach ($expected in '2333  Direct verified / Direct: same', '2333  DirectOwnHolder verified / DirectOwnHolder: same',
             '41  Direct / existing: DIFFERENT static ledger', '2292  Direct / existing: same',
             '33  DirectOwnHolder / existing: DIFFERENT static ledger', '2300  DirectOwnHolder / existing: same') {
        if ($core -notmatch "(?m)^\s*$([regex]::Escape($expected))\s*$") { throw "The hand corpus did not reproduce: $expected" }
    }
    foreach ($expected in '1160  Direct / existing: same', '1160  DirectOwnHolder / existing: same',
             '1160  Direct / reference unshared: same', '1160  DirectOwnHolder / reference unshared: same') {
        if ($conformance -notmatch "(?m)^\s*$([regex]::Escape($expected))\s*$") { throw "The conformance corpus did not reproduce: $expected" }
    }
    # Sixteen class layouts lose their width with the shortcut; today only the two layouts without opens or rows do.
    $widths = Get-Content -Raw -LiteralPath direct-widths.log
    $free = '(?m)^\s*{0}\s+last selection, every counter the same at both widths: True\s*$'
    if ([regex]::Matches($widths, ($free -f 'DirectOwnHolder')).Count -ne 16) { throw 'Unexpected width result for the direct shortcut.' }
    if ([regex]::Matches($widths, ($free -f 'Existing')).Count -ne 2) { throw 'Unexpected width result for the existing route.' }
    exit 0
}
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
