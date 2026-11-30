# Rebuilds the Q1 probe from a repository checkout and runs its experiments. Nothing in the repository is changed:
# the tracked library sources are copied to a new temporary directory, instrumented there and built there.
#   pwsh -NoProfile -File ./reproduce.ps1 -Repository D:\Projects\katlangnet
# -WitnessOnly stops after the minimal witness. -Direct runs, after that witness, only the follow-up experiment of
# November 29, 2026: the direct empty-seed shortcut for the bounded class against today's route (both corpora and
# the two-width counters), instead of the Q1 sweeps. -Limits runs, after that witness, only the limits experiment of
# November 30, 2026: whether the static-work charge can decide between acceptance and refusal of a later selection.
#
# The expectations below are those of the commit the decision brief names for each experiment. The script copies the
# CURRENT library sources, so at another commit the measured charges may differ and a check fails by design: the
# figures of November 29 (368 against 366, 213 against 211, forty and forty-one differing programs) reproduce with
# the script of the commits that section of the brief names.
param([Parameter(Mandatory)][string]$Repository, [switch]$WitnessOnly, [switch]$Direct, [switch]$Limits,
      [ValidateSet('e58d2ae4', '30b9149c')][string]$SixAt)
$ErrorActionPreference = 'Stop'
$repo = (Resolve-Path -LiteralPath $Repository).Path
$dest = Join-Path ([IO.Path]::GetTempPath()) ('katlang-q1-' + [Guid]::NewGuid().ToString('N'))
[IO.Directory]::CreateDirectory($dest) | Out-Null
$files = git -C $repo ls-files -- dotnet/src/KatLang global.json KatLangVersion.props
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
$inputRoot = $repo
$revision = git -C $repo rev-parse HEAD
if ($SixAt) {
    # Read the two historical library trees without changing the selected checkout.
    $revision = git -C $repo rev-parse $SixAt
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    $inputRoot = Join-Path $dest 'historical'
    $archive = Join-Path $dest 'library.zip'
    git -C $repo archive --format=zip "--output=$archive" $revision -- dotnet/src/KatLang global.json KatLangVersion.props
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    [IO.Compression.ZipFile]::ExtractToDirectory($archive, $inputRoot)
    $files = git -C $repo ls-tree -r --name-only $revision -- dotnet/src/KatLang global.json KatLangVersion.props
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
$roots = @($dest)
if ($Limits) { $roots += (Join-Path $dest 'pristine') }
foreach ($root in $roots) {
    foreach ($file in $files) {
        $target = Join-Path $root $file
        [IO.Directory]::CreateDirectory([IO.Path]::GetDirectoryName($target)) | Out-Null
        Copy-Item -LiteralPath (Join-Path $inputRoot $file) -Destination $target
    }
}
Copy-Item -LiteralPath (Join-Path $PSScriptRoot 'instrument.py') -Destination $dest
[IO.Directory]::CreateDirectory((Join-Path $dest 'probe')) | Out-Null
# The project files are tracked as templates. They build only in this temporary tree, and every tracked *.csproj
# outside the solution has to be a declared standalone tool (ContinuousIntegrationPolicyTests).
Copy-Item -LiteralPath (Join-Path $PSScriptRoot 'probe/probe.csproj.template') -Destination (Join-Path $dest 'probe/probe.csproj')
foreach ($source in 'Program.cs', 'Limits.cs') {
    Copy-Item -LiteralPath (Join-Path $PSScriptRoot "probe/$source") -Destination (Join-Path $dest "probe/$source")
}
foreach ($source in 'Q1Probe.cs', 'LimitProbe.cs') {
    Copy-Item -LiteralPath (Join-Path $PSScriptRoot $source) -Destination (Join-Path $dest "dotnet/src/KatLang/$source")
}
"commit $revision" | Set-Content -LiteralPath (Join-Path $dest 'BASE_COMMIT.txt')
python (Join-Path $dest 'instrument.py') $inputRoot $SixAt
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
foreach ($item in Get-ChildItem Env:KATLANG_REGENERATE_*) { Remove-Item -LiteralPath ('Env:' + $item.Name) }
Set-Location $dest
dotnet build probe/probe.csproj -c Release -nologo -v q *> build.log
if ($LASTEXITCODE -ne 0) { Get-Content build.log | Select-Object -Last 30; exit $LASTEXITCODE }
$probe = Join-Path $dest 'probe/bin/Release/net11.0/KatLang.Tests.dll'
Write-Output "Scratch tree and full logs in $dest"
if ($SixAt) {
    dotnet $probe limits-six $SixAt *> six.log
    $sixExit = $LASTEXITCODE
    Get-Content six.log
    exit $sixExit
}

# THE MINIMAL WITNESS of Q1. Since the absence record (the off-chain decision of November 29, 2026) the redirect and
# today's route charge its later selections the same static ledger and take the same settlement frames.
dotnet $probe detail minimal/literal/lazy-second-read *> witness.log
if ($LASTEXITCODE -ne 0) { Get-Content witness.log -Tail 30; exit $LASTEXITCODE }
$witness = Get-Content -Raw -LiteralPath witness.log
$later = @{}
foreach ($route in 'Existing', 'Redirect') {
    if ($witness -notmatch "(?m)^== $route/Shared[^\r\n]*\r?\n[^\r\n]*\r?\n[^\r\n]*\r?\n   selection 1: ledger (\([^)]*\)); frames (\d+);") {
        throw "Missing later-selection charge for $route. See $dest/witness.log"
    }
    $later[$route] = "$($Matches[1]) in $($Matches[2]) frames"
}
Write-Output "Minimal witness, later selection: today's route $($later.Existing); redirect $($later.Redirect)"
if ($later.Existing -ne $later.Redirect) { throw "The minimal witness charges the two routes differently. See $dest/witness.log" }
if ($WitnessOnly) { exit 0 }

function Assert-Line([string]$Log, [string]$Line, [string]$What) {
    if ($Log -notmatch "(?m)^\s*$([regex]::Escape($Line))\s*$") { throw "$What did not reproduce: $Line" }
}

function Assert-Text([string]$Log, [string]$Text, [string]$What) {
    if (-not $Log.Contains($Text)) { throw "$What did not reproduce: $Text" }
}

if ($Direct) {
    # The smallest counterexample of November 29: 213 units of static work at each later selection on today's route
    # against 211 without the walk. The two routes now charge the same.
    dotnet $probe direct w3/literal *> direct-witness.log
    if ($LASTEXITCODE -ne 0) { Get-Content direct-witness.log -Tail 30; exit $LASTEXITCODE }
    $directWitness = Get-Content -Raw -LiteralPath direct-witness.log
    foreach ($route in 'Direct', 'DirectOwnHolder') {
        if ($directWitness -notmatch "(?m)^w3/literal \[$route\]: work ([\d ]+) -> ([\d ]+); reference ([\d ]+)\s*$") { throw "Missing the charge of the smallest witness for $route." }
        if ($Matches[1] -ne $Matches[2] -or $Matches[1] -ne $Matches[3]) { throw "The smallest witness is charged differently for $($route): $($Matches[0])" }
    }
    dotnet $probe direct-controls *> direct-controls.log
    if ($LASTEXITCODE -ne 0) { Get-Content direct-controls.log -Tail 30; exit $LASTEXITCODE }
    $controls = Get-Content -Raw -LiteralPath direct-controls.log
    foreach ($route in 'Direct', 'DirectOwnHolder') {
        foreach ($expected in "2  $route / existing: same", "2  $route / reference unshared: same", "2  $route verified / $($route): same") {
            Assert-Line $controls $expected 'A direct control'
        }
    }
    if ($controls -notmatch '(?m)^\s*[1-9]\d*  direct/keep-window-walk-confirmed\s*$' -or $controls -match 'DIFFERENT' -or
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
    # Nothing differs from today's route any more, the static ledger included (forty-one programs did on November 29).
    foreach ($log in $core, $conformance) {
        if ($log -match 'DIFFERENT') { throw 'A direct route differs from today''s route or from the reference.' }
        if ($log -match 'a ledger field other than work differs') { throw 'A ledger field other than work differs.' }
    }
    foreach ($expected in '2333  Direct verified / Direct: same', '2333  DirectOwnHolder verified / DirectOwnHolder: same',
             '2333  Direct / existing: same', '2333  DirectOwnHolder / existing: same',
             '2333  Direct / reference unshared: same', '2333  DirectOwnHolder / reference unshared: same') {
        Assert-Line $core $expected 'The hand corpus'
    }
    if ($conformance -notmatch '(?m)^== (\d+) programs ==\s*$') { throw 'The conformance corpus reports no total.' }
    $count = $Matches[1]
    foreach ($expected in "$count  Direct / existing: same", "$count  DirectOwnHolder / existing: same",
             "$count  Direct / reference unshared: same", "$count  DirectOwnHolder / reference unshared: same") {
        Assert-Line $conformance $expected 'The conformance corpus'
    }
    # Sixteen class layouts lose their width with the shortcut; today only the two layouts without opens or rows do.
    $widths = Get-Content -Raw -LiteralPath direct-widths.log
    $free = '(?m)^\s*{0}\s+last selection, every counter the same at both widths: True\s*$'
    if ([regex]::Matches($widths, ($free -f 'DirectOwnHolder')).Count -ne 16) { throw 'Unexpected width result for the direct shortcut.' }
    if ([regex]::Matches($widths, ($free -f 'Existing')).Count -ne 2) { throw 'Unexpected width result for the existing route.' }
    exit 0
}

if ($Limits) {
    # Every arm runs the same source through the public engine entry (KatLangEngine.RunAsync): today's route, the
    # ordinary walk forced where today's route takes the shipped empty shortcut, the direct candidate, the redirect
    # and the reference without the share. Each command's exit code is part of its result.
    function Invoke-Limit([string]$Name, [int]$Expected, [string[]]$Arguments) {
        dotnet $probe @Arguments *> "$Name.log"
        if ($LASTEXITCODE -ne $Expected) { Get-Content "$Name.log" -Tail 30; throw "$Name ended with exit code $LASTEXITCODE, expected $Expected. See $dest/$Name.log" }
        Get-Content -Raw -LiteralPath "$Name.log"
    }

    # 1. The Q1 and direct-shortcut corpora: no arm differs in outcome or in any ledger field.
    $corpus = Invoke-Limit 'limits-corpus' 0 @('limits-corpus')
    foreach ($arm in 'direct', 'forced-walk', 'redirect', 'reference') { Assert-Line $corpus "2333  limits: $arm / today: same" 'The corpora on the limits arms' }
    if ($corpus -match 'DIFFERENT|NOT DETERMINISTIC') { throw 'An arm differs on the Q1 corpora.' }
    $conformance = Invoke-Limit 'limits-conformance' 0 @('limits-conformance', (Join-Path $repo 'conformance/features'))
    if ($conformance -notmatch '(?m)^== ([1-9]\d*) programs ==\s*$') { throw 'Missing conformance programs.' }
    $count = $Matches[1]
    foreach ($arm in 'direct', 'forced-walk', 'redirect', 'reference') { Assert-Line $conformance "$count  limits: $arm / today: same" 'Conformance on all limits arms' }

    # 2. Owner-sensitive modules under thirteen holders: the arms differ in static work under ONE holder, the
    #    branching chain inside sixteen owners, and nowhere in outcome or in another ledger field.
    $scan = Invoke-Limit 'limits-scan' 0 @('limits-scan')
    if ($scan -match 'DIFFERENT (public outcome|ledger field)|NOT DETERMINISTIC') { throw 'An arm differs in more than static work.' }
    $differing = [regex]::Matches($scan, '(?m)^\s*limits: [a-z-]+ / today \[([^\]]+)\] work:')
    if ($differing.Count -eq 0) { throw 'The scan found no charge difference.' }
    foreach ($match in $differing) {
        if (-not $match.Groups[1].Value.EndsWith('/sixteen-owner-chain')) { throw "A charge difference outside the sixteen-owner chain: $($match.Value)" }
    }
    Assert-Line $scan '429  limits: programs that succeed today' 'The scan'

    # 3. The footprint bound: the arms agree up to fifteen owners and differ from sixteen on.
    $owners = Invoke-Limit 'limits-owners' 3 @('limits-owners', 'literal+inside', '12', '13', '18')
    foreach ($count in 13, 14, 15) { if ($owners -notmatch "(?m)^\s*$count owners: [^<\r\n]*\r?$") { throw "The arms differ at $count owners." } }
    foreach ($count in 16, 17, 18) { if ($owners -notmatch "(?m)^\s*$count owners: .*<-- differs\s*$") { throw "The arms agree at $count owners." } }

    # 4. THE ADMITTED BOUND, REACHED THROUGH SOURCE. A module with a literal row (today's route walks it): at 21 links
    #    every arm accepts, at 22 the walked arms are refused by the operation's work bound and the candidates succeed.
    $walked = Invoke-Limit 'limits-links-literal' 1 @('limits-links', 'literal+inside@16', '20', '23')
    Assert-Text $walked '21 links: today accepts, 233747 of 1119232; forced-walk accepts, 233747 of 1119232; direct accepts, 13027 of 1119232' 'The 21-link program'
    Assert-Text $walked '22 links: today REFUSED at 1147904; forced-walk REFUSED at 1147904; direct accepts, 13518 of 1147904; redirect accepts, 13518 of 1147904; reference REFUSED at 1147904' 'The 22-link program'
    Assert-Text $walked '== first differing public outcome: 22 links' 'The first differing outcome'
    Assert-Text $walked 'today        EvalFailure StaticStructureLimitExceeded at [84:1, 84:6): while evaluating call to G1: Static structure analysis exceeded its resource bound. The static operation exceeded its work bound (1147904).' 'The refusal'
    Assert-Text $walked 'Charged = 1147904, Requested = 1, Bound = 1147904, Stage = settlement frame (PendingResolution.ChargeFrame)' 'The refused charge'
    Assert-Text $walked "with that ledger's bound lifted: Success 1 1; whole work 4051100" 'The lifted bound'
    Assert-Line $walked 'direct       Success 1 1' 'The direct candidate'
    Assert-Line $walked 'redirect     Success 1 1' 'The redirect'
    #    The same member in a module with no opens and no rows (the SHIPPED shortcut skips its walk): today's route
    #    succeeds where the forced walk and the reference are refused. The same accounting, the other way round.
    $skipped = Invoke-Limit 'limits-links-none' 1 @('limits-links', 'none+inside@16', '20', '23')
    Assert-Text $skipped '22 links: today accepts, 13518 of 1145856; forced-walk REFUSED at 1145856; direct accepts, 13518 of 1145856; redirect accepts, 13518 of 1145856; reference REFUSED at 1145856' 'The shipped shortcut at 22 links'
    Assert-Line $skipped 'today        Success 1 1' 'The shipped shortcut'
    #    A root open instead of the row is walked in the same way.
    $opened = Invoke-Limit 'limits-links-open' 1 @('limits-links', 'open+inside@16', '21', '22')
    Assert-Text $opened '22 links: today REFUSED at 1170432; forced-walk REFUSED at 1170432; direct accepts, 13518 of 1170432; redirect accepts, 13518 of 1170432; reference REFUSED at 1170432' 'The root open at 22 links'

    # 5. ADJACENT WORK BOUNDS (scratch seam: one ledger's bound replaced). At 21 links every bound from the
    #    candidates' whole charge up to one below the walked arms' separates them; the old witness has none.
    $boundary = Invoke-Limit 'limits-boundary-21' 1 @('limits-boundary', 'heavy/literal+inside@16/21/0', '1')
    Assert-Line $boundary 'bound 13026: today REFUSES; forced-walk REFUSES; direct REFUSES; redirect REFUSES; reference REFUSES;  (one outcome)' 'Adjacent bounds'
    Assert-Line $boundary 'bound 13027: today REFUSES; forced-walk REFUSES; direct accepts; redirect accepts; reference REFUSES;  DIFFERENT OUTCOMES' 'Adjacent bounds'
    Assert-Line $boundary 'bound 233746: today REFUSES; forced-walk REFUSES; direct accepts; redirect accepts; reference REFUSES;  DIFFERENT OUTCOMES' 'Adjacent bounds'
    Assert-Line $boundary 'bound 233747: today accepts; forced-walk accepts; direct accepts; redirect accepts; reference accepts;  (one outcome)' 'Adjacent bounds'
    $old = Invoke-Limit 'limits-boundary-witness' 0 @('limits-boundary', 'minimal/literal/lazy-second-read', '1')
    Assert-Text $old '== no bound separates the arms' 'The minimal witness'

    # 6. Controls. Every supported host limit has the same smallest accepted value and the same refusal one below it
    #    on every arm; cancellation ends every arm in cancellation, never in a refusal; a live token changes nothing.
    $hostLimits = Invoke-Limit 'limits-host' 0 @('limits-host', 'heavy/literal+inside@16/12/0')
    if ([regex]::Matches($hostLimits, '(?m)^\s*every arm agrees\s*$').Count -ne 6) { throw 'A supported host limit separates the arms.' }
    $envelope = Invoke-Limit 'limits-envelope' 0 @('limits-envelope', 'heavy/literal+inside@16/22/0')
    Write-Output $envelope
    $cancel = Invoke-Limit 'limits-cancel' 0 @('limits-cancel', 'heavy/literal+inside@16/12/0', '1')
    if ($cancel -match 'UNEXPECTED|DIFFERS') { throw 'The cancellation control failed.' }
    $cancelRefused = Invoke-Limit 'limits-cancel-refused' 0 @('limits-cancel', 'heavy/literal+inside@16/22/0', '1')
    if ($cancelRefused -match 'UNEXPECTED|DIFFERS') { throw 'The cancellation control failed on the refused program.' }

    # 7. THE UNMODIFIED LIBRARY, through the public engine alone: the same three programs, exported as files.
    foreach ($pair in @('walked-22', 'heavy/literal+inside@16/22/0'), @('skipped-22', 'heavy/none+inside@16/22/0'), @('walked-21', 'heavy/literal+inside@16/21/0')) {
        dotnet $probe limits-export $pair[1] (Join-Path $dest "programs/$($pair[0])") *>> export.log
        if ($LASTEXITCODE -ne 0) { Get-Content export.log -Tail 10; exit $LASTEXITCODE }
    }
    [IO.Directory]::CreateDirectory((Join-Path $dest 'pristine/check')) | Out-Null
    Copy-Item -LiteralPath (Join-Path $PSScriptRoot 'public-check/public-check.csproj.template') -Destination (Join-Path $dest 'pristine/check/check.csproj')
    Copy-Item -LiteralPath (Join-Path $PSScriptRoot 'public-check/Program.cs') -Destination (Join-Path $dest 'pristine/check/Program.cs')
    dotnet build pristine/check/check.csproj -c Release -nologo -v q *> build-public-check.log
    if ($LASTEXITCODE -ne 0) { Get-Content build-public-check.log | Select-Object -Last 30; exit $LASTEXITCODE }
    dotnet (Join-Path $dest 'pristine/check/bin/Release/net11.0/PublicCheck.dll') (Join-Path $dest 'programs/walked-21') (Join-Path $dest 'programs/skipped-22') (Join-Path $dest 'programs/walked-22') *> public-check.log
    if ($LASTEXITCODE -ne 0) { Get-Content public-check.log -Tail 10; exit $LASTEXITCODE }
    $public = Get-Content -Raw -LiteralPath public-check.log
    Assert-Line $public 'walked-21: Success 1 1' 'The unmodified library'
    Assert-Line $public 'skipped-22: Success 1 1' 'The unmodified library'
    Assert-Text $public 'walked-22: EvalFailure StaticStructureLimitExceeded at [84:1, 84:6): while evaluating call to G1: Static structure analysis exceeded its resource bound. The static operation exceeded its work bound (1147904).' 'The unmodified library'
    $walkRefusal = ($public -split '\r?\n' | Where-Object { $_.StartsWith('walked-22:') })
    foreach ($bytes in 2248703, 2248704) {
        dotnet (Join-Path $dest 'pristine/check/bin/Release/net11.0/PublicCheck.dll') --bytes $bytes (Join-Path $dest 'programs/walked-22') *> "public-$bytes.log"
        if ($LASTEXITCODE -ne 0) { Get-Content "public-$bytes.log" -Tail 10; exit $LASTEXITCODE }
        Assert-Line (Get-Content -Raw "public-$bytes.log") $walkRefusal 'The adjacent host envelope on the unmodified library'
    }

    Write-Output "Scratch tree and full logs in $dest"
    Write-Output '== the module with a literal row (limits-links-literal.log)'
    Get-Content limits-links-literal.log | Where-Object { $_ }
    Write-Output '== the shipped shortcut (limits-links-none.log)'
    Get-Content limits-links-none.log | Select-String -Pattern 'links:' | ForEach-Object { $_.Line }
    Write-Output '== the unmodified library (public-check.log)'
    Get-Content public-check.log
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
    if ($log -notmatch '(?m)^== (\d+) programs ==\s*$') { throw "The $suite sweep reports no total." }
    $count = $Matches[1]
    if ($suite -eq 'core' -and $count -ne '2324') { throw "The hand corpus holds $count programs, expected 2324." }
    foreach ($metric in 'A/A control (existing twice)', 'owner-free speculative redirect / existing',
             'oracle pass perturbs nothing (existing)', 'oracle pass perturbs nothing (redirect)',
             'redirect (bounded class) / existing', 'existing shared / reference unshared') {
        Assert-Line $log "$count  $($metric): same" "The $suite sweep"
    }
    if ($log -notmatch '(?m)^\s*[1-9]\d*  oracle/provider-slots-at-read-addresses\s*$') { throw "$suite observed no provider slots" }
    # Nothing differs from today's route any more, the static ledger included (forty programs did on November 29).
    if ($log -match 'DIFFERENT|ledger differs') { throw "Unexpected $suite result: a comparison differs." }
}
exit 0
