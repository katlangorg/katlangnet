# Rebuilds the Q1 probe from a repository checkout and runs its experiments. Nothing in the repository is changed:
# the tracked library sources are copied to a new temporary directory, instrumented there and built there.
#   pwsh -NoProfile -File ./reproduce.ps1 -Repository D:\Projects\katlangnet
# -WitnessOnly stops after the minimal witness. -Direct runs, after that witness, only the follow-up experiment of
# November 29, 2026: the direct empty-seed shortcut for the bounded class against today's route (both corpora and
# the two-width counters), instead of the Q1 sweeps. -Limits runs, after that witness, only the limits experiment of
# November 30, 2026: whether the static-work charge can decide between acceptance and refusal of a later selection.
# -Views runs, after that witness, only the view-specific memo experiment of December 1, 2026: the summary memo keeps
# the resolved and the classified view apart, or binds a contextual hit to the requested view, against today's route,
# the forced walk, the reference, the direct shortcut and the A2 redirect, with a search for the opposite direction.
# -Retention runs, after that witness, only the rebuilt allocation and retained-heap measurement (one child process
# per arm, module root, holder and width). -Compatibility builds the test project against the same instrumented
# library in a scratch copy of the tracked tree and runs six classes under production's memo, Apart and Bind.
#
# The expectations below are those of the commit the decision brief names for each experiment. The script copies the
# CURRENT library sources, so at another commit the measured charges may differ and a check fails by design: the
# figures of November 29 (368 against 366, 213 against 211, forty and forty-one differing programs) reproduce with
# the script of the commits that section of the brief names.
param([Parameter(Mandatory)][string]$Repository, [switch]$WitnessOnly, [switch]$Direct, [switch]$Limits,
      [switch]$Views, [switch]$Retention, [switch]$Compatibility, [ValidateSet('e58d2ae4', '30b9149c')][string]$SixAt)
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
foreach ($source in 'Program.cs', 'Limits.cs', 'Views.cs', 'Retention.cs') {
    Copy-Item -LiteralPath (Join-Path $PSScriptRoot "probe/$source") -Destination (Join-Path $dest "probe/$source")
}
foreach ($source in 'Q1Probe.cs', 'LimitProbe.cs', 'ViewProbe.cs') {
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

function Invoke-Probe([string]$Name, [int]$Expected, [string[]]$Arguments) {
    dotnet $probe @Arguments *> "$Name.log"
    if ($LASTEXITCODE -ne $Expected) { Get-Content "$Name.log" -Tail 30; throw "$Name ended with exit code $LASTEXITCODE, expected $Expected. See $dest/$Name.log" }
    Get-Content -Raw -LiteralPath "$Name.log"
}

function Assert-Count([string]$Log, [int]$Count, [string]$Key, [string]$What) {
    Assert-Line $Log "$Count  $Key" $What
}

# A table line whatever its column padding.
function Assert-Words([string]$Log, [string]$Line, [string]$What) {
    Assert-Line ($Log -replace '[ 	]+', ' ') ($Line -replace '[ 	]+', ' ') $What
}

if ($Views) {
    # Eleven arms through the public engine: the limits experiment's five (today, forced-walk, direct, redirect,
    # reference) and each view-specific memo (apart, bind) on today's route, the forced walk and the reference.
    $memoArms = 'apart', 'apart-forced', 'apart-reference', 'bind', 'bind-forced', 'bind-reference'

    # 1. THE FOOTPRINT MEMBERSHIP. Inside sixteen owners the walked routes read one membership more (an off-chain owner)
    #    and their settlements outgrow the footprint; with either memo no route does, the forced walk and the reference
    #    included, and every route charges what the skipped routes charge.
    $owners = Invoke-Probe 'views-owners' 3 @('views-owners', 'literal+inside', '12', '13', '18')
    foreach ($arm in 'today', 'forced-walk', 'reference') { Assert-Words $owners "$arm 11412 (4119) [466 / 1]" 'Sixteen owners, walked' }
    foreach ($arm in @('direct', 'redirect') + $memoArms) { Assert-Words $owners "$arm 8608 (1315) [0 / 0]" 'Sixteen owners, either view memo' }
    foreach ($arm in @('direct', 'redirect') + $memoArms) { Assert-Words $owners "$arm 11894 (5817) [466 / 0]" 'Seventeen owners, either view memo' }

    # 2. THE ADMITTED BOUND. At 22 links every memo arm accepts the selection the walked routes are refused, at the
    #    skipped routes' charge and with every other ledger field equal; also for the module the shipped shortcut skips.
    function Get-Accepts([int]$Work, [int]$Bound) { (@('direct', 'redirect') + $memoArms | ForEach-Object { "$_ accepts, $Work of $Bound" }) }
    function Get-Line([int]$Links, [string]$Walked, [int]$Work, [int]$Bound) {
        $skipped = Get-Accepts $Work $Bound
        "$Links links: today $Walked; forced-walk $Walked; $($skipped[0]); $($skipped[1]); reference $Walked; " + ($skipped[2..7] -join '; ')
    }
    $literal = Invoke-Probe 'views-links-literal' 1 @('views-links', 'literal+inside@16', '20', '23')
    Assert-Text $literal (Get-Line 20 'accepts, 148890 of 1090560' 12536 1090560) 'The 20-link program, literal row'
    Assert-Text $literal (Get-Line 21 'accepts, 233747 of 1119232' 13027 1119232) 'The 21-link program, literal row'
    Assert-Text $literal (Get-Line 22 'REFUSED at 1147904' 13518 1147904) 'The 22-link program, literal row'
    Assert-Text $literal (Get-Line 23 'REFUSED at 1176576' 14009 1176576) 'The 23-link program, literal row'
    Assert-Text $literal "with that ledger's bound lifted: Success 1 1, whole work 4051100" 'The lifted bound at 22 links'
    Assert-Text $literal "with that ledger's bound lifted: Success 1 1, whole work 6548008" 'The lifted bound at 23 links'
    if ($literal -cmatch 'LEDGER FIELDS OTHER THAN WORK DIFFER') { throw 'Completing a selection changed a ledger field other than work.' }
    $none = Invoke-Probe 'views-links-none' 1 @('views-links', 'none+inside@16', '21', '22')
    $skipped = (Get-Accepts 13518 1145856)
    Assert-Text $none ("22 links: today accepts, 13518 of 1145856; forced-walk REFUSED at 1145856; $($skipped[0]); $($skipped[1]); reference REFUSED at 1145856; " + ($skipped[2..7] -join '; ')) 'The 22-link program, no opens or rows'
    $opened = Invoke-Probe 'views-links-open' 1 @('views-links', 'open+inside@16', '21', '22')
    Assert-Text $opened (Get-Line 21 'accepts, 233747 of 1141760' 13027 1141760) 'The 21-link program, root open'
    Assert-Text $opened (Get-Line 22 'REFUSED at 1170432' 13518 1170432) 'The 22-link program, root open'
    foreach ($log in $none, $opened) { if ($log -cmatch 'LEDGER FIELDS OTHER THAN WORK DIFFER') { throw 'Completing a selection changed a ledger field other than work.' } }

    # 3. THE CORPORA: nothing else differs. The Q1 and direct-shortcut corpora and the conformance corpus charge every
    #    arm what today's route charges; the owner-sensitive programs differ only where the skipped routes do.
    $corpus = Invoke-Probe 'views-corpus' 0 @('views-corpus')
    foreach ($arm in @('forced-walk', 'direct', 'redirect', 'reference') + $memoArms) { Assert-Count $corpus 2333 "views: $arm / today: same" 'The hand corpus' }
    foreach ($arm in $memoArms) { Assert-Count $corpus 0 "views: off-chain owners, $arm" 'The hand corpus' }
    $conformance = Invoke-Probe 'views-conformance' 0 @('views-conformance', (Join-Path $repo 'conformance/features'))
    if ($conformance -notmatch '(?m)^== ([1-9]\d*) programs ==\s*$') { throw 'Missing conformance programs.' }
    $count = $Matches[1]
    foreach ($arm in @('forced-walk', 'direct', 'redirect', 'reference') + $memoArms) { Assert-Count $conformance $count "views: $arm / today: same" 'The conformance corpus' }
    $scan = Invoke-Probe 'views-scan' 0 @('views-scan')
    foreach ($arm in @('direct', 'redirect') + $memoArms) {
        Assert-Count $scan 18 "views: $arm / today: charges less" 'The owner-sensitive programs'
        Assert-Count $scan 411 "views: $arm / today: same" 'The owner-sensitive programs'
    }
    foreach ($memo in 'apart', 'bind') { Assert-Count $scan 286 "views: $memo / direct (class of Q2): same" 'The owner-sensitive programs' }
    foreach ($log in $corpus, $conformance, $scan) {
        if ($log -cmatch 'views: [^\r\n]+: DIFFERENT') { throw 'View comparison changed a public outcome or a recorded ledger.' }
        if ($log -cmatch 'views: (direct|redirect|apart[a-z-]*|bind[a-z-]*) / today: (CHARGES MORE|DIFFERENT)') { throw 'A candidate charges more than today''s route or differs in more than work.' }
    }

    # 4. HOW BIND IS BUILT MATTERS. Rebinding each stored seed once (per pair, or through the union of every pair's map)
    #    charges what today's route charges; fresh copies at every hit charge one settlement frame more in 35 programs.
    $variants = Invoke-Probe 'views-bind-variants' 0 @('views-bind-variants')
    Assert-Count $variants 2333 'views: bind / today: same' 'The Bind variants'
    Assert-Count $variants 2333 'views: bind-union / today: same' 'The Bind variants'
    Assert-Count $variants 35 'views: bind-fresh / today: CHARGES MORE at some selection' 'The Bind variants'
    $witness = Invoke-Probe 'views-witnesses' 0 @('views-witnesses')
    Assert-Text $witness 'views: bind-fresh / today [witness/fresh-copy-bind] MORE work at a selection: 501/109 whole 685/151 / 501/110 whole 685/152' 'The fresh-copy witness'
    foreach ($arm in 'direct', 'redirect', 'apart', 'bind', 'bind-union') { Assert-Count $witness 1 "views: $arm / today: same" 'The fresh-copy witness' }

    # 5. THE OPPOSITE DIRECTION, a bounded negative search: generated and random owner-sensitive programs on today's
    #    route and the four candidates. No candidate refuses where today's route accepts, and none charges more.
    $opposite = Invoke-Probe 'views-opposite' 0 @('views-opposite')
    Assert-Count $opposite 1320 'views: programs that succeed today' 'The generated family'
    $random = Invoke-Probe 'views-random' 0 @('views-random', '3000', '20261201')
    Assert-Count $random 3000 'views: programs that succeed today' 'The random family'
    $general = Invoke-Probe 'views-general-row' 0 @('views-program', 'opposite/minimal/row/16/chain-first')
    foreach ($arm in @('today', 'direct', 'redirect') + $memoArms) {
        $later = if ($arm -in $memoArms) { 5404 } else { 5512 }
        if ($general -notmatch "(?m)^\s*$arm\s+work [\d/]+ whole \d+/$later/$later/$later;") {
            throw "$arm did not reproduce the later selections of the general-row module."
        }
    }
    $export = Invoke-Probe 'views-list-witness' 0 @('views-list', 'witness/fresh-copy-bind')
    foreach ($file in 'main.kat','lib.kat','litmod.kat') { Assert-Text $export $file 'The reduced witness and its modules' }
    foreach ($log in $opposite, $random) {
        if ($log -cmatch 'CHARGES MORE|DIFFERENT|REFUSES WHERE TODAY ACCEPTS') { throw 'A candidate charges more, refuses or differs in the opposite-direction search.' }
    }

    # 6. THE MEMO ITSELF. Production answers exact requests for the classified view with the resolved view's entries
    #    (every hit across bodies is such a pair); Apart never does; under Bind every rebound hit equals the requested
    #    view's own summary from a fresh memo without the share. Q1's oracles run in every memo, and every run has the
    #    outcome, materializations, exposure metadata, downloads and ledgers of a production run.
    $features = Join-Path $repo 'conformance/features'
    $census = Invoke-Probe 'census-core-Production' 0 @('views-census', 'Production', 'core')
    Assert-Count $census 28842 'views/hit/Production/resolved-entry-for-classified-request' 'The production census'
    $census = Invoke-Probe 'census-conformance-Production' 0 @('views-census', 'Production', 'conformance', $features)
    Assert-Count $census 3921 'views/hit/Production/resolved-entry-for-classified-request' 'The production census'
    $oracle = Invoke-Probe 'oracle-core-Production' 0 @('views-oracle', 'Production', 'core')
    Assert-Count $oracle 8383 'live/exact-read-of-a-classified-body/Existing/class/contextual-hit/returns-R-owned' 'Production''s exact reads'
    foreach ($memo in 'Apart', 'Bind') {
        foreach ($set in @(@('core', 2333, $null), @('conformance', 1184, $features))) {
            $arguments = @('views-oracle', $memo, $set[0]) + @($set[2] | Where-Object { $_ })
            $oracle = Invoke-Probe "oracle-$($set[0])-$memo" 0 $arguments
            Assert-Count $oracle $set[1] "$memo with oracles / production: same" "The $memo memo with oracles"
            if ($oracle -cmatch 'returns-R-owned|FINDING|another-body') { throw "The $memo memo returned a resolved-view owner or a finding on $($set[0])." }
        }
    }
    Assert-Count (Get-Content -Raw -LiteralPath 'oracle-core-Bind.log') 187783 'views/bind/rebound-equals-own-summary/resolved-entry-for-classified-request' 'Bind''s rebound hits'
    Assert-Count (Get-Content -Raw -LiteralPath 'oracle-conformance-Bind.log') 39495 'views/bind/rebound-equals-own-summary/resolved-entry-for-classified-request' 'Bind''s rebound hits'
    Write-Output "Scratch tree and full logs in $dest"
    foreach ($log in 'views-owners', 'views-links-literal', 'views-links-none') { Write-Output "== $log.log"; Get-Content "$log.log" | Where-Object { $_ } | ForEach-Object { $_.Substring(0, [Math]::Min(240, $_.Length)) } }
    exit 0
}

if ($Retention) {
    # THE REBUILT MEASUREMENT (the November 27 archive is lost). One child process per arm, module root, holder and
    # width runs the six-branch program twice and measures the second round. Allocations and heap are printed and
    # quoted by the brief, not checked; the counters are deterministic and are checked here, at 4,000 members.
    $matrix = Invoke-Probe 'retention' 0 @('retention-matrix', '250', '1000', '4000')
    $expected = @(
        # A branch that only holds the module. The shipped shortcut's class costs one evaluation; with a literal row, a
        # root open or a general row today's route evaluates the width at every later selection; the direct shortcut
        # does not, where it applies; A2 keeps the whole summary at the first later selection; the memos are today's.
        'counters plain/held-only/4000 today: evaluations 4004/1/1/1/1/1 | kept 0/0/0/0/0/0 | adopted 0/0/0/0/0/0 | published 0',
        'counters literal/held-only/4000 today: evaluations 4004/4002/4002/4002/4002/4002 | kept 0/0/0/0/0/0 | adopted 0/0/0/0/0/0 | published 0',
        'counters literal/held-only/4000 direct: evaluations 4004/1/1/1/1/1 | kept 0/0/0/0/0/0 | adopted 0/0/0/0/0/0 | published 0',
        'counters literal/held-only/4000 redirect: evaluations 4004/4002/1/1/1/1 | kept 0/1/0/0/0/0 | adopted 0/0/1/1/1/1 | published 1',
        'counters literal/held-only/4000 apart: evaluations 4004/4002/4002/4002/4002/4002 | kept 0/0/0/0/0/0 | adopted 0/0/0/0/0/0 | published 0',
        'counters literal/held-only/4000 bind: evaluations 4004/4002/4002/4002/4002/4002 | kept 0/0/0/0/0/0 | adopted 0/0/0/0/0/0 | published 0',
        'counters open/held-only/4000 direct: evaluations 4005/1/1/1/1/1 | kept 0/0/0/0/0/0 | adopted 0/0/0/0/0/0 | published 0',
        'counters open/held-only/4000 redirect: evaluations 4005/4002/1/1/1/1 | kept 0/1/0/0/0/0 | adopted 0/0/1/1/1/1 | published 1',
        'counters row/held-only/4000 direct: evaluations 4004/4002/4002/4002/4002/4002 | kept 0/0/0/0/0/0 | adopted 0/0/0/0/0/0 | published 0',
        'counters row/held-only/4000 redirect-all: evaluations 4004/4002/1/1/1/1 | kept 0/1/0/0/0/0 | adopted 0/0/1/1/1/1 | published 1',
        # A branch that reads a member. The shipped shortcut's class keeps three entries; with a row or an open today's
        # route walks both views at every later selection and keeps nothing; the direct shortcut and A2 keep at the
        # first later selection; Apart keeps the same entries but still walks the resolved view; Bind keeps nothing.
        'counters plain/member-read/4000 today: evaluations 4004/8003/1/1/1/1 | kept 0/2/1/0/0/0 | adopted 0/0/2/3/3/3 | published 3',
        'counters literal/member-read/4000 today: evaluations 4004/8003/8003/8003/8003/8003 | kept 0/0/0/0/0/0 | adopted 0/0/0/0/0/0 | published 0',
        'counters literal/member-read/4000 direct: evaluations 4004/8003/1/1/1/1 | kept 0/2/1/0/0/0 | adopted 0/0/2/3/3/3 | published 3',
        'counters literal/member-read/4000 redirect: evaluations 4004/8003/1/1/1/1 | kept 0/2/1/0/0/0 | adopted 0/0/2/3/3/3 | published 3',
        'counters literal/member-read/4000 apart: evaluations 4004/12004/4002/4002/4002/4002 | kept 0/2/1/0/0/0 | adopted 0/0/2/3/3/3 | published 3',
        'counters literal/member-read/4000 bind: evaluations 4004/8003/8003/8003/8003/8003 | kept 0/0/0/0/0/0 | adopted 0/0/0/0/0/0 | published 0',
        'counters row/member-read/4000 apart: evaluations 4004/12004/4002/4002/4002/4002 | kept 0/2/1/0/0/0 | adopted 0/0/2/3/3/3 | published 3',
        'counters row/member-read/4000 redirect-all: evaluations 4004/8003/1/1/1/1 | kept 0/2/1/0/0/0 | adopted 0/0/2/3/3/3 | published 3'
    )
    foreach ($line in $expected) { Assert-Text $matrix $line 'The retention counters' }
    Write-Output "Scratch tree and full logs in $dest"
    Get-Content retention.log
    exit 0
}

if ($Compatibility) {
    # WHICH TRACKED TESTS EACH MEMO FLIPS. A scratch copy of the tracked tree (tests, tools and the files they read)
    # with the instrumented library; the probe's memo starts as Q1_MEMO names it. The six classes are those of the
    # compatibility evidence of November 27, the slow test of December 1 included.
    $compat = Join-Path $dest 'compat'
    foreach ($file in (git -C $repo ls-files -- dotnet global.json KatLangVersion.props AGENTS.md conformance docs/design lean/KatLang.lean)) {
        $target = Join-Path $compat $file
        [IO.Directory]::CreateDirectory([IO.Path]::GetDirectoryName($target)) | Out-Null
        Copy-Item -LiteralPath (Join-Path $repo $file) -Destination $target
    }
    Copy-Item -LiteralPath (Join-Path $PSScriptRoot 'instrument.py') -Destination $compat
    foreach ($source in 'Q1Probe.cs', 'LimitProbe.cs', 'ViewProbe.cs') {
        Copy-Item -LiteralPath (Join-Path $PSScriptRoot $source) -Destination (Join-Path $compat "dotnet/src/KatLang/$source")
    }
    python (Join-Path $compat 'instrument.py') $repo
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    $pwshArguments = @(& "$PSScriptRoot/../../../../scripts/get-test-pwsh-arguments.ps1")
    $tests = Join-Path $compat 'dotnet/tests/KatLang.Tests/KatLang.Tests.csproj'
    dotnet build $tests -nologo -v q *> build-compat.log
    if ($LASTEXITCODE -ne 0) { Get-Content build-compat.log | Select-Object -Last 30; exit $LASTEXITCODE }
    $classes = 'CompletedProviderSummaryTests', 'CompletedModuleSpliceTests', 'DeferredInlineOpenTargetExposureTests',
        'DeferredAttemptCacheRetentionTests', 'DeferredMaterializationCancellationTests', 'DeferredRegionSourceAccountingTests'
    $filter = ($classes | ForEach-Object { "FullyQualifiedName~KatLang.Tests.$_." }) -join '|'
    $flipped = @{}
    foreach ($memo in 'Production', 'Apart', 'Bind') {
        $env:Q1_MEMO = $memo
        try {
            dotnet test $tests --no-build @pwshArguments --filter $filter *> "compat-$memo.log"
            $testExit = $LASTEXITCODE
        } finally { Remove-Item Env:Q1_MEMO }
        $log = Get-Content -Raw -LiteralPath "compat-$memo.log"
        if ($log -notmatch '(?m)Failed:\s+(\d+), Passed:\s+(\d+), Skipped:\s+0, Total:\s+545\b') { throw "Incomplete $memo run. See $dest/compat-$memo.log" }
        $failed = [int]$Matches[1]
        $expectedFailures = @{ Production = 0; Apart = 24; Bind = 3 }[$memo]
        $expectedExit = if ($expectedFailures) { 1 } else { 0 }
        if ($testExit -ne $expectedExit -or $failed -ne $expectedFailures -or $failed + [int]$Matches[2] -ne 545) {
            throw "$memo completed with exit $testExit and $failed failures. See $dest/compat-$memo.log"
        }
        $flipped[$memo] = @([regex]::Matches($log, '(?m)^\s+Failed (KatLang\.Tests\.[A-Za-z]+\.[A-Za-z_]+)') | ForEach-Object { $_.Groups[1].Value } | Group-Object | ForEach-Object { "$($_.Count)  $($_.Name)" } | Sort-Object)
        Write-Output "== $memo flips $failed of 545 tests"
        $flipped[$memo] | ForEach-Object { Write-Output "   $_" }
    }
    $charge = @('2  KatLang.Tests.CompletedProviderSummaryTests.ALaterSelectionInsideSixteenOwners_IsRefusedAtTwentyTwoLinks_OnlyWhereTheResolvedViewIsWalked',
        '1  KatLang.Tests.CompletedProviderSummaryTests.WalkingTheResolvedView_CostsEveryLaterReaderOneFootprintMembership')
    $keeping = @('9  KatLang.Tests.CompletedProviderSummaryTests.AModuleWithOpensOrALiteralRow_IsStillWalked_AndALaterReadPaysTheReferencesFrames',
        '5  KatLang.Tests.CompletedProviderSummaryTests.BranchOwnedModuleWithOutputOrOpens_SummarizesBothViewsAtEverySelection_AndKeepsNothing',
        '7  KatLang.Tests.CompletedProviderSummaryTests.TheResolvedAndTheClassifiedView_SummarizeAlikeUnderDifferentOwners_AndOneMemoMixesThem')
    if ($flipped['Production'].Count -ne 0) { throw 'A test fails on the instrumented library with production''s memo.' }
    if (Compare-Object $flipped['Bind'] ($charge | Sort-Object)) { throw 'Bind flips other tests than the two charge pins.' }
    if (Compare-Object $flipped['Apart'] (($charge + $keeping) | Sort-Object)) { throw 'Apart flips other tests than the charge pins and the keeping pins.' }
    Write-Output "Scratch tree and full logs in $dest"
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
