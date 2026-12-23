#requires -Version 7.4
# Source discovery is independent of the compiled declaration inventory.
# Match on module, fully qualified name and source line. A new or unimported
# theorem cannot be silently omitted from the checks at the Lake root.
function Assert-ProofInventory {
    param([Parameter(Mandatory)][AllowEmptyString()][string[]]$Messages)

    $claims = [Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
    $original = @()
    $m2 = 0
    $m3 = 0
    foreach ($file in Get-ChildItem 'Proofs','Relations' -File -Recurse -Filter '*.lean') {
        $module = [IO.Path]::GetRelativePath($PWD.Path, $file.FullName) -creplace '\.lean$', ''
        $module = $module.Replace('\', '.').Replace('/', '.')
        $scopes = [Collections.Generic.List[string]]::new()
        $line = 0
        foreach ($text in Get-Content -LiteralPath $file.FullName) {
            $line++
            if ($module.StartsWith('Relations.') -and $text -cmatch '^\s*(?:public\s+)?import\s+Proofs\.') {
                throw "A relation must be independent of its proofs ($module line $line)"
            }
            if ($text -cmatch '^namespace (\S+)$') {
                $scopes.Add($Matches[1])
            } elseif ($text -cmatch '^end (\S+)$') {
                if (!$scopes.Count -or $scopes[-1] -cne $Matches[1]) { throw "Unmatched scope in $module" }
                $scopes.RemoveAt($scopes.Count - 1)
            } elseif ($text -cmatch '^[ \t]*(?:@\[[^]]+\] )*(?:theorem|lemma) ([^\s:]+)') {
                $name = ($scopes -join '.') + '.' + $Matches[1]
                if (!$claims.Add("$module $name at $line")) { throw "Duplicate claim $name" }
                if ($name.StartsWith('RustBinder.')) { $original += $name }
                elseif ($name.StartsWith('RustM2.')) { $m2++ }
                elseif ($name.StartsWith('RustM3.')) { $m3++ }
                else { throw "Unclassified claim $name" }
            }
        }
        if ($scopes.Count) { throw "Open scope in $module" }
    }
    $declared = @(Select-String -LiteralPath 'KatLangRust.lean' -Pattern '^#print axioms (\S+)$' |
        ForEach-Object { $_.Matches[0].Groups[1].Value })
    if ($original.Count -ne 34 -or (Compare-Object $original @($declared -cmatch '^RustBinder\.') -CaseSensitive)) {
        throw 'Missing or changed Milestone 1 theorem inventory'
    }
    $required = @(
        'RustM2.supply_binding', 'RustM2.invalid_layout', 'RustM2.coordinates', 'RustM2.Front.refused',
        'RustM2.source_observation', 'RustM2.integrated', 'RustM2.limit_outside', 'RustM2.malformed_source',
        'RustM2.Application.minimum', 'RustM2.Application.once', 'RustM2.Application.early_rejection',
        'RustM2.Application.successful', 'RustM2.Application.ordinary_rejection',
        'RustM2.Application.failed_spread', 'RustM2.Application.failed_demand',
        'RustM2.Locations.reported', 'RustM2.Encoding.worksheet', 'RustM2.Encoding.spelling_roundtrip',
        'RustM3.byte_map', 'RustM3.byte_boundary', 'RustM3.interior', 'RustM3.half_open', 'RustM3.adjacency',
        'RustM3.Lex.tokenize', 'RustM3.Lex.unique', 'RustM3.Decimal.conversion', 'RustM3.Decimal.equality',
        'RustM3.Layout.prepared', 'RustM3.Recovery.expect', 'RustM3.Recovery.finish',
        'RustM3.Host.reports', 'RustM3.Host.terminal',
        'RustM3.Origin.origins', 'RustM3.Origin.recovered',
        'RustM3.source_limit', 'RustM3.no_execution', 'RustM3.omitted', 'RustM3.Fragment.preservation',
        'RustM3.Fragment.retired_dichotomy', 'RustM3.Fragment.overSourceLimit',
        'RustM3.Projection.exact_view', 'RustM3.Projection.sound', 'RustM3.Projection.classification',
        'RustM3.accepts_iff', 'RustM3.rejection',
        'RustM3.source_parser', 'RustM3.source_complete', 'RustM3.source_acceptance',
        'RustM3.source_rejection', 'RustM3.source_refusal', 'RustM3.source_execution',
        'RustM3.Grammar.sameOut', 'RustM3.Clauses.authority', 'RustM3.Clauses.production',
        'RustM3.Clauses.fromSource', 'RustM3.Location.aligned', 'RustM3.Location.lexical',
        'RustM3.Location.source_positions', 'RustM3.Location.exact_location', 'RustM3.Location.at_eof',
        'RustM3.Location.partitioned', 'RustM3.Provenance.report_positions', 'RustM3.Depth.preflight',
        'RustM3.Driver.capturedCount', 'RustM3.Driver.metaThenDuplicate', 'RustM3.Witness.acceptedList',
        'RustM3.Witness.multipliedFirst', 'RustM3.Witness.closerAndRefusal', 'RustM3.Witness.starPair',
        'RustM3.Witness.carriagePair', 'RustM3.Witness.explicitZero', 'RustM3.Witness.oneEmptyPattern',
        'RustM3.Witness.emptyStringPattern', 'RustM3.Witness.commentedExecution',
        'RustM3.Witness.pendingExecution', 'RustM3.run_coverage', 'RustM3.Projection.project_total',
        'RustM3.Safety.paidRoot', 'RustM3.Safety.enterTotal', 'RustM3.Safety.executionTotal'
    )
    foreach ($name in $required) {
        if ($name -cnotin $declared) { throw "Missing #print axioms $name" }
    }

    # The source candidate at the start of M3 had 34 binder claims and
    # 390 fragment claims. Bind the transport map to those exact names.
    $map = @(Import-Csv -Delimiter "`t" -LiteralPath 'M2-claims.tsv')
    $names = [Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
    foreach ($entry in $claims) { [void]$names.Add($entry.Split(' ')[1]) }
    $previous = [string[]]@($map | ForEach-Object previous)
    [Array]::Sort($previous, [StringComparer]::Ordinal)
    $keys = [Text.Encoding]::UTF8.GetBytes(($previous -join "`n") + "`n")
    $hash = [Convert]::ToHexString([Security.Cryptography.SHA256]::HashData($keys))
    if ($map.Count -ne 424 -or $hash -cne '7E7F691519AF42DB38B7FF665D85752822C8AD639AFF3116735049993D3F0026') {
        throw 'Historical claim list changed'
    }
    foreach ($row in $map) {
        if ($row.status -cnotin 'replayed','integrated','replaced','transport','retired' -or
            [string]::IsNullOrWhiteSpace($row.basis)) { throw "Missing disposition for $($row.previous)" }
        foreach ($target in $row.current.Split(',')) {
            if (!$names.Contains($target)) { throw "Unknown replacement $target for $($row.previous)" }
        }
        if ($row.status -ceq 'replayed' -and $row.previous -cnotin $row.current.Split(',')) {
            throw "Replay without original theorem $($row.previous)"
        }
    }
    Write-Output 'Reconciled the 34 M1 and 390 M2 names against the proof inventory'

    # Discover every compiled model definition reached by the source
    # judgements. Generated data has width aliases and two UCD tables.
    # Projections and eliminators are compiler products, not separately
    # extracted definitions. A call to an extracted decision fails here.
    $generated = [Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
    $data = [Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
    foreach ($line in Get-Content -LiteralPath 'Generated/KatlangKernel.lean') {
        if ($line -cmatch '^(?:@\[[^]]+\] )?(?:def|abbrev|instance) ([^\s:(]+)') {
            $name = 'katlang_kernel.' + $Matches[1]
            if (!$generated.Add($name)) { throw "Repeated model definition $name" }
            if ($line -cmatch '^def [\w.]+ := Std\.Usize$' -or
                $name -cin 'katlang_kernel.unicode.data.LETTERS','katlang_kernel.unicode.data.DIGITS') {
                [void]$data.Add($name)
            }
        }
    }
    $uses = [Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
    foreach ($message in $Messages) {
        if ($message -cmatch 'Specification data dependency (.+)$') {
            $use = $Matches[1]
            if (!$uses.Add($use)) { throw "Repeated specification dependency $use" }
            if ($generated.Contains($use) -and !$data.Contains($use)) {
                throw "Source judgement uses an extracted decision $use"
            }
        }
    }
    if (!$uses.Count -or !($Messages -cmatch "Specification model definitions $($uses.Count)$") -or
        !$uses.Contains('katlang_kernel.unicode.data.LETTERS') -or
        !$uses.Contains('katlang_kernel.unicode.data.DIGITS') -or
        !$generated.Contains('katlang_kernel.parser.parse') -or
        !$generated.Contains('katlang_kernel.lexer.tokenize')) {
        throw 'Missing source independence audit'
    }
    Write-Output "Checked source judgements against $($generated.Count) model definitions"

    $expected = $claims.Count
    $printed = @()
    foreach ($message in $Messages) {
        if ($message -cmatch 'Claim ((?:Proofs|Relations)\.\S+ \S+ at \d+) axioms \[([^]]*)\]$') {
            if (!$claims.Remove($Matches[1])) { throw "Unexpected or duplicate theorem report $message" }
            $deps = $Matches[2]
        } elseif ($message -cmatch "'(Rust(?:Binder|M2|M3)\.\S+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)$") {
            $printed += $Matches[1]
            $deps = $Matches[2]
        } else {
            continue
        }
        foreach ($ax in ($deps -split ', *')) {
            if ($ax -and $ax -cnotin 'propext','Classical.choice','Quot.sound') {
                throw "Unreviewed axiom $ax in $message"
            }
        }
    }
    if ($claims.Count) { throw "Missing theorem reports for $($claims -join ', ')" }
    if (!$printed.Count -or (Compare-Object $declared $printed -CaseSensitive)) { throw 'Incorrect #print axioms inventory' }
    if (!($Messages -cmatch "Public claims $expected, declarations audited [1-9]\d*$")) { throw 'Missing declaration audit' }
    if (!($Messages -cmatch 'Definition bodies visited [1-9]\d*$')) { throw 'Missing definition audit' }
    if (!$m2 -or !$m3 -or !($Messages -cmatch 'Observation RustM3.Fragment.Preservation proved by RustM3.Fragment.preservation$')) {
        throw 'Missing execution fragment transport'
    }
    if (!($Messages -cmatch 'Historical proposition RustM2.ExactDomain refuted by RustM3.Fragment.retired_dichotomy$')) {
        throw 'Missing historical domain counterexample'
    }
    Write-Output "Checked $expected public claims (34 original, $m2 RustM2, $m3 RustM3) and $($printed.Count) explicit #print axioms reports"
}
