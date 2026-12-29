#requires -Version 7.4
# Source discovery is independent of the compiled declaration inventory.
# Match on module, fully qualified name and source line. A new or unimported
# theorem cannot be silently omitted from the checks at the Lake root.
function Assert-SpecificationDependencies {
    param([Parameter(Mandatory)][AllowEmptyString()][string[]]$Messages)
    # Discover every compiled model definition reached by the source
    # judgements. Generated data has width aliases, two UCD tables and
    # the fixed notice capacity supplied to the measured parser calls.
    # Projections and eliminators are compiler products, not separately
    # extracted definitions. A call to an extracted decision fails here.
    $generated = [Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
    $data = [Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
    foreach ($line in Get-Content -LiteralPath 'Generated/KatlangKernel.lean') {
        if ($line -cmatch '^(?:@\[[^]]+\] )?(?:def|abbrev|instance) ([^\s:(]+)') {
            $name = 'katlang_kernel.' + $Matches[1]
            if (!$generated.Add($name)) { throw "Repeated model definition $name" }
            if ($line -cmatch '^def [\w.]+ := Std\.Usize$' -or
                $line -ceq 'def graph.Number := Std.U128' -or
                $line -ceq '@[global_simps, irreducible] def lexer.MAX_NOTICES : Std.Usize := 1000#usize' -or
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
    $executed = @($Messages -cmatch 'Measured dependency RustM3\.Projection\.Case\.execution katlang_kernel\.evaluation\.execute$')
    if ($executed.Count -ne 1) { throw 'Missing or repeated M3 execution observation' }
    if (!$uses.Count -or !($Messages -cmatch "Specification model definitions $($uses.Count)$") -or
        !$uses.Contains('katlang_kernel.unicode.data.LETTERS') -or
        !$uses.Contains('katlang_kernel.unicode.data.DIGITS') -or
        !$uses.Contains('katlang_kernel.lexer.MAX_NOTICES') -or
        !$generated.Contains('katlang_kernel.parser.parse') -or
        !$generated.Contains('katlang_kernel.lexer.tokenize')) {
        throw 'Missing source independence audit'
    }
    Write-Output "Checked source judgements against $($generated.Count) model definitions"
}

# Mask comments before matching declaration lines. Lean block comments nest,
# even in docstrings. Outside a block, a delimiter in a string, a quoted name
# or a line comment cannot open a block. Keep line numbers for the independent
# comparison with Lean's declaration ranges.
function Get-LeanProofSource {
    param([Parameter(Mandatory)][AllowEmptyString()][string]$Source)
    $tokens = [regex]'--[^\n]*|/-|''"''|"(?:[^"\\]|\\[\s\S])*"|«[^»]*»'
    $delimiters = [regex]'/-|-/'
    $result = [Text.StringBuilder]::new()
    $offset = 0
    while (($token = $tokens.Match($Source, $offset)).Success) {
        [void]$result.Append($Source, $offset, $token.Index - $offset)
        $offset = $token.Index + $token.Length
        if ($token.Value -ceq '/-') {
            $depth = 1
            while ($depth) {
                $marker = $delimiters.Match($Source, $offset)
                if (!$marker.Success) { throw 'Unterminated Lean block comment' }
                if ($marker.Value -ceq '/-') { $depth++ } else { $depth-- }
                $offset = $marker.Index + $marker.Length
            }
        } elseif (!$token.Value.StartsWith('--')) {
            [void]$result.Append($token.Value)
            continue
        }
        $comment = $Source.Substring($token.Index, $offset - $token.Index)
        [void]$result.Append(($comment -creplace '[^\r\n]+', ' '))
    }
    $result.Append($Source, $offset, $Source.Length - $offset).ToString()
}

function Assert-ProofInventory {
    param([Parameter(Mandatory)][AllowEmptyString()][string[]]$Messages)

    $claims = [Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
    $original = @()
    $m2 = 0
    $m3 = 0
    $m4 = 0
    foreach ($file in Get-ChildItem 'Proofs','Relations' -File -Recurse -Filter '*.lean') {
        $module = [IO.Path]::GetRelativePath($PWD.Path, $file.FullName) -creplace '\.lean$', ''
        $module = $module.Replace('\', '.').Replace('/', '.')
        $scopes = [Collections.Generic.List[string]]::new()
        $line = 0
        $source = Get-LeanProofSource -Source ([IO.File]::ReadAllText($file.FullName))
        foreach ($text in $source -split '\r?\n') {
            $line++
            if ($module.StartsWith('Relations.') -and $text -cmatch '^\s*(?:public\s+)?import\s+Proofs\.') {
                throw "A relation must be independent of its proofs ($module line $line)"
            }
            if ($text -cmatch '^\s*namespace (\S+)\s*$') {
                $scopes.Add($Matches[1])
            } elseif ($text -cmatch '^\s*end (\S+)\s*$') {
                if (!$scopes.Count -or $scopes[-1] -cne $Matches[1]) { throw "Unmatched scope in $module" }
                $scopes.RemoveAt($scopes.Count - 1)
            } elseif ($text -cmatch '^[ \t]*(?:@\[[^]]+\] )*(?:theorem|lemma) ([^\s:]+)') {
                $name = ($scopes -join '.') + '.' + $Matches[1]
                if (!$claims.Add("$module $name at $line")) { throw "Duplicate claim $name" }
                if ($name.StartsWith('RustBinder.')) { $original += $name }
                elseif ($name.StartsWith('RustM2.')) { $m2++ }
                elseif ($name.StartsWith('RustM3.')) { $m3++ }
                elseif ($name.StartsWith('RustM4.')) { $m4++ }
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
        'RustM3.Safety.paidRoot', 'RustM3.Safety.enterTotal', 'RustM3.Safety.executionTotal',
        'RustM4.stored_representations',
        'RustM4.Written.public_blocks',
        'RustM4.Written.fromStored',
        'RustM4.Written.agrees',
        'RustM4.Duplicate.within',
        'RustM4.Host.before_identification',
        'RustM4.Structural.loop',
        'RustM4.Structural.literal',
        'RustM4.Structural.limit',
        'RustM4.Structural.height',
        'RustM4.Structural.reused',
        'RustM4.Structural.discovered',
        'RustM4.selection_rule',
        'RustM4.lifting_plans',
        'RustM4.Lifting.selected_plans',
        'RustM4.Lifting.refused',
        'RustM4.Lifting.trace',
        'RustM4.Lifting.plan',
        'RustM4.Votes.record',
        'RustM4.Votes.solved',
        'RustM4.Votes.cutoff',
        'RustM4.Resources.move',
        'RustM4.Applied.join',
        'RustM4.Applied.all',
        'RustM4.Applied.input_clean',
        'RustM4.Equations.formed',
        'RustM4.Equations.emit',
        'RustM4.Equations.collect',
        'RustM4.Equations.references',
        'RustM4.Support.one',
        'RustM4.Support.initial',
        'RustM4.Support.reduced',
        'RustM4.Support.split_at',
        'RustM4.Support.prune',
        'RustM4.Support.frontier',
        'RustM4.Rounds.batch',
        'RustM4.Rounds.stopped',
        'RustM4.Rounds.install',
        'RustM4.Rounds.snapshot',
        'RustM4.Rounds.gate_test',
        'RustM4.Rounds.settle',
        'RustM4.Rounds.Law.linked',
        'RustM4.Rounds.Law.reference',
        'RustM4.Rounds.progress',
        'RustM4.Rounds.termination',
        'RustM4.Rounds.Law.simultaneous',
        'RustM4.Rounds.Law.terminates',
        'RustM4.Rounds.Law.cause',
        'RustM4.Transport.publish',
        'RustM4.Transport.carries',
        'RustM4.Transport.transports',
        'RustM4.Spread.call',
        'RustM4.Spread.spread',
        'RustM4.Spread.occurrence',
        'RustM4.Spread.insert',
        'RustM4.Forwarding.generated',
        'RustM4.Forwarding.emit',
        'RustM4.Lifting.selected_use',
        'RustM4.Applied.performed_use',
        'RustM4.Forwarding.register',
        'RustM4.Forwarding.installed_source',
        'RustM4.Access.depth',
        'RustM4.Access.accepts',
        'RustM4.Access.from_graph',
        'RustM4.Access.solve',
        'RustM4.Access.dispatch',
        'RustM4.Access.include_one',
        'RustM4.Access.Frontier.fixed',
        'RustM4.Access.sort',
        'RustM4.Access.before',
        'RustM4.Access.merge',
        'RustM4.Access.solve_members',
        'RustM4.Access.classified',
        'RustM4.Access.root_inputs',
        'RustM4.Access.needed',
        'RustM4.Access.mapped',
        'RustM4.Access.refusal',
        'RustM4.Access.Mapped.checked',
        'RustM4.Access.Judgment.derive',
        'RustM4.Access.Judgment.both',
        'RustM4.Access.Judgment.Witness.attained',
        'RustM4.exposure_rounds',
        'RustM4.physical_owners',
        'RustM4.Access.Judgment.Witness.served',
        'RustM4.Access.Judgment.Witness.unserved',
        'RustM4.access_reports',
        'RustM4.Access.visible',
        'RustM4.Access.derived',
        'RustM4.Access.disclosed',
        'RustM4.Access.ordered_notices',
        'RustM4.Access.checked_notices',
        'RustM4.Access.flag_loop',
        'RustM4.Access.requirements',
        'RustM4.exposure_setup',
        'RustM4.Access.Unused.initialize',
        'RustM4.Access.originate',
        'RustM4.Access.parameter',
        'RustM4.Access.captured',
        'RustM4.Access.parameter_path',
        'RustM4.Access.Collecting.initial',
        'RustM4.Access.allocate_key',
        'RustM4.outer_lookup',
        'RustM4.row_ownership',
        'RustM4.Ownership.start',
        'RustM4.Ownership.register',
        'RustM4.Ownership.register_signature',
        'RustM4.Ownership.property_list',
        'RustM4.Ownership.unique_names',
        'RustM4.Ownership.no_input',
        'RustM4.eager_lookup',
        'RustM4.Ownership.queue_branches',
        'RustM4.Ownership.queue_children',
        'RustM4.Ownership.child_order',
        'RustM4.Ownership.child_step',
        'RustM4.Ownership.visit',
        'RustM4.Ownership.revisited',
        'RustM4.Ownership.enroll_level',
        'RustM4.Ownership.one_event',
        'RustM4.Ownership.consumes',
        'RustM4.Ownership.traverse',
        'RustM4.Ownership.construct_scopes',
        'RustM4.Ownership.construct_before_inspection',
        'RustM4.Ownership.Deferred.reserve',
        'RustM4.Ownership.Deferred.module_bit',
        'RustM4.Ownership.inspection_keeps_sites',
        'RustM4.Ownership.returned_origins',
        'RustM4.Ownership.empty_origins',
        'RustM4.Ownership.eager_lookup',
        'RustM4.Ownership.Leaf.bounded',
        'RustM4.Ownership.Sample.constructed',
        'RustM4.Ownership.update',
        'RustM4.Ownership.completed',
        'RustM4.Ownership.ready_heads',
        'RustM4.Lookup.fromScopes',
        'RustM4.Lookup.search',
        'RustM4.Lookup.dot',
        'RustM4.Lookup.opened',
        'RustM4.Lookup.gain',
        'RustM4.Lookup.resolve',
        'RustM4.Lookup.full_lookup',
        'RustM4.provider_order',
        'RustM4.Lookup.unwind',
        'RustM4.Lookup.head_step',
        'RustM4.Lookup.member_step',
        'RustM4.Lookup.navigate',
        'RustM4.Lookup.target',
        'RustM4.Lookup.add_key',
        'RustM4.Lookup.gather',
        'RustM4.Lookup.frozen',
        'RustM4.Lookup.providers',
        'RustM4.signature_reads',
        'RustM4.Roles.row_role',
        'RustM4.Roles.decide_guard',
        'RustM4.Roles.missing',
        'RustM4.Roles.mark',
        'RustM4.Roles.visit',
        'RustM4.Roles.walk',
        'RustM4.Roles.fill',
        'RustM4.Roles.closed_reader',
        'RustM4.Roles.close_run',
        'RustM4.Roles.answers',
        'RustM4.Support.scan',
        'RustM4.Support.assign',
        'RustM4.Support.certified',
        'RustM4.Support.grounded_reference',
        'RustM4.Support.enumerate_loop',
        'RustM4.Support.solve',
        'RustM4.grounded_selection',
        'RustM4.Support.domain_of',
        'RustM4.Support.key_order',
        'RustM4.Support.wait_for_guards',
        'RustM4.Support.has_internal',
        'RustM4.Support.informed',
        'RustM4.Support.classify_loop',
        'RustM4.Support.select_domain',
        'RustM4.link_domain',
        'RustM4.complete_guards',
        'RustM4.Structural.child',
        'RustM4.Structural.member_edges',
        'RustM4.Structural.clause_edges',
        'RustM4.structural_children',
        'RustM4.structural_budget',
        'RustM4.Structural.check_iff',
        'RustM4.Structural.source',
        'RustM4.Structural.host_refusal',
        'RustM4.Structural.FirstRefusal.unique',
        'RustM4.registered_levels',
        'RustM4.parent_order',
        'RustM4.ParentGraph.incoming_prefix',
        'RustM4.ParentGraph.public_prefix',
        'RustM4.ParentGraph.Tour.exact',
        'RustM4.ParentGraph.Tour.unique',
        'RustM4.Host.Registration.access',
        'RustM4.host_bounds',
        'RustM4.Host.packed_submission',
        'RustM4.host_preflight',
        'RustM4.host_verdict',
        'RustM4.submission_verdict', 'RustM4.host_literal',
        'RustM4.Host.Input.Record.key_space', 'RustM4.Host.BooleanPair.refused',
        'RustM4.Host.BooleanPair.unused_conflict',
        'RustM4.Roles.Example.across_operations', 'RustM4.CoreView.view_one',
        'RustM4.CoreView.Wrapper.detached',
        'RustM4.CoreView.Wrapper.parenthesized', 'RustM4.CoreView.Wrapper.reused',
        'RustM4.Access.Judgment.Witness.sibling_positions',
        'RustM4.Access.Judgment.Witness.branch_positions',
        'RustM4.HostRules.ContextPair.contexts', 'RustM4.HostRules.ContextPair.accepts',
        'RustM4.HostRules.ContextPair.refuses',
        'RustM4.Host.AliasPair.constructed', 'RustM4.Host.AliasPair.contexts',
        'RustM4.Host.AliasPair.submitted_verdict',
        'RustM4.Host.Input.boolean_input',
        'RustM4.Host.checked_levels',
        'RustM4.Host.Example.shared',
        'RustM4.HostRules.stage',
        'RustM4.HostRules.validated_same',
        'RustM4.HostRules.plain_space',
        'RustM4.HostRules.Counted.exists_size',
        'RustM4.HostRules.Counted.travel',
        'RustM4.Admit.Walk.survey',
        'RustM4.HostRules.first',
        'RustM4.HostRules.Regions.external_heads',
        'RustM4.HostRules.Regions.screen_flags',
        'RustM4.HostRules.Regions.Cut.only',
        'RustM4.HostRules.first_from_graph',
        'RustM4.HostRules.Lookup.hit_iff',
        'RustM4.HostRules.Lookup.diamond',
        'RustM4.HostRules.Calm.diamond',
        'RustM4.HostRules.Lookup.separate',
        'RustM4.HostRules.ContextPair.separate_owners',
        'RustM4.HostRules.AfterStructure.source',
        'RustM4.HostRules.AfterStructure.admitted',
        'RustM4.HostRules.Exhausted.limits',
        'RustM4.HostRules.Judges.no_limit',
        'RustM4.HostRules.Plain.initial',
        'RustM4.HostRules.plain_charges',
        'RustM4.HostRules.plain_iff',
        'RustM4.Host.Example.shared_bill',
        'RustM4.Host.Example.payment_order',
        'RustM4.Access.layout_created',
        'RustM4.Access.Forest.ranked',
        'RustM4.Lowering.PreludeSlots.addresses',
        'RustM4.Patterns.Column.fits',
        'RustM4.Rows.fits',
        'RustM4.Access.Root.row_positions', 'RustM4.Rows.minimum_row',
        'RustM4.Access.network_rows', 'RustM4.Access.reached_rows',
        'RustM4.Patterns.read_next', 'RustM4.Rows.signature_read',
        'RustM4.Rows.saved_head',
        'RustM4.Access.source_entry',
        'RustM4.Access.source_gate',
        'RustM4.Rows.saved_gate',
        'RustM4.Access.source_before',
        'RustM4.Access.run_before',
        'RustM4.Access.source_ready',
        'RustM4.Access.capture_index',
        'RustM4.Access.run_large',
        'RustM4.Sheet.Word.equal',
        'RustM4.Sheet.published',
        'RustM4.Sheet.binding',
        'RustM4.Sheet.run_fragment',
        'RustM4.Sheet.run_diagnosed',
        'RustM4.Access.run_required',
        'RustM4.Access.native_head',
        'RustM4.Access.run_cutoff',
        'RustM4.Sheet.Frame.present',
        'RustM4.Sheet.source_worksheet',
        'RustM4.Access.beyond',
        'RustM4.Access.source_rows',
        'RustM4.Access.published_rows',
        'RustM4.Access.admission_gate',
        'RustM4.Lowering.SlotCount.appended',
        'RustM4.HostRules.paid_iff',
        'RustM4.HostRules.covered',
        'RustM4.Host.Input.data_submission',
        'RustM4.Rows.supply',
        'RustM4.Rows.Decodes.demand',
        'RustM4.Access.GateReport.observation',
        'RustM4.HostRules.DataRoot.distinct',
        'RustM4.HostAnswer.data',
        'RustM4.Host.Input.reachable_submission',
        'RustM4.HostTree.image_grows',
        'RustM4.HostTree.program_one',
        'RustM4.HostTree.submitted_tokens',
        'RustM4.HostTree.structural_agreement',
        'RustM4.HostTree.declared_follows',
        'RustM4.HostTree.repeats_follow',
        'RustM4.HostTree.validated_follows',
        'RustM4.Host.Storage.stored',
        'RustM4.Host.Storage.from_builder',
        'RustM4.intrinsic_miss',
        'RustM4.Lookup.canonical_miss',
        'RustM4.Lookup.failed_path',
        'RustM4.Lookup.permitted',
        'RustM4.Lookup.use_name',
        'RustM4.Roles.callback',
        'RustM4.Host.public_provenance', 'RustM4.Host.submit_iff', 'RustM4.Admit.together',
        'RustM4.Host.verify_consistent', 'RustM4.admission_errors', 'RustM4.sourced',
        'RustM4.unique_clause_view',
        'RustM4.source_guards', 'RustM4.incoming_tokens', 'RustM4.zero_supply',
        'RustM4.literal_records', 'RustM4.admitted_execution', 'RustM4.Host.public_mapping',
        'RustM4.Ownership.resolved', 'RustM4.Rows.computed', 'RustM4.Rows.saved', 'RustM4.Rows.gate',
        'RustM4.Rows.Decodes.changed', 'RustM4.Rows.RowTable.distinct',
        'RustM4.Ownership.root_enlisted', 'RustM4.Access.Root.traverse',
        'RustM4.Rows.Example.original', 'RustM4.Rows.Example.wrong_rows',
        'RustM4.Rows.Example.moved_gate', 'RustM4.Access.Root.tour',
        'RustM4.Access.Root.collected', 'RustM4.Access.published_gate',
        'RustM4.Ownership.root_build', 'RustM4.Access.root_entry',
        'RustM4.Access.gate_from_passes',
        'RustM4.Rows.previous', 'RustM4.Loading.unselected',
        'RustM4.Route.refused_root', 'RustM4.SourceAdmission.check_root',
        'RustM4.SourceAdmission.published',
        'RustM4.Loading.enabled_queue',
        'RustM4.Loading.acquired_queue',
        'RustM4.Loading.deferred_sites',
        'RustM4.Loading.Families.only',
        'RustM4.Loading.eager_output',
        'RustM4.FixedMiss.question',
        'RustM4.FixedMiss.own_input',
        'RustM4.FixedMiss.own_calculation',
        'RustM4.FixedMiss.calculation_receiver',
        'RustM4.FixedMiss.other_head',
        'RustM4.FixedMiss.Opens.run',
        'RustM4.FixedMiss.lookup',
        'RustM4.FixedMiss.Receiver.miss',
        'RustM4.FixedMiss.Receiver.retains',
        'RustM4.FixedMiss.can_promote',
        'RustM4.FixedMiss.Candidates.raw',
        'RustM4.FixedMiss.Asked.raw',
        'RustM4.FixedMiss.keeps_member',
        'RustM4.FixedMiss.Candidates.run',
        'RustM4.FixedMiss.immediate',
        'RustM4.FixedMiss.residual',
        'RustM4.FixedMiss.all_roots',
        'RustM4.FixedMiss.ambiguity',
        'RustM4.Propagation.closure',
        'RustM4.Propagation.settle',
        'RustM4.Propagation.ambiguity',
        'RustM4.Propagation.Example.both',
        'RustM4.GraceReason.opened',
        'RustM4.GraceReason.enclosing',
        'RustM4.GraceReason.fixed',
        'RustM4.GraceReason.supply',
        'RustM4.GraceReason.decision',
        'RustM4.SourceImage.splice',
        'RustM4.Lowering.target',
        'RustM4.Lowering.assignment',
        'RustM4.Support.choose_position',
        'RustM4.Loading.pending_offer',
        'RustM4.Loading.request',
        'RustM4.Reporting.record', 'RustM4.Reporting.display', 'RustM3.integrated_observation'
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

    # Pin every pre-M4 public name independently of the M4 disposition table.
    $m3Map = @(Import-Csv -Delimiter "`t" -LiteralPath 'M3-claims.tsv')
    $priorNames = [string[]]@($m3Map | ForEach-Object previous)
    [Array]::Sort($priorNames, [StringComparer]::Ordinal)
    $keys = [Text.Encoding]::UTF8.GetBytes(($priorNames -join "`n") + "`n")
    $hash = [Convert]::ToHexString([Security.Cryptography.SHA256]::HashData($keys))
    if ($m3Map.Count -ne 2731 -or $hash -cne '6497554983994DA90A4D76A69736E73B3AAF7AEF80CE1D157348ED5C112CE026') {
        throw 'Historical M3 claim list changed'
    }
    foreach ($row in $m3Map) {
        if ($row.status -cnotin 'replayed','integrated','replaced','transport','retired' -or
            [string]::IsNullOrWhiteSpace($row.basis)) { throw "Missing M4 disposition for $($row.previous)" }
        foreach ($target in $row.current.Split(',')) {
            if (!$names.Contains($target)) { throw "Unknown M4 replacement $target for $($row.previous)" }
        }
        if ($row.status -ceq 'replayed' -and $row.previous -cnotin $row.current.Split(',')) {
            throw "Replay without original theorem $($row.previous)"
        }
    }
    if (!$m4 -or !($Messages -cmatch 'M4 independent roots [1-9]\d*, generated roots [1-9]\d*$')) {
        throw 'Missing M4 proof or dependency audit'
    }
    foreach ($claim in 'AdmissionErrors','SourcedGroups','UniqueClauseView','StoredRepresentations','SelectionRule','LiftingPlans','PhysicalOwners','ExposureRounds','AccessReports','ExposureSetup','OuterLookup','RowOwnership','EagerLookup','ProviderOrder','SignatureReads','GroundedSelection','LinkDomain','CompleteGuards','StructuralChildren','StructuralBudget','RegisteredLevels','ParentOrder','HostBounds','HostPreflight','HostVerdict','SubmissionVerdict','HostLiteral','IntrinsicMiss','SourceGuards','IncomingTokens','ZeroSupply','LiteralRecords','AdmittedExecution') {
        if (!($Messages -cmatch "Observation RustM4\.$claim proved by RustM4\.\S+$")) {
            throw "Missing compiled witness for $claim"
        }
    }
    Write-Output 'Reconciled the 2731 M3 public names against the proof inventory'

    Assert-SpecificationDependencies -Messages $Messages

    $expected = $claims.Count
    $printed = @()
    foreach ($message in $Messages) {
        if ($message -cmatch 'Claim ((?:Proofs|Relations)\.\S+ \S+ at \d+) axioms \[([^]]*)\]$') {
            if (!$claims.Remove($Matches[1])) { throw "Unexpected or duplicate theorem report $message" }
            $deps = $Matches[2]
        } elseif ($message -cmatch "'(Rust(?:Binder|M2|M3|M4)\.\S+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)$") {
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
    Write-Output "Checked $expected public claims (34 original, $m2 RustM2, $m3 RustM3, $m4 RustM4) and $($printed.Count) explicit #print axioms reports"
}

function Assert-M4Completion {
    param([Parameter(Mandatory)][AllowEmptyString()][string[]]$Messages, [switch]$ReplayOnly)

    # This list is independent of the declaration collector. An absent goal,
    # an unbound witness or two conflicting status records is an audit error.
    $required = @(
        'RustM4.Completion.ProductionCoverage',
        'RustM4.Completion.FragmentAgreement',
        'RustM4.Completion.SourceProgress',
        'RustM4.Completion.ParserStorage',
        'RustM4.Completion.SourceLookup',
        'RustM4.Completion.SignatureConstruction',
        'RustM4.Completion.AccessConstruction',
        'RustM4.Completion.ReportHistory',
        'RustM4.Completion.SourceVerdict',
        'RustM4.Completion.HostDecisionBound',
        'RustM4.HostTree.StructuralAgreement'
    )
    $open = [Collections.Generic.List[string]]::new()
    foreach ($goal in $required) {
        $key = [regex]::Escape($goal)
        $missing = @($Messages -cmatch "Open M4 obligation $key$")
        $proved = @($Messages -cmatch "Observation $key proved by (RustM4\.\S+)$")
        if (($missing.Count + $proved.Count) -ne 1) { throw "Missing or ambiguous status for $goal" }
        if ($missing.Count) {
            $open.Add($goal)
        } else {
            if ($proved[0] -cnotmatch "Observation $key proved by (RustM4\.\S+)$") { throw "No witness for $goal" }
            $witness = [regex]::Escape($Matches[1])
            if (@($Messages -cmatch "Claim Proofs\.\S+ $witness at [0-9]+ axioms ").Count -ne 1) {
                throw "No audited theorem for $goal"
            }
        }
    }
    if (@($Messages -cmatch 'Open M4 obligation ').Count -ne $open.Count) { throw 'Unknown open M4 obligation' }
    if ($ReplayOnly) {
        Write-Output "Development replay only, $($open.Count) open M4 obligations. Completion was not checked."
        return
    }
    if ($open.Count) {
        Write-Output "M4 completion refused for $($open.Count) open obligations"
        throw "M4 incomplete. Unproved obligations include $($open -join ', ')"
    }
    Write-Output "Verified $($required.Count) required M4 proofs"
    Write-Output 'These proofs alone cannot certify M4. Check the coverage of resource charges, joined and selected bodies, all remaining obligations and independent review.'
}
