# The mutant catalog of scripts/run-lean-model-mutants.ps1 (docs/design/lean-model-mutation-campaign-2026-12.md,
# the fixture and the current measurements; lean-model-mutation-campaign-2026-11.md, the dated pilot report).
#
# Each mutant changes ONE decision of the Lean model. `Edits` are literal text substitutions on
# lean/KatLang.lean: every `Find` must occur EXACTLY ONCE in the current model (the runner reports any
# other count as a stale anchor and builds nothing for that mutant), and the substitution is applied
# to a COPY of the model in a scratch Lake workspace, never to the tracked file. Line endings are
# normalized to LF on both sides before matching.
#
#   Name             the id used on the command line and in every log name
#   Group            hunt-gaps      the three mutants no generated corpus killed during the 2026-11-20 hunt (F02-F04)
#                    extension      controls for the rules the hunt report named as the next targets
#                    hunt-controls  the seven other mutants of the hunt, which the corpora already killed then
#                    parent-lookup  the decisions of the structural parent declaration search (`parentProperty?`
#                                   and the lookup derived from it); select it with -Groups, it is in no default
#                    lexical-order  the order of the passes of the ownership-first lexical chain
#                                   (`lookupLexicalPropertyRaw`); opt-in like parent-lookup
#                    body-admission the order of the refusals of the one body admission
#                                   (`ActivatedBody.admissionError?`), the incoming check that the
#                                   public run makes before identification (`checkIncomingProgram`)
#                                   and the duplicate name rule of the public admission check
#                                   (`duplicateNameViolation?`); opt-in like parent-lookup
#                    "Opt-in" concerns the runner's default only. CI names every group: the Lean job of
#                    .github/workflows/validate.yml runs -CheckCatalog over all of them, and
#                    .github/workflows/lean-mutation-weekly.yml runs all of them weekly and offers each
#                    for dispatch. A new group is added to both, which ContinuousIntegrationPolicyTests
#                    checks.
#   Rule             the rule the model implements at the edited site
#   Change           what the mutant does instead
#   Note             what to know when reading its result (optional)
#   Expect           Killed | Survives: the verdict recorded when the entry was last measured; the runner
#                    fails when a run disagrees, so a lost guard and a closed gap are both noticed
#   RequiredKillers  case ids that must be among the failing guards of a Killed mutant; each must be the
#                    label of a corpus case, checked before the baseline in a working-tree run and by
#                    -CheckCatalog
#   Witnesses        cases in LeanMutationWitnesses that must fail even when every corpus passes
#   Gap              for a Survives entry: where the missing witness is tracked
#
# When the model changes at an edited site, re-derive the anchor from the new text and re-measure the
# entry; never loosen an anchor so that it matches more than one place. One match shows where the
# text is, not that a run reaches it: give an entry a witness that fails under it.
#
# Write a substitution in a form the modules a corpus imports still build against. The host-parent
# corpus imports `KatLangArityLaws.BreakpointReplay`, so `EvaluatorDialogue` and `EvaluatorCore` are
# rebuilt against every mutant, and their proof procedures follow the evaluator bodies: they have no
# case for `discard` or `mapM` over a recursive demand, for example. A mutant they reject leaves that
# corpus unmeasured (ImportsFailed in the run), which is not a kill.
@{
    Mutants = @(
        @{
            Name = 'select-demand-all-first'
            Group = 'hunt-gaps'
            Rule = 'Postfix selection demands and validates each selector left to right; an invalid position ends the selection before a later selector is demanded (call-by-need.md, selective reads; F02).'
            Change = '`selectMany`, the one selection loop of every reader, demands every selector before it validates any position.'
            Note = 'Re-anchored 2026-12-03 when the three selection loops became one (`selectMany`). The earlier anchor, the loop of `selectWith`, stopped being reached from the `.index` arm with issue #204 (`108268c7`), which selects through `selectPositionsWith` and `selectViewWith`; both are now `selectMany`. One match of the anchor does not show that the arm runs the loop: the five witnesses do, one whole program per receiver kind of the arm (a list of deferred positions, a pending `filter`, an argument view, a retained collector) and the stop at an invalid position.'
            Expect = 'Killed'
            RequiredKillers = @('hunt-selection-invalid-position-stops-before-later-selector')
            Witnesses = @('select_list_selectors_in_order', 'select_stops_before_later_selector', 'select_filter_selectors_in_order', 'select_view_selectors_in_order', 'select_collector_selectors_in_order')
            Edits = @(
                @{
                    Find = @'
  | selector :: rest => do
      let n <- selectorIndex (<- demand selector)
      let selected <- atIndex n
      let tail <- selectMany demand atIndex rest
      pure (selected :: tail)
'@
                    Replace = @'
  | selector :: rest => do
      let v <- demand selector
      let tail <- selectMany demand atIndex rest
      let selected <- atIndex (<- selectorIndex v)
      pure (selected :: tail)
'@
                }
            )
        }
        @{
            Name = 'map-right-to-left'
            Group = 'hunt-gaps'
            Rule = 'When a run returns a mapped list of known positions, whole-value materialization reads the positions left to right. Callbacks for positions first demanded by that read run in the same order (sequences-lists-and-calls.md, lazy collections and pipelines; F03).'
            Change = 'The whole-value read of a list reads its positions from the last to the first, so the callbacks of a mapped list run right to left.'
            Note = 'Re-derived 2026-12-03. Since issue #204 (`108268c7`) `map` builds a list of deferred positions and a position runs its callback when it is read, so the callbacks run in the order of the read: for a run result that is the materialized form (the `materializedBuiltin` step). The earlier anchor, the eager `mapLoop`, still matched once, but a source program reaches that loop with ONE item only (the step of one mapped position), where its order shows nothing: on 2026-12-03 that substitution survived all four corpora. The edit changes every list a run materializes, not only a mapped one; the required killer and the witness are the `map` programs.'
            Expect = 'Killed'
            RequiredKillers = @('hunt-builtin-map-callbacks-run-in-collection-order')
            Witnesses = @('map_callbacks_in_collection_order')
            Edits = @(
                @{
                    Find = @'
            | .listValue items => do
                pure (Result.listValue (<- items.mapM position), 1)
'@
                    Replace = @'
            | .listValue items => do
                pure (Result.listValue (<- items.reverse.mapM position).reverse, 1)
'@
                }
            )
        }
        @{
            Name = 'compare-preevaluate'
            Group = 'hunt-gaps'
            Rule = 'A comparison chain evaluates each operand exactly once, in written order (syntax.md, comparison chains; F04).'
            Change = 'Every link also evaluates all later operands before it compares, so later operands run more than once.'
            Note = 'Re-anchored 2026-12-03. Issue #204 (`108268c7`) put the whole-value read of an `==` / `!=` link between the operand and the comparison, so the two lines of the earlier anchor are no longer adjacent. The substitution is unchanged and still follows the link operand directly.'
            Expect = 'Killed'
            RequiredKillers = @('hunt-comparison-chain-operands-once')
            Witnesses = @('compare_chain_operands_once')
            Edits = @(
                @{
                    Find = @'
    | link :: rest => do
        let next <- rec.eval link.operand ctx env
'@
                    Replace = @'
    | link :: rest => do
        let next <- rec.eval link.operand ctx env
        let _ <- rest.mapM (fun l => rec.eval l.operand ctx env)
'@
                }
            )
        }
        @{
            Name = 'need04-reference-value-at-once'
            Group = 'extension'
            Rule = 'NEED-04, group-aware: a callable-bearing occurrence of a repeated name waits as a pending obligation while its group has no value anchor; its VALUE is not demanded (`Same(Bad, Bad)` is 0).'
            Change = 'A callable-bearing occurrence without an anchor demands its own VALUE at once (the former VALUE-first order).'
            Note = 'Demanding a cyclic reference never ends in the model: the two `reference-cycle-…` specification cases recurse until Lean aborts that module (about three minutes), so the specification corpus reports no guard for this mutant; the kill is the host-parent corpus''s. Rewritten 2026-12-03 to demand through `capabilities.whole`, the read repeated-name agreement makes since issue #204: the host-parent corpus imports `KatLangArityLaws.EvaluatorCore`, whose monotonicity proof of the binder has no case for a `capabilities.value` read there (`unsolved goals`), so the earlier substitution left that corpus unmeasured.'
            Expect = 'Killed'
            Witnesses = @('need04_reference_group_demands_no_value')
            Edits = @(
                @{
                    Find = @'
          let agreed <- match group.anchor with
            | some anchor => checkAnchor capabilities name anchor family [address]
            | none => pure true
'@
                    Replace = @'
          let agreed <- match group.anchor with
            | some anchor => checkAnchor capabilities name anchor family [address]
            | none => do
                let _ <- capabilities.whole address
                pure true
'@
                }
            )
        }
        @{
            Name = 'need04-pending-before-anchor'
            Group = 'extension'
            Rule = 'NEED-04, the mixed schedule: the first value-only occurrence of a repeated name demands its own VALUE before the earlier pending callable VALUEs, which follow in occurrence order.'
            Change = 'The first value-only occurrence demands the pending callable VALUEs first and its own VALUE after them.'
            Note = 'Re-anchored 2026-12-03. Since issue #204 (`108268c7`) repeated-name agreement compares WHOLE values: a value-only occurrence and `checkAnchor` read `capabilities.whole` (the VALUE demand, then the value materialized). The substitution demands the pending cells through the same read, so only the order changes.'
            Expect = 'Killed'
            RequiredKillers = @('hunt-need-repeated-name-value-contribution-anchors')
            Witnesses = @('need04_anchor_value_before_pending')
            Edits = @(
                @{
                    Find = @'
    | none => do
        let own <- capabilities.whole address
        match group.anchor with
'@
                    Replace = @'
    | none => do
        let _ <- (if group.anchor.isNone then group.pending else []).mapM capabilities.whole
        let own <- capabilities.whole address
        match group.anchor with
'@
                }
            )
        }
        @{
            Name = 'take-not-a-retained-reader'
            Group = 'extension'
            Rule = '`take` over a retained collector reads positions: its count is demanded and validated before any element, and only the kept prefix is demanded (NEED-07).'
            Change = '`take` is no selective reader of a retained collector: it takes the ordinary route, the whole collection VALUE first and the count after it.'
            Expect = 'Killed'
            Edits = @(
                @{
                    Find = @'
  | .countBuiltin | .firstBuiltin | .lastBuiltin | .takeBuiltin => true
  | _ => false

/-- The collection builtins an argument view supports
'@
                    Replace = @'
  | .countBuiltin | .firstBuiltin | .lastBuiltin => true
  | _ => false

/-- The collection builtins an argument view supports
'@
                }
            )
        }
        @{
            Name = 'take-first-element-before-count'
            Group = 'extension'
            Rule = '`take` over a retained collector demands and validates its count BEFORE any element (`xs.take(0)` over `F(1 / 0)` is `[]`).'
            Change = '`take` over a retained collector demands the collector''s first element before its count; the kept prefix is otherwise unchanged.'
            Note = 'Gap G1 until 2026-11-22: the two LanguageSpec cases below closed it. The control witnesses stay required. Rewritten 2026-12-03 as a `match` with a plain bind: the host-parent corpus imports `KatLangArityLaws.EvaluatorDialogue`, whose request-order proof has no case for `discard` or `mapM` over a recursive demand (`unsolved goals`), so the earlier substitution left that corpus unmeasured. The demand made is the same: the slice''s first cell, when there is one.'
            Expect = 'Killed'
            RequiredKillers = @('selective-collector-take-zero-demands-no-element', 'selective-collector-take-count-error-precedes-elements')
            Witnesses = @('take_zero_skips_failing_first', 'take_count_ticks_before_first_element', 'take_count_failure_outranks_first_element')
            Edits = @(
                @{
                    Find = @'
            if let some slice <- EvalBody.retainedSliceAt? rec address then
              let suffixArgs <- prepareControls metadata.suffixArgs controlItems
'@
                    Replace = @'
            if let some slice <- EvalBody.retainedSliceAt? rec address then
              if b == Builtin.takeBuiltin then
                match slice with
                | first :: _ => do
                    let _ <- rec.demandNeedRecursive first
                    pure ()
                | [] => pure ()
              let suffixArgs <- prepareControls metadata.suffixArgs controlItems
'@
                }
            )
        }
        @{
            Name = 'decon-target-call-reruns-source'
            Group = 'extension'
            Rule = 'Q-38: an explicit call `a()` of a deconstruction target freshly invokes its projection wrapper, which reads the separately cached shared right-hand side; it never requests a fresh evaluation of that right-hand side.'
            Change = 'Only when an unpacking projection is explicitly called, its one hoisted-source argument becomes a fresh zero-supply call. Other bindings and established entries retain ordinary cache semantics.'
            Note = 'Gap G2 until 2026-11-22: the LanguageSpec case below closed it. The control witnesses stay required.'
            Expect = 'Killed'
            RequiredKillers = @('decon-target-calls-reuse-the-shared-source')
            Witnesses = @('decon_target_call_twice', 'decon_target_call_after_read')
            Edits = @(
                @{
                    Find = @'
    | .invoke calleeName =>
        match resolvedAlgorithm with
        | .conditional _ _ _ _ =>
'@
                    Replace = @'
    | .invoke calleeName =>
        match resolvedAlgorithm with
        | .mk parent [] [] [] [.call (.algorithmExpr helper@(.mk _ [.unpacking _] _ _ _ _)) [.resolve source]] id =>
            let argument := if source.startsWith "$deconstruct$" then Expr.call (.resolve source) [] else .resolve source
            let wrapper := Algorithm.mk parent [] [] [] [.call (.algorithmExpr helper) [argument]] id
            EvalBody.evalNeedUserSupplyOutput rec wrapper [] ctx env
        | .conditional _ _ _ _ =>
'@
                }
            )
        }
        @{
            Name = 'cache-key-local-as-exported'
            Group = 'extension'
            Rule = 'The zero-argument cache key of a LOCAL-ONLY binding carries its declaring owner''s retained binding context; only an EXPORTED binding is keyed by the owning invocation alone (`zeroArgPropertyCacheKey`).'
            Change = 'Every binding is keyed as an exported one: a local-only binding loses its binding-context component and its value-environment fallback.'
            Expect = 'Killed'
            Edits = @(
                @{
                    Find = @'
  let bindingContextFree := binding.exposure.isExported
'@
                    Replace = @'
  let bindingContextFree := true
'@
                }
            )
        }
        @{
            Name = 'cache-key-exported-as-local'
            Group = 'extension'
            Rule = 'The zero-argument cache key of an EXPORTED binding carries the owning invocation of its declaring chain and no binding context of the access (`zeroArgPropertyCacheKey`).'
            Change = 'Every binding is keyed as a local-only one: an exported binding is keyed by the binding context (or the value environment) of the access.'
            Expect = 'Killed'
            Edits = @(
                @{
                    Find = @'
  let bindingContextFree := binding.exposure.isExported
'@
                    Replace = @'
  let bindingContextFree := false
'@
                }
            )
        }
        @{
            Name = 'while-left-to-right'
            Group = 'hunt-controls'
            Rule = 'A `while` round discovers its flag row first and forms the earlier rows only when the flag holds (LOOP-CF1, condition-first rounds).'
            Change = 'A round forms every row from left to right and reads the flag last.'
            Expect = 'Killed'
            Edits = @(
                @{
                    Find = @'
  match ← discover form rows.reverse with
  | none => noFlag
  | some (earlier, flagItems) =>
    match flagItems.getLast? with
    | none => noFlag
    | some f =>
      if ← flag f then
        let formed ← OutputRows.formLeftToRight form earlier
        pure (some (nextSlots (formed ++ flagItems)))
      else pure none
'@
                    Replace = @'
  let all ← OutputRows.formLeftToRight form rows
  match all.getLast? with
  | none => noFlag
  | some f =>
      if ← flag f then pure (some (nextSlots all)) else pure none
'@
                }
            )
        }
        @{
            Name = 'compare-short-circuit'
            Group = 'hunt-controls'
            Rule = 'A comparison chain evaluates every operand, also after a link is false (no short circuit).'
            Change = 'The chain stops at the first false link without evaluating the later operands.'
            Note = 'Re-anchored 2026-12-03 for the same reason as `compare-preevaluate` (issue #204 separated the two lines after the link head). The substitution is unchanged: the test of `holds` is the first thing a link does.'
            Expect = 'Killed'
            Witnesses = @('compare_chain_evaluates_past_false_link')
            Edits = @(
                @{
                    Find = @'
    | link :: rest => do
        let next <- rec.eval link.operand ctx env
'@
                    Replace = @'
    | link :: rest => if !holds then pure (Result.bool false, 1) else do
        let next <- rec.eval link.operand ctx env
'@
                }
            )
        }
        @{
            Name = 'repeat-count-first'
            Group = 'hunt-controls'
            Rule = '`repeat` prepares its supply before it demands its count.'
            Change = '`repeat` demands its count before it prepares the supply.'
            Expect = 'Killed'
            Edits = @(
                @{
                    Find = @'
  let captured ← setup
  let n ← count
  pure (captured, n)
'@
                    Replace = @'
  let n ← count
  let captured ← setup
  pure (captured, n)
'@
                }
            )
        }
        @{
            Name = 'cache-pub-1-off'
            Group = 'hunt-controls'
            Rule = 'CACHE-PUB-1: a qualifying explicit zero-supply invocation that finds its key empty and inactive owns the entry and publishes its result.'
            Change = 'An explicit invocation never establishes an entry.'
            Expect = 'Killed'
            Edits = @(
                @{
                    Find = @'
          else
            let active := state.activeZeroArgProperties
            set { state with activeZeroArgProperties := key :: active }
'@
                    Replace = @'
          else if (match request with | .invoke _ => true | _ => false) then
            EvalBody.zeroArgPropertyCalculation rec request resolvedAlgorithm ctx env
          else
            let active := state.activeZeroArgProperties
            set { state with activeZeroArgProperties := key :: active }
'@
                }
            )
        }
        @{
            Name = 'view-count-demands'
            Group = 'hunt-controls'
            Rule = '`count` over an argument view or a retained collector is the number of cells and demands none of them.'
            Change = '`count` demands every cell before it answers.'
            Expect = 'Killed'
            Edits = @(
                @{
                    Find = @'
  | .countBuiltin => pure (Result.atom (Int.ofNat cells.length), 1)
  | .firstBuiltin =>
      match cells.head? with
'@
                    Replace = @'
  | .countBuiltin => do
      let _ ← cells.mapM (fun (cell, _) => demandCell cell)
      pure (Result.atom (Int.ofNat cells.length), 1)
  | .firstBuiltin =>
      match cells.head? with
'@
                }
            )
        }
        @{
            Name = 'binary-right-first'
            Group = 'hunt-controls'
            Rule = 'A binary operator evaluates its left operand before its right operand.'
            Change = 'An operator that needs both operands (arithmetic, `xor`) evaluates the right one first.'
            Note = 'Re-anchored when `and`/`or` became short-circuit (issue #202): the model evaluates the left operand once, before it matches on the operator, so the three edits move that evaluation into the two arms and put it after the right operand in the arm that needs both. `and`/`or` keep their order: their right operand is evaluated only after the left one failed to decide.'
            Expect = 'Killed'
            Edits = @(
                @{
                    Find = @'
    let lr <- rec.eval a ctx env
    match op with
    -- SHORT CIRCUIT: `and` / `or` check the left operand for a Boolean and
'@
                    Replace = @'
    match op with
    -- SHORT CIRCUIT: `and` / `or` check the left operand for a Boolean and
'@
                }
                @{
                    Find = @'
    | .and | .or => do
        let binaryContext := s!"while evaluating `{binaryExprDiagnosticName op a b}`"
'@
                    Replace = @'
    | .and | .or => do
        let lr <- rec.eval a ctx env
        let binaryContext := s!"while evaluating `{binaryExprDiagnosticName op a b}`"
'@
                }
                @{
                    Find = @'
    | _ => do
      let rr <- rec.eval b ctx env
      match op with
'@
                    Replace = @'
    | _ => do
      let rr <- rec.eval b ctx env
      let lr <- rec.eval a ctx env
      match op with
'@
                }
            )
        }
        @{
            Name = 'cache-owner-d1-off'
            Group = 'hunt-controls'
            Rule = 'CACHE-OWNER-D1: an explicit call of a parameterless owner binds a fresh context; only a property-style read inherits the owner''s activation.'
            Change = 'An explicit owner call reuses the read activation.'
            Expect = 'Killed'
            Edits = @(
                @{
                    Find = @'
        | _ => EvalBody.evalNeedUserSupplyOutput rec resolvedAlgorithm [] ctx env
'@
                    Replace = @'
        | _ => EvalBody.evalPropertyDemandCounted rec resolvedAlgorithm ctx env
'@
                }
            )
        }
        @{
            Name = 'parent-lookup-outermost-level'
            Group = 'parent-lookup'
            Rule = 'The structural parent declaration search selects the NEAREST level of the chain that declares the name: a nearer declaration shadows every outer one (`parentProperty?`; ownership-and-lookup.md, ownership-first lookup).'
            Change = 'The walk prefers the OUTERMOST declaring level: a level''s own declaration is used only when no level above it declares the name.'
            Note = 'Thin margin, measured 2026-12-03: one SemanticExplorer guard (a user `if` shadowing the prelude''s) and three host-parent cases; no LanguageSpec guard failed then. Since 2026-12-04 the LanguageSpec case `ownership-nearest-property-declaration-wins` (`P = 1` / `Mid = { P = 2 / Leaf = P / Leaf }` / `Mid` is 2) states the rule in the specification and is a required killer: 1 / 1 / 0 / 6.'
            Expect = 'Killed'
            RequiredKillers = @('special__huntA12Shadow1Sh06UserIfInLoop', 'HP-02b', 'ownership-nearest-property-declaration-wins')
            Witnesses = @('parent_lookup_nearest_level', 'parent_program_nearest_declaration')
            Edits = @(
                @{
                    Find = @'
  match lookupPropDefAny? (ScopeCtx.props sc) name with
  | some prop => some (sc, prop)
  | none =>
      match sc with
      | .mk (some sc') _ _ _ _ _ _ _ => parentProperty? sc' name
      | .mk none _ _ _ _ _ _ _       => none
'@
                    Replace = @'
  let own := (lookupPropDefAny? (ScopeCtx.props sc) name).map fun prop => (sc, prop)
  match sc with
  | .mk (some sc') _ _ _ _ _ _ _ => (parentProperty? sc' name) <|> own
  | .mk none _ _ _ _ _ _ _       => own
'@
                }
            )
        }
        @{
            Name = 'parent-lookup-duplicate-selects-first'
            Group = 'parent-lookup'
            Rule = 'When the nearest declaring level declares the requested name more than once, every consumer of the structural parent search refuses the lookup with `duplicateProperty` for that name instead of selecting either declaration: the value read (`lookupLexicalPropertyRaw`), an `open` target''s head (`openTargetHeadDuplicate?` in `resolveOpen`) and a static reference''s head in an open target''s structure (`openStructure`), through `parentPropertyDuplicate?` (owner decision 2026-12-05, option 2 of gap G3). Since the duplicate name rule (owner decision 2026-12-10, option A-1) the public admission check refuses every tree that holds such a level first, and the lookup keeps this verdict as an arm no admitted program is expected to reach.'
            Change = 'The refusal is dropped: the declaring level''s FIRST declaration is selected silently, the behaviour before the decision of 2026-12-05.'
            Note = 'Replaces `parent-lookup-last-duplicate` (Survives, gap G3), retired 2026-12-05: under the refusal a level that declares the name twice selects nothing, so which declaration the walk would pick is observable only by the direct guard `parent_lookup_first_duplicate` and the theorems of `ParentPropertyLookup.lean` (lean-model-mutation-campaign-2026-12.md, section 13). Only a level whose body is never entered holds such a duplicate: the parser rejects the source (`DuplicateProperty`) and the body admission refuses an entered body (`ActivatedBody.check`). The host-parent cases HP-33a, b and c killed this mutant until 2026-12-10. Since the duplicate name rule they are refused at admission under the mutant too (gap G6, section 23), and the witnesses reach the verdict directly and through a run without the admission (`unadmitted` in the witness module).'
            Expect = 'Survives'
            Gap = 'G6 (lean-model-mutation-campaign-2026-12.md, section 23): the duplicate name rule refuses at admission every tree in which a level declares a name twice, so no corpus program reaches a lookup''s duplicate verdict'
            Witnesses = @('parent_lookup_duplicate_refused', 'parent_program_duplicate_refused', 'parent_program_open_head_duplicate_refused', 'parent_program_reference_head_duplicate_refused')
            Edits = @(
                @{
                    Find = @'
      if declaresMoreThanOnce (ScopeCtx.props level) name then some (Error.duplicateProperty name)
      else none
'@
                    Replace = @'
      if declaresMoreThanOnce (ScopeCtx.props level) name && false then some (Error.duplicateProperty name)
      else none
'@
                }
            )
        }
        @{
            Name = 'parent-lookup-duplicate-selects-last'
            Group = 'parent-lookup'
            Rule = 'When the nearest declaring level declares the requested name more than once, every consumer of the structural parent search refuses the lookup with `duplicateProperty` for that name instead of selecting either declaration: the value read (`lookupLexicalPropertyRaw`), an `open` target''s head (`openTargetHeadDuplicate?` in `resolveOpen`) and a static reference''s head in an open target''s structure (`openStructure`), through `parentPropertyDuplicate?` (owner decision 2026-12-05, option 2 of gap G3). Since the duplicate name rule (owner decision 2026-12-10, option A-1) the public admission check refuses every tree that holds such a level first, and the lookup keeps this verdict as an arm no admitted program is expected to reach.'
            Change = 'The refusal is dropped and the walk selects the declaring level''s LAST declaration of the name: the retired `parent-lookup-last-duplicate` without the refusal that now hides its choice.'
            Note = 'With the refusal in place, reversing the level''s declarations alone changes no program''s outcome (section 13), so this entry drops the refusal too; the direct guard `parent_lookup_first_duplicate` is its one witness that `parent-lookup-duplicate-selects-first` does not share. Killed by HP-33a, b and c until 2026-12-10; a survivor since the duplicate name rule, like that entry (gap G6, section 23).'
            Expect = 'Survives'
            Gap = 'G6 (lean-model-mutation-campaign-2026-12.md, section 23): the duplicate name rule refuses at admission every tree in which a level declares a name twice, so no corpus program reaches a lookup''s duplicate verdict'
            Witnesses = @('parent_lookup_first_duplicate', 'parent_lookup_duplicate_refused', 'parent_program_duplicate_refused', 'parent_program_open_head_duplicate_refused', 'parent_program_reference_head_duplicate_refused')
            Edits = @(
                @{
                    Find = @'
  match lookupPropDefAny? (ScopeCtx.props sc) name with
  | some prop => some (sc, prop)
'@
                    Replace = @'
  match lookupPropDefAny? (ScopeCtx.props sc).reverse name with
  | some prop => some (sc, prop)
'@
                }
                @{
                    Find = @'
      if declaresMoreThanOnce (ScopeCtx.props level) name then some (Error.duplicateProperty name)
      else none
'@
                    Replace = @'
      if declaresMoreThanOnce (ScopeCtx.props level) name && false then some (Error.duplicateProperty name)
      else none
'@
                }
            )
        }
        @{
            Name = 'parent-lookup-start-level'
            Group = 'parent-lookup'
            Rule = 'The search returns the declaring level AS FOUND: the member is wired under the level that declares it and the owner is rebuilt from that level (`parentProperty?`, consumed by `lookupInParentsDirect` and `lookupInParentsStructuralProperty`).'
            Change = 'A declaration found in an outer level is returned with the level the search STARTED at.'
            Note = 'The broad control of the group: every read of an ancestor''s declaration from a nested level goes through it (387 failing guards on 2026-12-03).'
            Expect = 'Killed'
            RequiredKillers = @('reference-head-resolves-in-its-own-scope', 'sem2b/v2/sys/tick/owners/chain')
            Witnesses = @('parent_lookup_declaring_level', 'parent_lookup_member_under_declaring_level', 'parent_lookup_owner_is_declaring_level', 'parent_program_member_in_declaring_level')
            Edits = @(
                @{
                    Find = @'
      | .mk (some sc') _ _ _ _ _ _ _ => parentProperty? sc' name
      | .mk none _ _ _ _ _ _ _       => none

/-- The nearest level of the chain `sc` whose properties declare `name`, wired under that level:
'@
                    Replace = @'
      | .mk (some sc') _ _ _ _ _ _ _ => (parentProperty? sc' name).map fun (_, prop) => (sc, prop)
      | .mk none _ _ _ _ _ _ _       => none

/-- The nearest level of the chain `sc` whose properties declare `name`, wired under that level:
'@
                }
            )
        }
        @{
            Name = 'parent-lookup-member-under-start'
            Group = 'parent-lookup'
            Rule = 'The ownership-first chain wires the selected member under the level that DECLARES it, so the member''s body resolves names in its own declaring scope (`lookupInParentsStructuralProperty`).'
            Change = 'The member is wired under the level the search started at; the binding and the rebuilt owner stay the declaring level''s.'
            Note = 'No LanguageSpec guard fails (2026-12-03): the kills are two SemanticExplorer pairs, the three variants of one SEM-2C case and ten host-parent cases.'
            Expect = 'Killed'
            RequiredKillers = @('sem2b/v2/sys/tick/owners/chain', 'HP-06c')
            Witnesses = @('parent_lookup_member_under_declaring_level', 'parent_program_member_in_declaring_level')
            Edits = @(
                @{
                    Find = @'
      binding := prop,
      alg := Algorithm.withParent (some level) prop.alg
    }
'@
                    Replace = @'
      binding := prop,
      alg := Algorithm.withParent (some sc) prop.alg
    }
'@
                }
            )
        }
        @{
            Name = 'parent-lookup-owner-wrapper'
            Group = 'parent-lookup'
            Rule = 'The owner of a parent-chain selection is rebuilt from the declaring level itself (`lookupInParentsStructuralProperty`). Its parent chain, opens, properties and identity slot give the same owner key fields as a direct read of that declaration. The rebuilt record also carries the level''s parameters, which the key never reads. The full key agrees when the other key inputs agree, including the binding context for a local-only property or the owning invocation for an exported one (`ParentPropertyOwnerAccess.lean`).'
            Change = 'The owner is the lookup wrapper `Algorithm.forOpens level`, whose PARENT is the declaring level and which has no properties or identity slot of its own: one scope level too many in the owner fields the key reads.'
            Expect = 'Killed'
            RequiredKillers = @('hunt-cache-explicit-call-establishes-inner-reads-cached', 'HP-25a')
            Witnesses = @('parent_lookup_owner_is_declaring_level')
            Edits = @(
                @{
                    Find = @'
    let owner := match level with
      | .mk parent params opens props output _ _ id =>
          Algorithm.mk parent (Algorithm.normalParameters params) opens props output id
'@
                    Replace = @'
    let owner := Algorithm.forOpens level
'@
                }
            )
        }
        @{
            Name = 'lexical-opens-before-parents'
            Group = 'lexical-order'
            Rule = 'Ownership-first lookup consults the opens only after the whole owner walk: a name the parent chain declares, the prelude''s included, is selected there, and the opens of the consulted levels are never resolved for it (`lookupLexicalPropertyRaw`; ownership-and-lookup.md, ownership-first lookup).'
            Change = 'The opens pass (`lookupOpenPropertiesInChain`) runs before the parent chain; a level''s own properties still come first.'
            Note = 'Measured 2026-12-04 (lean-model-mutation-campaign-2026-12.md, section 12): 2 / 2 / 0 / 110 failing guards in 43 cases, a 585 s step (its host-parent corpus 400 s, against 108 s in the baseline) where the other entries take about 235 s; under it every name the parent chain declares first resolves the opens of the consulted levels. The precedence-only form (an open that provides the name wins, any open failure falls back to the parent''s declaration) was measured too and is not catalogued: its seven killing cases are among these 43, and the fallback it needs is no rule of the language. The second witness tells the two apart.'
            Expect = 'Killed'
            RequiredKillers = @('hunt-open-owner-walk-before-opens', 'hunt-open-prelude-before-opens')
            Witnesses = @('lexical_program_parent_before_open', 'lexical_program_parent_before_ambiguous_opens')
            Edits = @(
                @{
                    Find = @'
      match Algorithm.parent a with
      | some sc =>
          match lookupInParentsStructuralProperty sc name with
          | some r =>
              match parentPropertyDuplicate? sc name with
              | some refusal => .error refusal
              | none => pure r
          | none =>
              match (<- lookupOpenPropertiesInChain a name ctx) with
              | some r => pure r
              | none   => .error (Error.unknownName name)
'@
                    Replace = @'
      match Algorithm.parent a with
      | some sc =>
          match (<- lookupOpenPropertiesInChain a name ctx) with
          | some r => pure r
          | none =>
              match lookupInParentsStructuralProperty sc name with
              | some r =>
                  match parentPropertyDuplicate? sc name with
                  | some refusal => .error refusal
                  | none => pure r
              | none   => .error (Error.unknownName name)
'@
                }
            )
        }
        @{
            Name = 'admission-missing-output-first'
            Group = 'body-admission'
            Rule = 'The body admission refuses a duplicate property BEFORE a missing output: a body that declares a name twice and has no written output is refused with `duplicateProperty` (`ActivatedBody.admissionError?`, ledger E-27). Since the duplicate name rule (owner decision 2026-12-10, option A-1) the public admission check refuses every tree that holds such a body first, and the body admission keeps this order as an arm no admitted program is expected to reach; C# holds no duplicate arm there.'
            Change = 'A user body without written output is refused with `missingOutput` first; the duplicate and clause-family refusals follow for every other body.'
            Note = 'Only a host-built body can hold both: the parser rejects a second declaration of a name in one scope (`DuplicateProperty`). An explicit call `Mid()` checks its own written output before the admission (`EvalBody.evalNeedUserSupplyOutput`), so only a read through the admission shows the order. Gap G4 was closed from 2026-12-08 (lean-model-mutation-campaign-2026-12.md, section 19) to 2026-12-10: the host-parent cases HP-41a (the property read `Mid`) and HP-41b (the program''s anonymous row) put the witnesses'' body `{ D = 1 / D = 2 }` with no output through both engines and failed under this mutant. Since the duplicate name rule all three HP-41 cases are refused at admission under the mutant too (gap G6, section 23); the witnesses reach the order by the body admission''s own decision and through a run without the admission (`unadmitted` in the witness module). Moving the clause-family refusal first or last is not catalogued: `conditionalFirst_eq` and `conditionalLast_eq` (`KatLangArityLaws/BodyAdmissionDecision.lean`) prove both decide every body as the model does, and both survived all four corpora on 2026-12-04.'
            Expect = 'Survives'
            Gap = 'G6 (lean-model-mutation-campaign-2026-12.md, section 23): the duplicate name rule refuses at admission every tree in which a level declares a name twice, so no corpus program reaches a lookup''s duplicate verdict'
            Witnesses = @('admission_decision_duplicate_before_missing_output', 'admission_read_duplicate_before_missing_output', 'admission_block_row_duplicate_before_missing_output')
            Edits = @(
                @{
                    Find = @'
def admissionError? (a : Algorithm) : Option Error :=
  match a.findDuplicatePropName with
  | some n => some (Error.duplicateProperty n)
  | none =>
    match conditionalValueAccessError? "conditional" a with
    | some err => some err
    | none =>
      match a with
      | .mk _ _ _ _ [] _ => some (Error.missingOutput .own)
      | _ => none
'@
                    Replace = @'
def admissionError? (a : Algorithm) : Option Error :=
  match a with
  | .mk _ _ _ _ [] _ => some (Error.missingOutput .own)
  | _ =>
    match a.findDuplicatePropName with
    | some n => some (Error.duplicateProperty n)
    | none => conditionalValueAccessError? "conditional" a
'@
                }
            )
        }
        @{
            Name = 'admission-duplicate-name-rule-omitted'
            Group = 'body-admission'
            Rule = 'The public admission check refuses a program in which any declaration level declares a name more than once, read or not, with `duplicateProperty` for the first repeated name of the first such level, before any row runs (`duplicateNameViolation?` in `checkProgramAdmission`; owner decision of 2026-12-10, option A-1; ledger E-6; C#: `DuplicatePropertyNames`).'
            Change = '`checkProgramAdmission` omits the duplicate name rule, so a duplicate is refused only where a lookup or a body admission of the evaluator meets it, as before the decision.'
            Note = 'Added 2026-12-10 (lean-model-mutation-campaign-2026-12.md, section 23). Only a host-built tree holds such a level: the parser rejects a second declaration of a name in one scope (`DuplicateProperty`). Under the mutant the host-parent controls that the decision turned into refusals give their former outcomes again: the unread level beside a nearer declaration (HP-33g), the unique member beside a duplicate of another name (HP-40n), the `open` target no lookup consults (HP-43y) and the explicit call of a body with a duplicate and no output, which reports the missing output (HP-41c). `checkAlgorithmAdmission` keeps the rule under this mutant.'
            Expect = 'Killed'
            RequiredKillers = @('HP-33g', 'HP-40n', 'HP-41c', 'HP-43y')
            Witnesses = @('admission_unread_duplicate_refused', 'admission_duplicate_before_earlier_row_error', 'parent_program_unique_nearer_shadows_duplicate', 'parent_program_unrelated_duplicate_selects')
            Edits = @(
                @{
                    Find = @'
  if let some violation := duplicateNameViolation? e then
    .error violation
  validateExprTree e [] e.aliasCount
'@
                    Replace = @'
  if let some violation := (duplicateNameViolation? e).filter (fun _ => false) then
    .error violation
  validateExprTree e [] e.aliasCount
'@
                }
            )
        }
        @{
            Name = 'admission-incoming-check-omitted'
            Group = 'body-admission'
            Rule = 'The public run checks a program AS RECEIVED, before identification gives every scope level no activation: a host level that carries a runtime activation is refused with `hostMisplaced` before the public admission check of the identified tree (`withAdmittedProgram`, `checkIncomingProgram`; owner decision of 2026-12-07, option 2; ledger E-6).'
            Change = '`withAdmittedProgram` omits the incoming check, so the public admission check of the identified program alone admits or refuses the program.'
            Note = 'Added 2026-12-09 (lean-model-mutation-campaign-2026-12.md, section 22). Only a host-built tree holds an activated host level. Public C# hosts cannot set an activation and `LeanAstEncoder` rejects a scope that carries one, so no corpus case can hold the witnesses'' programs and the gap is permanent. Under the mutant the first witness is admitted and returns `1`; the second also holds an incoherent host token and is refused for it, the first violation of its identified tree. `KatLangArityLaws/HostActivationRawCheck.lean` proves that the raw check refuses every tree that holds an activated host level with `hostMisplaced`.'
            Expect = 'Survives'
            Gap = 'G5 (lean-model-mutation-campaign-2026-12.md, section 22): no corpus program can hold a host level that carries an activation'
            Witnesses = @('incoming_activated_host_level_refused', 'incoming_check_before_identified_tree')
            Edits = @(
                @{
                    Find = @'
def withAdmittedProgram {α : Type} (e : Expr) (run : Expr → EvalM α) : EvalM α := do
  validateIncomingProgram e
  let e := (identifyPropertyExpr e).run' 0
'@
                    Replace = @'
def withAdmittedProgram {α : Type} (e : Expr) (run : Expr → EvalM α) : EvalM α := do
  let e := (identifyPropertyExpr e).run' 0
'@
                }
            )
        }
    )
}
