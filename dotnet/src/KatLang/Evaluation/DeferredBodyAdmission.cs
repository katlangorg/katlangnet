using System.Runtime.ExceptionServices;

namespace KatLang.Evaluation;

/// <summary>
/// [HOST] B2c — the evaluator's ADMISSION of materialized deferred module bodies, owned
/// by one run (<see cref="EvaluationBudget.AdmitDeferredBody"/>): the structural admission, THE ONE DECLARATION
/// RULE for the body that joins the program, then THE DUPLICATE NAME RULE.
///
/// <para><b>Why.</b> A run admits its program with the evaluator-weighted preflight
/// (<see cref="AstConsumerProfile.EvaluatorIterativeSpreadChains"/> at the run's effective
/// <see cref="EvaluationLimits.MaxAstDepth"/>) before evaluating anything, but a deferred region's
/// modules are unknown then: the walk sees only the placeholder. Materialization gates the loaded
/// body with the FRONT END's ceilings (<see cref="AstConsumerProfile.FullyRecursive"/>, judged
/// against the loader's unweighted traversal depth) — protection for elaboration, not for the
/// evaluator, which charges dot-call links and spread re-entries more and may run under a lower
/// configured limit. So every materialized body is admitted here, by the run that consumes it,
/// before the evaluator descends into it.</para>
///
/// <para><b>What is judged.</b> The tree ordinary admission would have judged had the body been
/// present: the body at the position of its placeholder. The run's admitted root yields the
/// weighted prefix of every reachable placeholder (deepest occurrence;
/// <see cref="AstStructuralPreflight.AccumulateDeferredRegionPrefixes"/>), and the body passes the
/// one structural preflight at the limit minus that prefix — the same weights, sharing and cycle
/// rules and rejection positions. The materialized root's old Parent is excluded: both consumers
/// replace it before use, and the placeholder's attached parent was already judged at this position.
/// An admitted body contributes the prefixes of its own nested regions (its prefix plus their
/// depth within it), retaining deepest node arrivals across bodies. A region whose recorded prefix
/// grows after its body was admitted (a nested region reached through a second, deeper materialized body) is judged again
/// at the deeper prefix on its next consumption; no path can consume a region before every body
/// enclosing that path has been admitted, because the evaluator descends into a body only through
/// this gate.</para>
///
/// <para><b>The one declaration rule.</b> A run's admission compares every occurrence of a declaration identity in its
/// program with the identity's first (<see cref="WrittenDeclarations"/>; owner decisions of 2026-12-09, option 1, and
/// 2026-12-10, option B-2), but a deferred body does not exist then, and its placeholder is no occurrence. So a
/// materialized body joins the run's program here, after its structural check and before the duplicate name rule
/// (admission's order), and is compared, by the same comparison continued (<see cref="WrittenDeclarations.JoiningBodies"/>),
/// with the admitted program's occurrences of each identity it holds and with every body the run admitted before. Its
/// first conflict is refused with admission's message and rank order (<see cref="Evaluator.DeclarationConflictError"/>),
/// an algorithm's difference at the region's import site, before the evaluator enters the body; a refused body joins
/// nothing, and neither does a body the duplicate name rule then refuses. A body judged again at a deeper prefix has
/// joined already. The comparison is built when the first body needs it and walks the program once and each body's own
/// nodes once. EVERY RUN COMPARES, the run of a parsed program included: the comparison reads the program this run
/// admitted, so a tree a host edited in place after parsing it is judged like a copy of that tree, and no fact of the
/// program's elaboration stands in for the walk. A program's provisional views and its materializations are identified
/// as admission identifies its elaborations (<see cref="MaterializedElaborations"/>), so a body that differs only
/// because its binding region, or the module it loaded, elaborated it differently holds an identity of its own and is no
/// conflict with another elaboration, a host's copy of the view's block included, and so does a block of the view that
/// loading changes (one that writes a <c>load</c> directive of its own). A copy a host changed is compared
/// with the block its own identity names, the view's or the raw body's. For a program that repeats a declaration the
/// branch's raw body is compared with the host's other written forms of the declarations it holds
/// (<see cref="WrittenDeclarations.WrittenForms"/>), which is where a host's change of a declaration that a deferred
/// branch holds is refused.</para>
///
/// <para><b>What a refusal leaves.</b> The region's materialization is the region's own (one per region, shared by
/// every run that selects it, <see cref="DeferredModuleRegion"/>), and it does not depend on any run's program: it is
/// produced and cached before this admission judges it, exactly as for a structural or a duplicate-name refusal. A
/// refusal here ends this run before it evaluates a row of the body, so nothing the body computes is published by the
/// run; the cached body stays for a later run, whose own admission judges it against that run's program.</para>
///
/// <para><b>The duplicate name rule.</b> A run refuses, at admission, a program in which any level declares a name
/// twice (<see cref="DuplicatePropertyNames"/>), but a deferred body does not exist then: the placeholder contributes
/// only its parent scope. So a materialized body is held to the rule here, by the run that consumes it, before the
/// evaluator enters it: the structural check asks every level it visits for a repeated name through the run's
/// per-list verdict table (<see cref="PropertyBindings"/>), and a body admitted structurally while some visited level
/// holds one is traversed in input order for the verdict — <see cref="EvalError.DuplicateProperty"/> for the first
/// repeated name, at its second declaration, otherwise at the region's import site. That traversal reads the
/// verdicts the checks stored and decides no list again. The refusal is terminal like
/// the structural one, and it is the boundary at which the body's other diagnostics are reported. A level in a
/// subtree an earlier check completed was asked by that check, so a body that holds the rule costs no walk of its
/// own. The names the checks read count towards the next reading of the run's token
/// (<see cref="DuplicateScanWork"/>).</para>
///
/// <para><b>Ownership and caching.</b> Everything here belongs to ONE run: the materialization cache on
/// the region stays the shared, run-independent fact it was, and an admission (or a rejection) never
/// touches it — a restrictive run's refusal cannot poison a later permissive run, and a body admitted by
/// one run is judged afresh by the next under its own limit. Completed subtree heights and deferred
/// reach are memoized across bodies, so shared module payloads are not scanned for each materialization.
/// A rejection replays the ordinary check once to preserve its exact crossing/cycle span, independently
/// of earlier memo hits. Within a run a body is judged once per prefix, so repeated selection costs
/// one dictionary lookup. Nothing is computed for a program without deferred regions, and the
/// prefix walk over the root runs at most once, on the first
/// deferred consumption.</para>
///
/// <para><b>Cancellation.</b> Every walk of an admission — the prefix walk over the root, the body's
/// check and the replay that positions its rejection, and the prefix walk over an admitted body —
/// observes the run's <paramref name="cancellationToken"/> before its first edge and after every
/// <see cref="AstStructuralPreflight.CancellationCheckpointEdges"/> edges
/// (<see cref="FrontEndCancellationCheckpoint.EvaluatorDeferredAdmission"/>, recorded in
/// <paramref name="observations"/>), so a body consumed by a cancelled run costs at most one block
/// of edges more. A cancelled admission publishes nothing reusable: the root's prefixes are published
/// only once their walk completes, a body is recorded as admitted only after its check and its own
/// prefix walk complete, and an admission whose walk was cancelled is ABANDONED — every later call
/// rethrows the run's cancellation without touching the partial prefixes, arrivals or admitted set
/// (an arrival recorded before its children were propagated would otherwise hide them from every
/// later walk). The subtree memo keeps only completed subtrees' facts, as under a rejection. A
/// repeated selection of an admitted body observes nothing (the same one lookup), and an admission
/// that is not cancelled decides exactly what it decided without a token. The one declaration rule's comparison
/// observes the token like admission's scan, once per block of comparison work, recorded as no evaluator
/// checkpoint; a cancelled comparison abandons the admission like any other walk. A later run builds its own
/// admission, so a cancelled run leaves nothing behind for it.</para>
/// </summary>
internal sealed class DeferredBodyAdmission(
    object root,
    int maxAstDepth,
    FrontEndTraversalObservations? observations = null,
    CancellationToken cancellationToken = default)
{
    private const AstConsumerProfile Profile = AstConsumerProfile.EvaluatorIterativeSpreadChains;

    private readonly Lock _gate = new();
    private Dictionary<DeferredModuleRegion, int>? _prefixes;
    private Dictionary<DeferredModuleRegion, (Algorithm Body, int Prefix)>? _admitted;
    private AstStructuralPreflight.DeferredAdmissionMemo? _memo;
    private Dictionary<object, int>? _arrivals;
    // THE ONE DECLARATION RULE's comparison of the bodies that join this run (built when the first one needs it).
    private WrittenDeclarations.JoiningBodies? _joiningBodies;
    // Set when a walk of this admission was cancelled: its prefix state may be partial, so it is never read again.
    private ExceptionDispatchInfo? _cancellation;

    /// <summary>
    /// The per-list duplicate verdict table the admission asks (<see cref="PropertyBindingIndexCache.FirstDuplicate(IReadOnlyList{Property}, ref DuplicateScanWork)"/>):
    /// the run's, so a list the run's admission or an earlier body already decided is not decided again.
    /// </summary>
    internal PropertyBindingIndexCache PropertyBindings { get; init; } = new();

    /// <summary>
    /// Null when <paramref name="body"/> — the materialization of <paramref name="region"/> — is
    /// structurally safe at every position the run can consume it from and declares each name once per level;
    /// otherwise the structured rejection: <see cref="EvalError.AstDepthLimitExceeded"/> citing the run's effective
    /// limit, or <see cref="EvalError.AstCycleDetected"/>, positioned like ordinary admission (the crossing
    /// node's span or its nearest positioned ancestor within the body, otherwise the region's
    /// import site in the current document), or <see cref="EvalError.DuplicateProperty"/> for the first repeated
    /// name, at its second declaration, otherwise at the region's import site, or <see cref="EvalError.IllegalInEval"/>
    /// when it holds a declaration identity in another written declaration than the run's program or a body the run
    /// admitted before (the one declaration rule).
    /// </summary>
    /// <exception cref="OperationCanceledException">
    /// The run's token was cancelled while this call walked, or an earlier call of this admission was cancelled; the
    /// exception carries the run's token.
    /// </exception>
    internal EvalError? Admit(DeferredModuleRegion region, Algorithm body)
    {
        lock (_gate)
        {
            _cancellation?.Throw();

            try
            {
                return AdmitCore(region, body);
            }
            catch (OperationCanceledException cancelled)
            {
                _cancellation = ExceptionDispatchInfo.Capture(cancelled);
                throw;
            }
        }
    }

    private EvalError? AdmitCore(DeferredModuleRegion region, Algorithm body)
    {
        var memo = _memo ??= new() { PropertyBindings = PropertyBindings };
        if (_prefixes is null)
        {
            // Published only once the walk completes: a cancelled walk leaves no prefix table behind.
            var rootPrefixes = new Dictionary<DeferredModuleRegion, int>(ReferenceEqualityComparer.Instance);
            var rootArrivals = new Dictionary<object, int>(ReferenceEqualityComparer.Instance);
            AstStructuralPreflight.AccumulateDeferredRegionPrefixes(root, 0, Profile, rootPrefixes, rootArrivals,
                memo: null, observations, cancellationToken);
            _arrivals = rootArrivals;
            _prefixes = rootPrefixes;
        }

        var arrivals = _arrivals!;
        if (!_prefixes.TryGetValue(region, out var prefix))
        {
            throw new InvalidOperationException(
                "Internal error: the evaluator consumed a deferred module region that is not reachable from the " +
                "run's admitted program or from any body the run admitted, so its structural position is unknown.");
        }

        _admitted ??= new(ReferenceEqualityComparer.Instance);
        if (_admitted.TryGetValue(region, out var admitted) && ReferenceEquals(admitted.Body, body) && admitted.Prefix >= prefix)
            return null;
        // A body admitted at a shallower prefix is judged again for its structure only: it already joined the program.
        var joined = ReferenceEquals(admitted.Body, body);

        // Both consumers overwrite the materialization's root Parent: branch selection
        // wires it under the family, and output preparation takes the placeholder view's
        // parent. The placeholder's attached parent was already judged at this prefix by
        // root/body admission. A stale parent retained by RawBody is never consumed here.
        // Demand-time branch detection clears the root's parameter patterns; an output
        // view's replacement patterns were already judged on the placeholder (or, for
        // the flat-binder equivalent, as its strictly deeper family head).
        var structuralBody = body.Parent is null ? body : body switch
        {
            Algorithm.User user => user with { Parent = null },
            Algorithm.Conditional family => family with { Parent = null },
            Algorithm.Alias alias => alias with { Parent = null },
            Algorithm.Builtin => body,
        };
        if (AstStructuralPreflight.CheckDeferredBody(structuralBody, maxAstDepth - prefix, memo, out var hasDeferredRegions,
                observations, cancellationToken) is { } rejection)
        {
            return AstStructuralPreflight.ToEvalError(
                rejection.Span is null ? rejection with { Span = region.ImportSite } : rejection,
                maxAstDepth);
        }

        // THE ONE DECLARATION RULE, in admission's order (after the structure, before the duplicate name rule): the body
        // joins the program the run admitted and the bodies it admitted before, and is compared with them as admission
        // compares a program's occurrences (WrittenDeclarations.JoiningBodies). Every run compares, from the program it
        // admitted as it is now: a parsed tree a host edited in place is judged like a copy of it. The branch's raw body is
        // compared with the program's written forms, when it keeps them, and otherwise with the program's copies of the
        // body's blocks that the materialization changed.
        var joinedNow = false;
        if (!joined)
        {
            _joiningBodies ??= WrittenDeclarations.JoiningBodies.Of(root, WrittenDeclarations.CancellableWork(cancellationToken),
                observations);
            if (_joiningBodies.Join(structuralBody, region.RawBody, region.Loader.ModuleUnits.WrittenForms) is { } conflict)
                return Evaluator.DeclarationConflictError(conflict, region.ImportSite);
            joinedNow = true;
        }

        // THE DUPLICATE NAME RULE: the structural check asked every level it visited. Only when one of them (in this
        // body, or in a subtree an earlier check completed) declares a name twice is the body traversed, in input
        // order, for the verdict: every level it can reach was asked by a check of this memo or by the run's
        // admission, so the traversal reads the stored verdicts.
        if (memo.MayHoldDuplicate
            && DuplicatePropertyNames.FindFirst(structuralBody, WrittenDeclarations.CancellableWork(cancellationToken),
                bindings: PropertyBindings, levelsDecided: true) is { } duplicate)
        {
            // The refused body never joins the program: the comparison holds nothing of it.
            if (joinedNow)
                _joiningBodies!.TakeBackLastJoin();
            return new EvalError.DuplicateProperty(duplicate.Name) { Span = duplicate.Span ?? region.ImportSite };
        }

        // In place: a cancellation here leaves partial prefixes and arrivals, which Admit abandons.
        if (hasDeferredRegions)
        {
            AstStructuralPreflight.AccumulateDeferredRegionPrefixes(structuralBody, prefix, Profile, _prefixes, arrivals, memo,
                observations, cancellationToken);
        }

        _admitted[region] = (body, prefix);
        return null;
    }
}
