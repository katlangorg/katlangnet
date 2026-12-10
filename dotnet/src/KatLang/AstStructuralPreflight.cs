namespace KatLang;

/// <summary>The structural violation a preflight check found.</summary>
internal enum AstStructuralViolation
{
    /// <summary>A parent-to-descendant path exceeds the profile's weighted structural-depth limit.</summary>
    DepthExceeded,

    /// <summary>The node graph reaches itself again — it is not a tree or DAG.</summary>
    CycleDetected,
}

/// <summary>
/// One structural rejection: what was violated and a best-effort source span of the
/// node where the violation became observable. Allocated only on rejection.
/// </summary>
internal sealed record AstStructuralRejection(AstStructuralViolation Kind, SourceSpan? Span);

/// <summary>
/// How the consumers behind a preflight gate traverse sequence-join spines, which
/// decides whether those spines contribute structural depth.
/// </summary>
internal enum AstConsumerProfile
{
    /// <summary>
    /// The evaluator entry points. Every consumer on this path walks chains of the
    /// INTERNAL sequence-join nodes — <see cref="Expr.SequenceConstruct"/> and
    /// <see cref="Expr.SequenceSpread"/> — with an explicit iterative stack (the
    /// validation walker's flat-output traversal, and the evaluator's flat and counted
    /// spread/join evaluation, pinned by
    /// <c>Eval_SequenceSpread_LongChain_IsStackSafeForFlatAndCountedEvaluation</c>), so
    /// those two node kinds add NO depth in the INTERIOR of a spine: an arbitrarily long
    /// single-kind host-built join chain stays accepted, exactly as it evaluates
    /// today. What is charged is each RE-ENTRY from the iterative join machinery into
    /// generic recursive evaluation — the ALTERNATION link (a spread whose operand is a
    /// construct) and the HAND-OFF from a spine to a non-join composite expression — at
    /// EIGHT units each (see <c>TransitionWeight</c> and <c>JoinReentryWeight</c>).
    /// A <see cref="Expr.DotCall"/>
    /// link weighs THREE units, matching the several large resolution frames each
    /// link consumes at evaluation time. Every other node kind counts one level —
    /// including the unary/binary/comparison-chain/index/list spines that the evaluator
    /// itself handles iteratively, because the small-framed recursive consumers around
    /// evaluation (validation walk, optimizer analysis, pattern binding) still traverse them.
    /// </summary>
    EvaluatorIterativeJoinSpines,

    /// <summary>
    /// Consumers that recurse through the base <see cref="AstWalker"/> dispatch or
    /// their own recursive visitors for EVERY node kind (parser front-end passes,
    /// semantic model building). All nodes count toward depth. Parser-produced trees
    /// are unaffected by the difference: the parser has zero origin sites for
    /// <see cref="Expr.SequenceConstruct"/> and caps written spread chains at
    /// <c>Parser.MaxExpressionChainDepth</c>.
    /// </summary>
    FullyRecursive,
}

/// <summary>
/// Non-recursive structural-safety preflight for KatLang ASTs.
///
/// <para><b>Why this exists.</b> The public AST model (<see cref="Expr"/>,
/// <see cref="Algorithm"/>, <see cref="Pattern"/>, <see cref="ParameterPattern"/>,
/// <see cref="ScopeCtx"/>) is host-constructible, and every downstream consumer —
/// <see cref="AstWalker"/> validation, front-end elaboration passes, the optimizers,
/// and <see cref="Evaluator"/> expression evaluation — walks it recursively on the CLR
/// stack. A sufficiently deep tree therefore terminates the whole process with an
/// unhandleable <see cref="StackOverflowException"/>. This preflight runs BEFORE any
/// recursive consumer sees a tree, walking it with an explicit iterative stack and
/// rejecting structurally unsafe input through the normal structured-error protocols
/// (<see cref="EvalError"/> for evaluator entry points, <see cref="Diagnostic"/> for
/// the parser front end).</para>
///
/// <para><b>Depth definition.</b> Structural AST depth is a consumer-profile-weighted
/// cost over the longest parent-to-descendant reference path, counting both endpoints
/// plus any evaluator-machine transition cost on the traversed edges;
/// a one-unit root alone has depth 1. Counted nodes are <see cref="Expr"/>, <see cref="Algorithm"/>,
/// <see cref="Pattern"/>, <see cref="ParameterPattern"/>, and <see cref="ScopeCtx"/>
/// instances. <see cref="Property"/> and <see cref="CondBranch"/> are membranes: the
/// traversal passes through them to their contents without adding a level. On the
/// evaluator gates (<see cref="AstConsumerProfile.EvaluatorIterativeJoinSpines"/>) the
/// two internal sequence-join node kinds (<see cref="Expr.SequenceConstruct"/>,
/// <see cref="Expr.SequenceSpread"/>) also contribute no depth in a spine's INTERIOR,
/// because every consumer behind those gates walks single-kind spines with an
/// explicit iterative stack — an arbitrarily long single-kind host-built join chain
/// is a supported, pinned shape. Each RE-ENTRY into generic recursive evaluation is
/// weighted instead: a spread-of-construct alternation link, and a hand-off from a
/// spine to a non-join composite expression. Charging re-entries rather than spine
/// length is what makes an interleaved chain bounded while a pure one stays free. This is
/// distinct from — and deliberately much larger than — the runtime limit on
/// simultaneously active dynamic algorithm invocations
/// (<see cref="EvaluationLimits.MaxDepth"/>): a deeply RECURSIVE program has a shallow
/// AST and is governed by <see cref="EvaluationLimits.MaxDepth"/>; a deeply NESTED
/// program tree is governed by this preflight.</para>
///
/// <para><b>Ceilings.</b> Every FAT-FRAME consumer enforces
/// <see cref="EvaluationLimits.MaxSupportedAstDepth"/> (see its documentation for the
/// safety invariant and calibration): the evaluator entry points, front-end
/// ELABORATION (<c>FrontEndPipeline.FinalizeElaboration</c>, whose one gate judges the
/// tree elaboration receives and every tree it publishes, plus the standalone
/// <c>ParameterDetector.Detect</c> and <c>ImplicitArgumentResolver.Resolve</c>
/// boundaries), and semantic-model building.
/// <see cref="EvaluationLimits.MaxAstDepth"/> can only request a lower limit, so no
/// configuration can re-open the process-safety hole. Only the small-framed
/// WALKER-CLASS raw-syntax passes — the <c>Parser.ParseSyntax</c> post-parse
/// validation walk and the module composed-root load-invariant walk — plus the
/// module loader's measured traversal use the larger
/// <see cref="RawSyntaxMaxAstDepth"/>, so every parser capacity shape keeps parsing
/// while elaboration and evaluation apply their own bound. Both ceilings are
/// clamped inside <see cref="Check"/> itself.</para>
///
/// <para><b>Sharing and cycles.</b> Some public record collections remain
/// <see cref="IReadOnlyList{T}"/> views over caller-owned lists (OutputBundle is
/// deliberately an immutable snapshot), so hosts can still build shared acyclic
/// subgraphs and reference cycles through the caller-owned collections. Shared subtrees are legal and
/// are visited once (per-node longest-downward-path heights are memoized by reference
/// identity, keeping the walk <c>O(nodes + edges)</c> instead of exponential), while
/// depth is still judged over the longest PATH, so a shared subtree reached again
/// through a longer route is re-judged at that deeper position without being re-walked.
/// A call's argument bundle is enumerated as ONE weightless grouping child, so a bundle
/// shared by several calls — implicit lifting's synthesized arguments (FE-2) — is walked
/// once too; a rejection met at a shared bundle is positioned at the slot the slot-by-slot
/// walk would report.
/// Cycles are detected iteratively (a node reached again while still on the traversal
/// path) and rejected deterministically. The preflight never uses record structural
/// equality, recursive hashing, or <c>ToString()</c> — any of those would recurse over
/// the very tree it is guarding — only reference identity.</para>
///
/// <para><b>Costs.</b> The traversal uses no CLR recursion. Its explicit frame stack is
/// bounded by the ACTUAL root-to-node path in the traversed input, not necessarily by
/// the weighted depth limit: zero-weight internal sequence-join/spread spines may be
/// arbitrarily longer than their weighted depth while remaining CLR-stack-safe. The
/// reference-identity color/height table is linear in visited nodes. Under the supported
/// assumption that caller-owned collections remain stable during a check, overall time
/// and storage are <c>O(nodes + edges)</c> and <c>O(nodes)</c>, respectively. The
/// preflight charges nothing to any <see cref="Evaluation.EvaluationBudget"/>: it runs before
/// evaluation begins and consumes no steps, materialization, or string budget. An evaluator
/// run's admission walk observes the run's cancellation token before its first edge and after
/// every <see cref="CancellationCheckpointEdges"/> edges, so cancelling a run over a large graph
/// — such as signatures that stay distinct per owner because their names meet — costs a bounded
/// block of edges, never the rest of the walk; a walk that is not cancelled decides exactly as
/// before. A deferred-body admission during evaluation (<see cref="CheckDeferredBody"/>, its rejection
/// replay and <see cref="AccumulateDeferredRegionPrefixes"/>) observes the same token at the same
/// cadence under its own checkpoint kind. It holds no static state, so concurrent checks are independent.</para>
/// </summary>
internal static class AstStructuralPreflight
{
    internal static IReadOnlySet<string> AliasTargetHeads(object root, ValidationWork? work = null)
    {
        var heads = new HashSet<string>(StringComparer.Ordinal);
        var visited = new HashSet<object>(ReferenceEqualityComparer.Instance);
        var stack = new Stack<object>();
        stack.Push(root);
        while (stack.TryPop(out var node))
        {
            work?.Step();
            if (!visited.Add(node))
                continue;
            if (node is Algorithm.Alias { DeferredRegion: null } alias)
            {
                var head = alias.Target;
                while (head is Expr.DotCall { Args: null } edge)
                    head = edge.Target;
                if (head is Expr.Resolve resolve)
                    heads.Add(resolve.Name);
            }

            for (var index = 0; TryGetAliasValidationChild(node, index, out var child); index++)
            {
                work?.Step();
                stack.Push(child);
            }
        }

        return heads;
    }

    /// <summary>
    /// The alias nodes the pre-evaluation validation walk's contextual alias handling looks for
    /// (<see cref="ReachesAlias"/>): a callable alias outside a deferred module region. The admission walk
    /// tests every node it visits with the same predicate (<see cref="AdmittedProgramFacts.IsAliasFree"/>).
    /// </summary>
    internal static bool IsValidationAlias(object node) => node is Algorithm.Alias { DeferredRegion: null };

    /// <summary>
    /// Whether a <see cref="IsValidationAlias"/> node is reachable from <paramref name="root"/> through the
    /// alias-validation children (<see cref="TryGetAliasValidationChild"/>, a sub-enumeration of
    /// <see cref="TryGetChild"/>), memoized by reference identity in <paramref name="memo"/>: an entry is
    /// <see cref="AliasReached"/> or <see cref="AliasNotReached"/>. The memo holds int answers, not
    /// booleans, so the validation walk can reuse the storage of the structural preflight's height table
    /// (<see cref="PreEvaluationTables"/>), which hands it over CLEARED: no height survives as an answer.
    /// </summary>
    internal static bool ReachesAlias(object root, Dictionary<object, int> memo, ValidationWork? work = null,
        HashSet<DeclarationIdentity>? declarations = null)
    {
        if (memo.TryGetValue(root, out var known))
            return known == AliasReached;

        var stack = new Stack<(object Node, int NextChild)>();
        stack.Push((root, 0));
        while (stack.TryPop(out var frame))
        {
            work?.Step();
            if (memo.ContainsKey(frame.Node))
                continue;
            if (IsValidationAlias(frame.Node) && (declarations is null ||
                frame.Node is Algorithm.Alias { Declaration: { } id } && declarations.Contains(id)))
            {
                memo[frame.Node] = AliasReached;
                continue;
            }
            if (!TryGetAliasValidationChild(frame.Node, frame.NextChild, out var child))
            {
                memo[frame.Node] = AliasNotReached;
                continue;
            }
            if (!memo.TryGetValue(child, out var reaches))
            {
                stack.Push(frame);
                stack.Push((child, 0));
            }
            else if (reaches == AliasReached)
            {
                memo[frame.Node] = AliasReached;
            }
            else
            {
                stack.Push((frame.Node, frame.NextChild + 1));
            }
        }

        return memo[root] == AliasReached;
    }

    /// <summary>A <see cref="ReachesAlias"/> memo answer: an alias is reachable from the node.</summary>
    internal const int AliasReached = 1;

    /// <summary>A <see cref="ReachesAlias"/> memo answer: no alias is reachable from the node.</summary>
    internal const int AliasNotReached = 0;

    // Alias metadata follows the validation walk: a deferred body's provisional content is opaque,
    // but its host parent is complete and validated now. The structural-safety walk below still
    // enumerates every child through TryGetChild, including provisional content.
    internal static bool TryGetAliasValidationChild(object node, int index, out object child)
    {
        if (node is Algorithm { DeferredRegion: not null } deferred)
        {
            if (index == 0 && deferred.Parent is { } parent)
            {
                child = parent;
                return true;
            }

            child = null!;
            return false;
        }

        return TryGetChild(node, index, out child);
    }

    /// <summary>
    /// Structural gate for the raw-syntax consumers: the post-parse validation walk
    /// in <c>Parser.ParseSyntax</c> and the module loader's composed-root
    /// load-invariant walk (both walker-class small frames, process-isolated failure
    /// boundary ~3,000-4,000 nodes on a 1 MiB Debug stack, ≥4.5x margin), plus the
    /// module loader's own rebuilding traversal (heavier frames, measured failure
    /// boundary ~1,600-1,700 counted levels Debug / ~1,300-1,600 Release, ≥2.0x
    /// margin — see <c>ModuleLoader.MaxTraversalDepth</c>). 640 admits every tree
    /// the parser can emit (the cumulative weighted recursion budget
    /// <c>Parser.MaxNestingDepth</c> = 384 units caps single-mechanism trees at
    /// ~385 nodes), keeping the raw parser capacity fully intact.
    ///
    /// <para>Every FAT-FRAME consumer is gated by the evaluation ceiling
    /// (<see cref="EvaluationLimits.MaxSupportedAstDepth"/>) instead: front-end
    /// elaboration (a composed tree of ~500-626 nodes overflows a 1 MiB thread inside
    /// <c>ParameterDetector.RewriteParams</c>, Debug and Release alike; the standalone
    /// <c>ParameterDetector.Detect</c> and <c>ImplicitArgumentResolver.Resolve</c>
    /// boundaries gate the same ceiling), semantic-model building (a 640-node spine
    /// overflows a 512 KiB thread; a 300-node one completes within it), and
    /// evaluation itself. Raw syntax between the two gates parses but front-end
    /// elaboration rejects it with one structured diagnostic.</para>
    /// </summary>
    internal const int RawSyntaxMaxAstDepth = 640;

    /// <summary>
    /// Checks one root node (an <see cref="Expr"/> or <see cref="Algorithm"/>).
    /// Returns <c>null</c> when the tree is structurally safe, otherwise the rejection.
    /// Depth is WEIGHTED by the consumer profile: under
    /// <see cref="AstConsumerProfile.EvaluatorIterativeJoinSpines"/> the internal
    /// sequence-join node kinds contribute no depth because every consumer behind that
    /// gate walks their spines iteratively, and each dot-call link costs THREE units
    /// because its resolution machinery consumes several frames per link; every other
    /// node counts one level.
    /// </summary>
    internal static AstStructuralRejection? Check(
        object root,
        int maxDepth,
        AstConsumerProfile profile,
        FrontEndTraversalObservations? observations = null)
        => CheckCore(root, maxDepth, profile, observations, detectCallCapture: false, deferredMemo: null, out _, out _);

    /// <summary>The source pipeline's elaboration gate. A module held directly by a property has no
    /// wrapper expression carrying its import site, so a refusal also inspects the property edge.</summary>
    internal static AstStructuralRejection? CheckSourceElaboration(Algorithm root, CancellationToken cancellationToken)
        => CheckCore(root, EvaluationLimits.MaxSupportedAstDepth, AstConsumerProfile.FullyRecursive,
            observations: null, detectCallCapture: false, deferredMemo: null, out _, out _,
            locatePropertyImports: true, cancellationToken: cancellationToken);

    /// <summary>
    /// <see cref="Check"/>, also reporting the root's exact weighted height under <paramref name="profile"/> (-1 on a
    /// rejection). The rejection test of the walk is exactly <c>height &gt; maxDepth</c> over an acyclic graph, so an
    /// unchanged immutable root that fits a lower limit under the same profile needs no second walk.
    /// </summary>
    internal static AstStructuralRejection? CheckMeasuringHeight(
        object root,
        int maxDepth,
        AstConsumerProfile profile,
        out int rootHeight)
        => CheckCore(root, maxDepth, profile, observations: null, detectCallCapture: false, deferredMemo: null, out _, out rootHeight);

    /// <summary>
    /// The module loader's gate over a deferred materialization's COMPOSED body (<see cref="AstConsumerProfile.FullyRecursive"/>):
    /// <see cref="CheckMeasuringHeight"/>, except that a module view whose height an earlier materialization published
    /// (<see cref="CompletedModuleViews"/>) is not walked where that height FITS at the occurrence — the walk takes the
    /// height, exactly what walking the immutable view would compute — and that the height of every module view the walk
    /// does walk is staged in <paramref name="moduleViews"/>. The verdict and the root's height are the ordinary walk's.
    /// A rejection replays the ordinary walk, so its kind and span never depend on which views were reused (a reused
    /// view's interior is absent from this walk's table). The caller judges a LOWER limit of the same profile from
    /// <paramref name="rootHeight"/>, as <see cref="CheckMeasuringHeight"/> allows.
    /// </summary>
    internal static AstStructuralRejection? CheckComposedModuleBody(
        object root,
        int maxDepth,
        CompletedModuleViews.Attempt moduleViews,
        out int rootHeight)
    {
        var rejection = CheckCore(root, maxDepth, AstConsumerProfile.FullyRecursive, observations: null, detectCallCapture: false,
            deferredMemo: null, out _, out rootHeight, moduleViews: moduleViews);
        if (moduleViews.Verifies)
        {
            var ordinary = CheckMeasuringHeight(root, maxDepth, AstConsumerProfile.FullyRecursive, out var ordinaryHeight);
            if ((ordinary is null) != (rejection is null) || ordinary is null && ordinaryHeight != rootHeight)
                throw new InvalidOperationException(
                    $"A composed-body gate that reused completed module views decided {(rejection is null ? $"height {rootHeight}" : "a rejection")}, "
                    + $"the ordinary walk {(ordinary is null ? $"height {ordinaryHeight}" : "a rejection")}.");
        }

        if (rejection is null || !moduleViews.Shares)
            return rejection;
        rootHeight = -1;
        return Check(root, maxDepth, AstConsumerProfile.FullyRecursive)
            ?? throw new InvalidOperationException("Internal error: a composed body was rejected only by the gate that reused completed module views.");
    }

    /// <summary>
    /// The evaluator's admission walk: <see cref="Check"/>
    /// over a run's program, which also decides the run's program facts in the SAME walk
    /// (<see cref="AdmittedProgramFacts"/>, meaningful only when the tree is accepted): its J7 fact
    /// (<see cref="MayCaptureCalls"/>), its runtime-alias fact (<see cref="MayReachRuntimeAlias"/>) and
    /// whether it holds a deferred module region. Every node this walk can reach is visited exactly once,
    /// so the facts are the whole admitted graph's, with no second traversal of META-free programs.
    /// <paramref name="nodeCountHint"/> is the capacity its height table starts with (an earlier walk's
    /// count over this graph, or 0); capacity only. An ACCEPTED walk hands that table over to
    /// <paramref name="tables"/> as its last act, for the run's validation walk to reuse the storage
    /// (<see cref="PreEvaluationTables"/>); a rejecting walk hands nothing over. <paramref name="observations"/>
    /// records the walk passively, as for <see cref="Check"/>. <paramref name="propertyBindings"/> is the run's
    /// per-list duplicate verdict table: with it, the walk also asks every level it visits for a repeated name
    /// (<see cref="AdmittedProgramFacts.DeclaresEachNameOnce"/>); without it that fact stays unproved.
    /// </summary>
    internal static AstStructuralRejection? CheckAdmittedProgram(
        object root,
        int maxDepth,
        AstConsumerProfile profile,
        out AdmittedProgramFacts facts,
        int nodeCountHint = 0,
        PreEvaluationTables? tables = null,
        FrontEndTraversalObservations? observations = null,
        Evaluation.PropertyBindingIndexCache? propertyBindings = null,
        CancellationToken cancellationToken = default)
        => CheckCore(root, maxDepth, profile, observations, detectCallCapture: true, deferredMemo: null, out facts, out _,
            nodeCountHint, tables, propertyBindings: propertyBindings, cancellationToken: cancellationToken);

    /// <summary>
    /// How many edges the admission walk follows between two observations of a cancellable run's token
    /// (<see cref="FrontEndCancellationCheckpoint.EvaluatorPreflight"/>; the walk also observes it before its
    /// first edge). The walk costs O(nodes + edges) of the admitted graph — shared nodes are visited once —
    /// so the bound is on the work a cancelled run can still spend here, never on what the walk admits:
    /// a run that is not cancelled reaches exactly the verdict, the program facts and the table it reached before.
    /// The duplicate name check the walk makes at every level reads the level's names on the same countdown
    /// (<see cref="DuplicateScanWork"/>): at most this many reads, edges and names together, between two readings of
    /// the token, however long a list is. The names bring a plain reading forward; the observed checkpoints stay one
    /// every this many edges.
    /// </summary>
    internal const int CancellationCheckpointEdges = 1024;

    /// <summary>
    /// Completed, context-independent subtree facts for ONE run's deferred-body checks. Only
    /// fully visited nodes enter the memo: an in-flight node cannot publish a height, even if
    /// a later ancestor rejects. The admitted graph must remain stable for this memo's run.
    /// </summary>
    internal sealed class DeferredAdmissionMemo
    {
        internal readonly Dictionary<object, DeferredNodeFacts> Completed = new(ReferenceEqualityComparer.Instance);

        /// <summary>
        /// The run's per-list duplicate verdict table when this memo's checks also ask every level they visit for a
        /// repeated name (THE DUPLICATE NAME RULE, <see cref="DuplicatePropertyNames"/>); null: not asked.
        /// </summary>
        internal Evaluation.PropertyBindingIndexCache? PropertyBindings { get; init; }

        /// <summary>
        /// Whether some level a check of this memo visited declares a name twice. It is set the moment the level is
        /// visited, so it also covers a completed subtree that later checks skip. A body checked while it is set
        /// requires the ordered scan (<see cref="DuplicatePropertyNames.FindFirst"/>) for its verdict, which reads
        /// the verdicts these checks stored in <see cref="PropertyBindings"/> and decides no list again.
        /// </summary>
        internal bool MayHoldDuplicate { get; set; }
    }

    internal readonly record struct DeferredNodeFacts(int Height, bool HasDeferredRegion);

    /// <summary>
    /// The ordinary evaluator-profile check with run-local reuse across materializations. A
    /// previously completed subtree is skipped only if its height FITS at this occurrence;
    /// otherwise the ordinary walk locates the rejection, preserving fresh-check error spans.
    /// <para>The admitting run's <paramref name="cancellationToken"/> is observed by both walks — the check and the
    /// replay that positions its rejection — before their first edge and after every
    /// <see cref="CancellationCheckpointEdges"/> edges (<see cref="FrontEndCancellationCheckpoint.EvaluatorDeferredAdmission"/>,
    /// recorded in <paramref name="observations"/> with the walks' edges). A cancelled check leaves only what an
    /// uncancelled one would also have published: the facts of subtrees it COMPLETED (an in-flight node never enters
    /// <paramref name="memo"/>, exactly as under a rejection), so the memo stays sound for any later check.</para>
    /// </summary>
    internal static AstStructuralRejection? CheckDeferredBody(
        object root,
        int maxDepth,
        DeferredAdmissionMemo memo,
        out bool hasDeferredRegions,
        FrontEndTraversalObservations? observations = null,
        CancellationToken cancellationToken = default)
    {
        var rejection = CheckCore(root, maxDepth, AstConsumerProfile.EvaluatorIterativeJoinSpines,
            observations, detectCallCapture: false, deferredMemo: memo, out _, out _,
            checkpoint: FrontEndCancellationCheckpoint.EvaluatorDeferredAdmission, cancellationToken: cancellationToken);
        hasDeferredRegions = rejection is null && memo.Completed[root].HasDeferredRegion;
        // Reuse can omit descendants from THIS walk's local height table. On rejection,
        // replay the ordinary walk once: its first crossing/cycle and shared-grouping slot
        // determine the established error location independently of earlier admissions.
        return rejection is null ? null
            : CheckCore(root, maxDepth, AstConsumerProfile.EvaluatorIterativeJoinSpines, observations, detectCallCapture: false,
                    deferredMemo: null, out _, out _, checkpoint: FrontEndCancellationCheckpoint.EvaluatorDeferredAdmission,
                    cancellationToken: cancellationToken)
                ?? throw new InvalidOperationException("The deferred AST changed during structural admission.");
    }

    /// <summary>
    /// The program facts the admission walk decides (<see cref="CheckAdmittedProgram"/>).
    /// <see cref="HasMetaBinder"/> records which J7 clause fired: a <c>meta</c> capture or clause binder
    /// (<see cref="IsMetaBinder"/>), as opposed to a loop spelling or a deferred region. A run is
    /// <see cref="IsLoopOnly"/> when it may capture but holds no META binder and no deferred region: its
    /// only META binders are then the builtin loops' <c>step</c> parameters (per-site plan retention,
    /// <see cref="Evaluation.EvaluationBudget.UsesPerSiteInvocationPlans"/>). <see cref="TreeNodeCount"/> is the number of
    /// distinct nodes when the walk reached EVERY node through exactly one edge (the admitted graph is a TREE: no
    /// shared node, no cycle), and 0 otherwise — the conservative answer. A per-site run reuses it to walk the
    /// program without a per-node memo (<c>Evaluator.InheritedTransportNames</c>); it decides nothing else.
    /// <see cref="NodeCount"/> is the number of distinct nodes this walk visited, shared or not: the size
    /// its own reference table reached. The evaluator hands it to the pre-evaluation validation walk as
    /// the capacity of that walk's tables over the same graph; it decides nothing.
    /// <para><see cref="IsAliasFree"/> is <c>true</c> only when this COMPLETE walk (no deferred-admission memo,
    /// so no subtree is skipped) visited every node of the admitted graph and none is a
    /// <see cref="IsValidationAlias"/> node. It proves that <see cref="ReachesAlias"/> answers <c>false</c> for
    /// every node of the graph — the alias reach follows a sub-enumeration of this walk's children — so the
    /// validation walk, whose nodes all belong to the same graph, can skip building its alias-reach table
    /// with no change to any visit, check or verdict. <c>false</c> (also the <c>default</c>) is the
    /// conservative answer: the table is built and walked as before.</para>
    /// <para><see cref="AliasDeclarationsAgree"/> is <c>true</c> only when this complete walk proved that every two
    /// aliases of one declaration in the graph have one written target and one set of declaration fields — kind,
    /// opens and own declarations (<see cref="AliasDeclarationGate"/>): the alias declaration rule and its field
    /// rule (FWD-03, <see cref="AliasDeclarationTargets"/>) can then refuse nothing, so the
    /// validation skips its scan. <c>false</c> (also the <c>default</c>) is the conservative answer: the scan runs.</para>
    /// <para><see cref="AlgorithmBodiesAgree"/> is <c>true</c> only when this complete walk proved that every two standalone
    /// algorithms of one declaration in the graph are of one kind and share their parameter and row lists (a family: its
    /// branch list) (<see cref="AlgorithmBodyGate"/>): the algorithm body rule (owner decision of 2026-12-08, option 4,
    /// <see cref="AlgorithmDeclarationBodies"/>) can then refuse nothing, so the validation skips its scan. <c>false</c>
    /// (also the <c>default</c>) is the conservative answer: the scan runs.</para>
    /// <para><see cref="DeclaresEachNameOnce"/> is <c>true</c> only when this complete walk asked every level it
    /// visited — each algorithm that is no deferred placeholder and each host-supplied parent scope — and none declares
    /// a name twice (<see cref="DuplicatePropertyNames.LevelHoldsDuplicate"/>): the duplicate name rule (owner decision
    /// of 2026-12-10, option A-1, <see cref="DuplicatePropertyNames"/>) can then refuse nothing, so the validation
    /// skips its scan. <see cref="RepeatedNamesDecided"/> is <c>true</c> only when such a walk found a level that
    /// does: it asked every level, so the run's verdict table holds the verdict of every list that repeats a name, and
    /// the validation's ordered scan reads those verdicts instead of deciding any list again. Both <c>false</c> (also
    /// the <c>default</c>) is the conservative answer: the scan runs and decides every list it visits.</para>
    /// </summary>
    internal readonly record struct AdmittedProgramFacts(
        bool MayCaptureCalls, bool MayReachRuntimeAlias, bool HasDeferredModuleRegion, bool HasMetaBinder = false,
        int TreeNodeCount = 0, int NodeCount = 0, bool IsAliasFree = false, bool AliasDeclarationsAgree = false,
        bool AlgorithmBodiesAgree = false, bool DeclaresEachNameOnce = false, bool RepeatedNamesDecided = false)
    {
        /// <summary>The J7 gate fired only through the builtin loops: no user META binder, no deferred region.</summary>
        internal bool IsLoopOnly => MayCaptureCalls && !HasMetaBinder && !HasDeferredModuleRegion;
    }

    /// <summary>The user-META clause of <see cref="MayCaptureCalls"/>: a <c>meta</c> capture or clause binder.</summary>
    internal static bool IsMetaBinder(object node)
        => node is CaptureParameterPattern { Kind: ParameterKind.Meta } or Pattern.Bind { ParameterKind: ParameterKind.Meta };

    /// <summary>
    /// <b>PROGRAM-GATED RUNTIME-ALIAS REACH</b> (FWD-02, META-S3-2). A runtime-target alias is an alias
    /// node whose own target is a runtime row (<see cref="AliasTargetRows.IsRuntimeRow"/>), and every such
    /// node is part of the program a run admits — or of a DEFERRED MODULE REGION, whose modules are
    /// unknown until a branch selects it (conservatively a reach, as for J7). A run reaches a runtime
    /// alias only if its admitted graph holds one, so the run is pre-marked from this fact before any
    /// resolver runs (<see cref="Evaluation.EvaluationBudget.MayReachRuntimeAliases"/>). Conservative: a
    /// false positive costs only identity-only fast paths.
    /// </summary>
    internal static bool MayReachRuntimeAlias(object node)
        => node is Algorithm { DeferredRegion: not null }
            || (node is Algorithm.Alias alias && AliasTargetRows.IsRuntimeRow(alias.Target));

    /// <summary>
    /// <b>J7 — PROGRAM-GATED PLAN RETENTION</b> (CallReference). A META capture can only happen at a
    /// <c>meta</c> parameter binding — of a user algorithm, or of a builtin whose registry signature
    /// declares one (META-S3-3: <c>while(meta step)</c>, <c>repeat(meta step, count)</c>) — so a run
    /// retains invocation plans iff its admitted graph MAY perform META capture: a node that is a
    /// <see cref="ParameterKind.Meta"/> capture or clause binder; a node that may reach a META-declaring
    /// builtin — a name or dot edge spelled with its prelude name
    /// (<see cref="BuiltinRegistry.MetaBuiltinNames"/>: every route admitted source has to such a
    /// builtin spells it — a plain call, a dot fallback, an alias target, a higher-order argument, an
    /// opened or parent-scope declaration — and a user declaration of the same name is a conservative
    /// false positive) or a host-built builtin node of one; or a DEFERRED MODULE REGION (its modules are
    /// unknown until a branch selects it and may declare <c>meta</c> or reach a loop, so a program with
    /// any deferred region retains plans even if its modules declare none — a recorded performance
    /// limitation). The walk is this preflight's own child enumeration (<see cref="TryGetChild"/>):
    /// root declarations, nested blocks and properties, uncalled bodies, clause-family branches, opens,
    /// parameter patterns and shared implicit-signature templates, eagerly elaborated modules and every
    /// host-attached parent scope. Host operations declare no META; the prelude is not walked, which is
    /// why the builtin clause keys on the spelled name. The decision is conservative: a false negative
    /// would lose the retained supply of a cell a later META observes (the binder fails loudly), a false
    /// positive costs only plan retention.
    /// </summary>
    internal static bool MayCaptureCalls(object node)
        => node is Algorithm { DeferredRegion: not null }
            || IsMetaBinder(node)
            || node is Expr.Resolve resolve && BuiltinRegistry.MetaBuiltinNames.Contains(resolve.Name)
            || node is Expr.DotCall dot && BuiltinRegistry.MetaBuiltinNames.Contains(dot.Name)
            || node is Algorithm.Builtin builtin && BuiltinRegistry.GetBuiltin(builtin.Id).DeclaresMetaParameter;

    private static AstStructuralRejection? CheckCore(
        object root,
        int maxDepth,
        AstConsumerProfile profile,
        FrontEndTraversalObservations? observations,
        bool detectCallCapture,
        DeferredAdmissionMemo? deferredMemo,
        out AdmittedProgramFacts facts,
        out int rootHeight,
        int nodeCountHint = 0,
        PreEvaluationTables? tables = null,
        CompletedModuleViews.Attempt? moduleViews = null,
        bool locatePropertyImports = false,
        FrontEndCancellationCheckpoint checkpoint = FrontEndCancellationCheckpoint.EvaluatorPreflight,
        Evaluation.PropertyBindingIndexCache? propertyBindings = null,
        CancellationToken cancellationToken = default)
    {
        // Module-view heights are facts of the fully recursive profile (CheckComposedModuleBody, its one caller).
        if (moduleViews is not null && profile != AstConsumerProfile.FullyRecursive)
            throw new ArgumentException("Completed module-view heights are fully recursive heights.", nameof(moduleViews));

        // Evaluation and source elaboration poll their own operation's token. Source elaboration passes no observer.
        var observesCancellation = cancellationToken.CanBeCanceled;
        if (observesCancellation)
            FrontEndTraversalObservations.ObserveCancellation(observations, checkpoint, cancellationToken);
        var mayCaptureCalls = false;
        var mayReachRuntimeAlias = false;
        var hasDeferredRegion = false;
        var hasMetaBinder = false;
        var hasValidationAlias = false;
        // FWD-03: whether two aliases of one declaration with different written targets or declaration fields may
        // exist (AliasDeclarationsAgree).
        var aliasDeclarations = default(AliasDeclarationGate);
        // Whether two standalone algorithms of one declaration with different written bodies may exist
        // (AlgorithmBodiesAgree).
        var algorithmBodies = default(AlgorithmBodyGate);
        // THE DUPLICATE NAME RULE: whether some level this walk visited declares a name twice (DeclaresEachNameOnce;
        // a deferred-body check records it in its memo, which outlives the walk). Every level is asked, also after
        // one answered yes, so the ordered scan that reports the refusal decides no list again
        // (RepeatedNamesDecided).
        var duplicateBindings = propertyBindings ?? deferredMemo?.PropertyBindings;
        // The countdown to the next reading of the token: this walk's edges and the names the check reads.
        var reads = new DuplicateScanWork(cancellationToken);
        var mayHoldDuplicate = false;
        // Whether some node was reached through a second edge (shared, or a cycle): the graph is no tree.
        var reachedTwice = false;
        facts = default;
        rootHeight = -1;
        // The hard ceiling is enforced HERE, not only at the configuration surface, so
        // no caller — present or future — can hand in a raised limit and re-open the
        // process-safety hole. The fully-recursive profile may use the larger
        // raw-syntax cap (its gated consumers use far shallower frames); nothing may
        // exceed it.
        var ceiling = profile == AstConsumerProfile.FullyRecursive
            ? RawSyntaxMaxAstDepth
            : EvaluationLimits.MaxSupportedAstDepth;
        if (maxDepth > ceiling)
            maxDepth = ceiling;

        if (maxDepth < 1)
            return new AstStructuralRejection(AstStructuralViolation.DepthExceeded, SpanOf(root));

        if (deferredMemo is not null && deferredMemo.Completed.TryGetValue(root, out var knownRoot)
            && knownRoot.Height <= maxDepth)
            return null;

        // Frames: the explicit DFS path. frames[i].Node is the i-th node on the current
        // root-to-node path, so the frame count is the PATH LENGTH IN NODES (bounded by
        // the input size, since weight-0 join nodes stay on the path without consuming
        // depth budget), while pathWeight tracks the WEIGHTED depth that is judged
        // against the limit. The array starts small and doubles so ordinary shallow
        // programs do not pay for deep ones.
        var frames = new Frame[32];
        // Deferred-only metadata has a parallel array so ordinary preflights keep their
        // original frame layout and allocate no extra per-node state.
        bool[]? deferredReach = deferredMemo is null ? null : new bool[frames.Length];
        var frameCount = 0;
        var pathWeight = 0;

        // Longest-downward WEIGHTED heights by reference identity. OnStack marks nodes
        // on the current path (gray); a non-negative value is the memoized weighted
        // height of a completed node (black). Reference identity is essential: record
        // structural equality would recursively walk the tree this guard exists to
        // reject.
        const int OnStack = OnStackHeight;
        // `nodeCountHint` is capacity only (an earlier walk's node count over this graph, or 0): the
        // table starts at its final size instead of doubling up to it. It decides nothing.
        var heights = new Dictionary<object, int>(nodeCountHint, ReferenceEqualityComparer.Instance);
        observations?.RecordStructuralPreflightCapacityHint(nodeCountHint);

        var rootWeight = NodeWeight(root, profile);
        if (rootWeight > maxDepth)
            return new AstStructuralRejection(AstStructuralViolation.DepthExceeded, SpanOf(root));

        frames[frameCount++] = new Frame(root, rootWeight, incomingTransitionWeight: 0);
        if (deferredReach is not null)
            deferredReach[0] = root is Algorithm { DeferredRegion: not null };
        pathWeight = rootWeight;
        heights[root] = OnStack;
        if (detectCallCapture)
        {
            mayCaptureCalls = MayCaptureCalls(root);
            mayReachRuntimeAlias = MayReachRuntimeAlias(root);
            hasDeferredRegion = root is Algorithm { DeferredRegion: not null };
            hasMetaBinder = IsMetaBinder(root);
            hasValidationAlias = IsValidationAlias(root);
            aliasDeclarations.Note(root);
            algorithmBodies.Note(root);
        }
        if (duplicateBindings is not null && DuplicatePropertyNames.LevelHoldsDuplicate(root, duplicateBindings, ref reads))
        {
            mayHoldDuplicate = true;
            deferredMemo?.MayHoldDuplicate = true;
        }

        while (frameCount > 0)
        {
            ref var frame = ref frames[frameCount - 1];

            if (!TryGetChild(frame.Node, frame.NextChildIndex, out var child))
            {
                // A zero-weight host join spine can unwind arbitrarily many frames without another edge.
                if (observesCancellation && frameCount % CancellationCheckpointEdges == 0)
                    cancellationToken.ThrowIfCancellationRequested();
                // All children processed: this node's weighted height is now exact.
                var height = frame.MaxChildHeight + frame.NodeWeight;
                var heightAtParent = frame.IncomingTransitionWeight + height;
                heights[frame.Node] = height;
                if (moduleViews is not null && CompletedModuleViews.IsModuleView(frame.Node, out var walkedView))
                    moduleViews.StageHeight(walkedView, height);
                var subtreeHasDeferredRegion = deferredReach is not null && deferredReach[frameCount - 1];
                if (deferredMemo is not null)
                    deferredMemo.Completed[frame.Node] = new(height, subtreeHasDeferredRegion);
                pathWeight -= frame.NodeWeight + frame.IncomingTransitionWeight;
                frameCount--;
                if (frameCount > 0)
                {
                    ref var parent = ref frames[frameCount - 1];
                    if (heightAtParent > parent.MaxChildHeight)
                        parent.MaxChildHeight = heightAtParent;
                    if (deferredReach is not null)
                        deferredReach[frameCount - 1] |= subtreeHasDeferredRegion;
                }

                continue;
            }

            frame.NextChildIndex++;
            observations?.RecordStructuralPreflightEdge();
            moduleViews?.Observations?.RecordDeferredCompositionGateEdge();
            if (observesCancellation && reads.AfterEdge())
                FrontEndTraversalObservations.ObserveCancellation(observations, checkpoint, cancellationToken);

            var transitionWeight = TransitionWeight(frame.Node, child, profile);

            var knownChild = heights.TryGetValue(child, out var childHeight);
            if (!knownChild && deferredMemo is not null && deferredMemo.Completed.TryGetValue(child, out var previousChild)
                && pathWeight + transitionWeight + previousChild.Height <= maxDepth)
            {
                // It fits here. Remember this occurrence locally too, so a later deeper
                // occurrence retains the ordinary shared-node rejection and positioning.
                heights[child] = childHeight = previousChild.Height;
                knownChild = true;
            }

            if (!knownChild && moduleViews is not null && CompletedModuleViews.IsModuleView(child, out var completedView)
                && moduleViews.TryGetReusableHeight(completedView, out var completedHeight)
                && pathWeight + transitionWeight + completedHeight <= maxDepth)
            {
                // A completed module view whose height fits here: its height is what walking it would compute, and an
                // immutable view reaches nothing on this path, so it is a completed child of this walk.
                heights[child] = childHeight = completedHeight;
                knownChild = true;
                moduleViews.Observations?.RecordCompletedModuleViewReuse();
            }

            if (knownChild)
            {
                reachedTwice = true;
                // A shared argument bundle is a grouping node of this walk only: a rejection met
                // AT it is positioned at the slot the slot-by-slot walk reports.
                if (deferredMemo is null && (child is OutputBundle or ImplicitSignatureTemplate)
                    && (childHeight == OnStack || pathWeight + transitionWeight + childHeight > maxDepth))
                    return RejectWithinGroupingNode(child, heights, pathWeight + transitionWeight, maxDepth, frames, frameCount,
                        observations, checkpoint, locatePropertyImports, cancellationToken);

                if (childHeight == OnStack)
                    return new AstStructuralRejection(AstStructuralViolation.CycleDetected, SpanOf(child, frames, frameCount, locatePropertyImports, cancellationToken));

                // Completed shared node: the deepest path through THIS occurrence is the
                // current weighted path plus the memoized weighted height — judged
                // without re-walking the shared subtree.
                if (pathWeight + transitionWeight + childHeight > maxDepth)
                    return new AstStructuralRejection(AstStructuralViolation.DepthExceeded, SpanOf(child, frames, frameCount, locatePropertyImports, cancellationToken));

                var childHeightAtParent = transitionWeight + childHeight;
                if (childHeightAtParent > frame.MaxChildHeight)
                    frame.MaxChildHeight = childHeightAtParent;
                if (deferredMemo is not null)
                    deferredReach![frameCount - 1] |= deferredMemo.Completed[child].HasDeferredRegion;
                continue;
            }

            var childWeight = NodeWeight(child, profile);
            if (pathWeight + transitionWeight + childWeight > maxDepth)
                return new AstStructuralRejection(AstStructuralViolation.DepthExceeded, SpanOf(child, frames, frameCount, locatePropertyImports, cancellationToken));

            heights[child] = OnStack;
            if (detectCallCapture)
            {
                if (!mayCaptureCalls)
                    mayCaptureCalls = MayCaptureCalls(child);
                if (!mayReachRuntimeAlias)
                    mayReachRuntimeAlias = MayReachRuntimeAlias(child);
                if (!hasDeferredRegion)
                    hasDeferredRegion = child is Algorithm { DeferredRegion: not null };
                if (!hasMetaBinder)
                    hasMetaBinder = IsMetaBinder(child);
                if (!hasValidationAlias)
                    hasValidationAlias = IsValidationAlias(child);
                aliasDeclarations.Note(child);
                algorithmBodies.Note(child);
            }
            if (duplicateBindings is not null && DuplicatePropertyNames.LevelHoldsDuplicate(child, duplicateBindings, ref reads))
            {
                mayHoldDuplicate = true;
                deferredMemo?.MayHoldDuplicate = true;
            }
            if (frameCount == frames.Length)
            {
                Array.Resize(ref frames, frames.Length * 2);
                if (deferredReach is not null)
                    Array.Resize(ref deferredReach, frames.Length);
            }
            if (deferredReach is not null)
                deferredReach[frameCount] = child is Algorithm { DeferredRegion: not null };
            frames[frameCount++] = new Frame(child, childWeight, transitionWeight);
            pathWeight += transitionWeight + childWeight;
        }

        rootHeight = heights[root];
        facts = new AdmittedProgramFacts(mayCaptureCalls, mayReachRuntimeAlias, hasDeferredRegion, hasMetaBinder,
            TreeNodeCount: reachedTwice ? 0 : heights.Count, NodeCount: heights.Count,
            // Only the admission walk tests the predicate, and only a memo-free walk visits every node.
            IsAliasFree: detectCallCapture && deferredMemo is null && !hasValidationAlias,
            AliasDeclarationsAgree: detectCallCapture && deferredMemo is null && moduleViews is null && !aliasDeclarations.MayConflict,
            AlgorithmBodiesAgree: detectCallCapture && deferredMemo is null && moduleViews is null && !algorithmBodies.MayConflict,
            // Only a walk that asked every level proves either: one with the run's verdict table that skipped no subtree.
            DeclaresEachNameOnce: propertyBindings is not null && deferredMemo is null && moduleViews is null && !mayHoldDuplicate,
            RepeatedNamesDecided: propertyBindings is not null && deferredMemo is null && moduleViews is null && mayHoldDuplicate);
        // The table's last use: its storage moves on to the run's validation walk, which clears it.
        tables?.HandOver(heights);
        return null;
    }

    /// <summary>
    /// The evaluator-weighted PREFIX of every deferred module region reachable from an ADMITTED
    /// <paramref name="root"/>: the heaviest weighted path from the root down to (but excluding)
    /// a placeholder carrying the region, plus <paramref name="rootPrefix"/> — the prefix of the
    /// position <paramref name="root"/> itself occupies. A materialized body replaces its
    /// placeholder at exactly these positions, so the composed tree the evaluator consumes is
    /// within <c>maxDepth</c> iff the body passes <see cref="Check"/> at <c>maxDepth - prefix</c>
    /// (a placeholder and its materialization are both one-unit algorithm nodes reached over the
    /// same zero-transition edge). The prefix is the MAXIMUM over every path — a placeholder in a
    /// shared subtree is judged at its deepest occurrence, exactly as <see cref="Check"/> judges a
    /// shared node. Incremental longest-path propagation retains the deepest <paramref name="arrivals"/>
    /// across bodies: a node is expanded only when its arrival grows, and known region-free subgraphs
    /// from <paramref name="memo"/> are skipped. Arrivals are non-negative integers bounded by the
    /// admitted run's ceiling (at most 300), so total propagation is bounded by that constant times
    /// the unique graph's nodes and edges, rather than the number of materializations times a shared
    /// payload's size. No CLR recursion. Only meaningful for roots <see cref="Check"/> accepted
    /// under <paramref name="profile"/> (acyclic graphs), at the supplied prefix.
    /// <para>The admitting run's <paramref name="cancellationToken"/> is observed before the first edge and after every
    /// <see cref="CancellationCheckpointEdges"/> edges (<see cref="FrontEndCancellationCheckpoint.EvaluatorDeferredAdmission"/>,
    /// recorded in <paramref name="observations"/> with <see cref="FrontEndTraversalObservations.DeferredRegionPrefixEdges"/>).
    /// Pending stack pops also poll in blocks, including leaves and memo hits.
    /// A cancelled accumulation leaves <paramref name="prefixes"/> and <paramref name="arrivals"/> PARTIAL — an arrival can
    /// be recorded for a node whose children were never propagated — so its caller must never reuse them
    /// (<see cref="Evaluation.DeferredBodyAdmission"/> abandons its whole state).</para>
    /// </summary>
    internal static void AccumulateDeferredRegionPrefixes(
        object root,
        int rootPrefix,
        AstConsumerProfile profile,
        Dictionary<DeferredModuleRegion, int> prefixes,
        Dictionary<object, int> arrivals,
        DeferredAdmissionMemo? memo = null,
        FrontEndTraversalObservations? observations = null,
        CancellationToken cancellationToken = default)
    {
        var observesCancellation = cancellationToken.CanBeCanceled;
        if (observesCancellation)
            FrontEndTraversalObservations.ObserveCancellation(
                observations, FrontEndCancellationCheckpoint.EvaluatorDeferredAdmission, cancellationToken);
        var popsBeforeCheckpoint = AstStructuralPreflight.CancellationCheckpointEdges;
        var edgesBeforeCheckpoint = CancellationCheckpointEdges;
        var stack = new Stack<(object Node, int Depth)>();
        stack.Push((root, rootPrefix + NodeWeight(root, profile)));
        while (stack.TryPop(out var frame))
        {
            // A wide leaf or shared-child frontier can drain without another child edge.
            if (observesCancellation && --popsBeforeCheckpoint == 0)
            {
                popsBeforeCheckpoint = AstStructuralPreflight.CancellationCheckpointEdges;
                cancellationToken.ThrowIfCancellationRequested();
            }

            var (node, depth) = frame;
            if (memo is not null && memo.Completed.TryGetValue(node, out var facts) && !facts.HasDeferredRegion)
                continue;
            if (arrivals.TryGetValue(node, out var current) && current >= depth)
                continue;
            arrivals[node] = depth;
            if (node is Algorithm { DeferredRegion: { } region })
            {
                var prefix = depth - NodeWeight(node, profile);
                if (!prefixes.TryGetValue(region, out var known) || prefix > known)
                    prefixes[region] = prefix;
            }

            for (var index = 0; TryGetChild(node, index, out var child); index++)
            {
                observations?.RecordDeferredRegionPrefixEdge();
                if (observesCancellation && --edgesBeforeCheckpoint == 0)
                {
                    edgesBeforeCheckpoint = CancellationCheckpointEdges;
                    FrontEndTraversalObservations.ObserveCancellation(
                        observations, FrontEndCancellationCheckpoint.EvaluatorDeferredAdmission, cancellationToken);
                }

                stack.Push((child, depth + TransitionWeight(node, child, profile) + NodeWeight(child, profile)));
            }
        }
    }

    /// <summary>The height-table marker of a node still on the traversal path.</summary>
    private const int OnStackHeight = -1;

    /// <summary>
    /// The rejection the slot-by-slot walk reports when it reaches a SHARED argument bundle again
    /// (see <see cref="PickArgumentBundle"/>) or shared signature template: the first child, in order, that is still on the path
    /// (a cycle) or whose memoized height crosses the limit from <paramref name="pathWeight"/>.
    /// Every slot before the first one still on the path is complete, and the bundle's own height
    /// is its slots' maximum, so one such slot exists.
    /// </summary>
    private static AstStructuralRejection RejectWithinGroupingNode(
        object groupingNode,
        Dictionary<object, int> heights,
        int pathWeight,
        int maxDepth,
        Frame[] frames,
        int frameCount,
        FrontEndTraversalObservations? observations,
        FrontEndCancellationCheckpoint checkpoint,
        bool locatePropertyImports,
        CancellationToken cancellationToken)
    {
        // A grouping node (an argument bundle, a shared signature template) is weightless, so its
        // children are judged from the same path weight; a nested grouping child (a composed
        // signature's shared tail) replays its own children in order.
        for (var index = 0; TryGetChild(groupingNode, index, out var slot); index++)
        {
            if (cancellationToken.CanBeCanceled && index % CancellationCheckpointEdges == 0)
                FrontEndTraversalObservations.ObserveCancellation(observations, checkpoint, cancellationToken);
            var slotHeight = heights[slot];
            var onPath = slotHeight == OnStackHeight;
            if (!onPath && pathWeight + slotHeight <= maxDepth)
                continue;

            // The first offending child; a nested grouping node holds the offending slot itself.
            if (slot is OutputBundle or ImplicitSignatureTemplate)
                return RejectWithinGroupingNode(slot, heights, pathWeight, maxDepth, frames, frameCount, observations, checkpoint,
                    locatePropertyImports, cancellationToken);
            return new AstStructuralRejection(
                onPath ? AstStructuralViolation.CycleDetected : AstStructuralViolation.DepthExceeded,
                SpanOf(slot, frames, frameCount, locatePropertyImports, cancellationToken));
        }

        throw new InvalidOperationException(
            "AstStructuralPreflight invariant violation: a shared grouping node was rejected, but none of its children is.");
    }

    /// <summary>
    /// Base structural-depth cost of one node under the gate's consumer profile. On the
    /// evaluator gates the internal sequence-join nodes are zero-weight because their
    /// same-kind spines are iterative; <see cref="TransitionWeight"/> separately charges
    /// the traversed edges that re-enter recursive evaluation. The machine-evaluated
    /// unary/binary/comparison-chain/index/list nodes still cost one unit each so that the small-framed
    /// recursive consumers around evaluation — validation walk, planner analysis, pattern
    /// binding — stay bounded too. A dot-call link costs THREE units because each link's
    /// resolution machinery consumes several large frames. Everything else is one level;
    /// the fully-recursive front-end profile has no transition charges and counts every
    /// node as one level (apart from the established absorbed wrapper weights below).
    /// </summary>
    private static int NodeWeight(object node, AstConsumerProfile profile)
    {
        // A Capture node stands for what was previously a Block wrapper PLUS its
        // transparent wrapper Algorithm — two nodes costing two units on every
        // profile — and its recursive consumers still spend comparable frames per
        // written paren level, so it keeps that two-unit cost everywhere. A Call
        // node likewise absorbs its former transparent Args wrapper Algorithm
        // (two units everywhere), and an args-bearing DotCall absorbs the same
        // wrapper unit on top of its own link cost. This preserves every
        // measured per-shape stack capacity unchanged, while the recursive
        // consumers now spend the same or fewer frames per level (no wrapper is
        // constructed or wired at runtime).
        // A call's argument bundle is a grouping node of the walk only (PickArgumentBundle): it
        // stands for no frame of any consumer, so it contributes no depth on any profile.
        if (node is OutputBundle or ImplicitSignatureTemplate)
            return 0;

        if (node is Expr.Capture or Expr.Call)
            return 2;

        if (node is Expr.DotCall argsBearingDotCall && argsBearingDotCall.Args is not null)
            return profile == AstConsumerProfile.EvaluatorIterativeJoinSpines ? 4 : 2;

        if (profile != AstConsumerProfile.EvaluatorIterativeJoinSpines)
            return 1;

        return node switch
        {
            Expr.SequenceConstruct or Expr.SequenceSpread => 0,
            Expr.DotCall => 3,
            _ => 1,
        };
    }

    /// <summary>
    /// Additional cost of traversing one parent-to-child edge under the evaluator
    /// profile. Re-entry belongs to the edge the evaluator actually follows, not to every
    /// path through the parent node: attaching it to the node would make a long iterative
    /// binary/list/join spine pay for shallow composite siblings that execute sequentially
    /// and never remain on the CLR stack together.
    /// </summary>
    private static int TransitionWeight(object parent, object child, AstConsumerProfile profile)
    {
        if (profile != AstConsumerProfile.EvaluatorIterativeJoinSpines
            || parent is not Expr parentExpr
            || child is not Expr childExpr)
        {
            return 0;
        }

        // A spine node already contributes its ordinary one-unit node cost. Seven more
        // units on the delegated edge make that traversed spine layer cost eight in total,
        // preserving the calibrated re-entry bound without penalizing sibling paths.
        // The spine kinds are the evaluator's ONE classification (Evaluator.IsExpressionSpineNode),
        // the machine this weight is calibrated against. Only the operand positions that machine
        // actually drives are inspected: a Binary's SECOND operand, an Index's selector slots, a
        // Comparison's link operands, and a list's later elements are siblings on separate paths,
        // which the preflight judges independently, so a wide-but-shallow expression such as
        // `1 + f(2) + g(3)` pays nothing along its long spine path.
        if (Evaluator.IsExpressionSpineNode(parentExpr)
            && !Evaluator.IsExpressionSpineNode(childExpr)
            && HasRecursiveChildren(childExpr))
        {
            return SpineReentryWeight - 1;
        }

        // Spread -> construct is the recursively evaluated ALTERNATION link between the
        // two iterative join helpers. A construct can then make a separate hand-off to a
        // non-join composite below; those are distinct nested CLR transitions and each
        // belongs to its own traversed edge.
        if (parentExpr is Expr.SequenceSpread && childExpr is Expr.SequenceConstruct)
            return JoinReentryWeight;

        if (IsJoinNode(parentExpr)
            && !IsJoinNode(childExpr)
            && HasRecursiveChildren(childExpr))
        {
            return JoinReentryWeight;
        }

        return 0;
    }

    /// <summary>
    /// Cost of ONE re-entry into the iterative expression-spine machine
    /// (<c>Evaluator.EvalExpressionSpineCounted</c>). Process-isolated probes measured an
    /// index/capture alternation surviving ~60 alternations and overflowing a 1 MiB Debug
    /// stack by ~80, while the corresponding PURE spine and PURE capture chains were safe
    /// at the same ceiling; charging the delegation point admits at most 27 alternations,
    /// a >=2.2x margin. Deliberately the same order as
    /// <see cref="JoinReentryWeight"/>: both are one hand-off from an iterative machine
    /// into recursive evaluation.
    /// </summary>
    private const int SpineReentryWeight = 8;

    /// <summary>
    /// Cost of ONE re-entry from the iterative join machinery into generic recursive
    /// evaluation. Two re-entry shapes share this constant: the ALTERNATION link (a spread
    /// directly over a construct) and the HAND-OFF from a join spine to a non-join
    /// composite. Process-isolated probes measured both classes overflowing a 1 MiB Debug
    /// stack between 80 and 100 re-entries, so 8 units — admitting at most 37 — keeps a
    /// >=2.1x margin in Debug and more in Release. Since the October 2026 spread-leaf fix a
    /// construct's spread leaf runs <c>EvalSequenceConstructCounted</c> -> <c>EvalCounted</c> ->
    /// <c>EvalSequenceSpreadCounted</c> -> ..., one frame shorter than the measured
    /// <c>EvalSequenceConstructCounted</c> -> <c>EvalSequenceSpreadOperandValue</c> -> <c>Eval</c>
    /// hop; the hand-off chains (<c>EvalSequenceConstructCounted</c> -> <c>Eval</c> for a
    /// construct leaf, <c>EvalSequenceSpreadCounted</c> -> <c>EvalSequenceSpreadOperandValue</c>
    /// -> the operand's evaluator — <c>Eval</c>, or <c>EvalCaptureValue</c> /
    /// <c>EvalZeroArgumentDemandOutput</c> / <c>EvalAliasSpreadOperandValue</c> for a capture,
    /// block or alias operand — for a spread operand) are unchanged.
    /// </summary>
    private const int JoinReentryWeight = 8;

    /// <summary>
    /// Classifies the two node kinds owned by the iterative join machinery.
    ///
    /// <para>Join spines are walked iteratively, so their LENGTH is genuinely free — an
    /// arbitrarily long single-kind chain stays a supported, pinned shape. What is not
    /// free is each hand-off: when a spine's leaf is a non-join composite expression, the
    /// evaluator recurses into it, and that expression may contain another join spine
    /// below, so a path can cross the boundary repeatedly. Charging the hand-off rather
    /// than the spine length is what makes the cost proportional to the frames actually
    /// consumed — measured identical for one join per level and for sixty-four.</para>
    ///
    /// <para>Leaves are excluded because they terminate the spine without recursing, which
    /// is what keeps pure chains such as <c>SequenceConstruct(prev, Num)</c> free. The leaf
    /// test is <see cref="TryGetChild"/> itself rather than a duplicated node list, so it
    /// can never drift from the traversal (and inherits its compiler-checked exhaustiveness).</para>
    ///
    /// <para>Before this charge, a host-built tree interleaving ONE zero-cost join with
    /// each weight-1 or weight-2 layer measured exactly at the 300-unit ceiling and then
    /// terminated the process, while the corresponding pure chains were safe at the very
    /// same layer counts.</para>
    /// </summary>
    private static bool IsJoinNode(Expr expr)
        => expr is Expr.SequenceConstruct or Expr.SequenceSpread;

    private static bool HasRecursiveChildren(Expr expr)
        => TryGetChild(expr, 0, out _);

    /// <summary>Maps a rejection to the evaluator's structured error protocol.</summary>
    internal static EvalError ToEvalError(AstStructuralRejection rejection, int effectiveLimit)
        => rejection.Kind switch
        {
            AstStructuralViolation.CycleDetected =>
                new EvalError.AstCycleDetected { Span = rejection.Span },
            _ => new EvalError.AstDepthLimitExceeded(effectiveLimit) { Span = rejection.Span },
        };

    /// <summary>
    /// Maps a rejection to the parser/front-end structured diagnostic protocol,
    /// citing the limit of the gate that rejected the tree (raw syntax or front-end
    /// elaboration). Parser-built trees are constructed bottom-up and cannot be
    /// cyclic, but the public detector and module-loader boundaries also accept host
    /// ASTs, so a cycle keeps its own accurate diagnostic instead of being mislabeled
    /// as a depth violation.
    /// </summary>
    /// <summary>
    /// The rejection as a parse diagnostic, positioned at the rejection's span — the
    /// crossing node's own, or its nearest positioned ancestor — otherwise at
    /// <paramref name="importSite"/> (the site, in the current document, of the module
    /// content a spanless tree belongs to; see <c>DeferredModuleRegion.ImportSite</c>), and
    /// otherwise unpositioned.
    /// </summary>
    internal static Diagnostic ToParseDiagnostic(AstStructuralRejection rejection, int limit, SourceSpan? importSite = null)
        => new(
            rejection.Kind == AstStructuralViolation.CycleDetected
                ? ParseCycleDiagnosticMessage
                : ParseDepthDiagnosticMessage(limit),
            DiagnosticSeverity.Error,
            rejection.Span ?? importSite)
        {
            Code = rejection.Kind == AstStructuralViolation.CycleDetected
                ? DiagnosticCode.AstCycleDetected
                : DiagnosticCode.AstDepthLimitExceeded,
        };

    internal const string ParseCycleDiagnosticMessage =
        "Program structure contains a reference cycle and cannot be processed safely. "
        + "KatLang ASTs may share acyclic subtrees, but no node may reach itself through its own children.";

    internal static string ParseDepthDiagnosticMessage(int limit)
        => "Program structure is too deep to process safely: the structural AST depth limit of "
            + $"{limit} nodes was exceeded. "
            + "Reduce how deeply parentheses, brackets, braces, calls, operators, and patterns nest "
            + "inside one expression, or split the program into smaller named properties.";

    private struct Frame(object node, int nodeWeight, int incomingTransitionWeight)
    {
        public readonly object Node = node;
        public readonly int NodeWeight = nodeWeight;
        public readonly int IncomingTransitionWeight = incomingTransitionWeight;
        public int NextChildIndex;
        public int MaxChildHeight;
    }

    private static SourceSpan? SpanOf(object node) => (node as Expr)?.Span;

    /// <summary>
    /// The span a rejection at <paramref name="node"/> is positioned at: the node's own, or
    /// — when it has none — the nearest enclosing span on the current root-to-node path.
    /// The one-coordinate-space rule makes this the local demand: a node inside a spliced
    /// module carries no location (the module is its locationless import view), and the
    /// nearest positioned ancestor is the load site or an expression of the current
    /// document that reaches it, never a foreign coordinate.
    /// </summary>
    private static SourceSpan? SpanOf(object node, Frame[] frames, int frameCount, bool locatePropertyImports,
        CancellationToken cancellationToken)
    {
        if (SpanOf(node) is { } own)
            return own;

        for (var index = frameCount - 1; index >= 0; index--)
        {
            if (cancellationToken.CanBeCanceled && index % CancellationCheckpointEdges == 0)
                cancellationToken.ThrowIfCancellationRequested();
            ref readonly var frame = ref frames[index];
            if (locatePropertyImports && node is Algorithm { IsModuleRoot: true }
                && TryGetChildEdge(frame.Node, frame.NextChildIndex - 1, out _, out var property)
                && property is not null && ImportSite.OfProperty(property) is { } importSite)
                return importSite;

            node = frame.Node;
            if (SpanOf(node) is { } enclosing)
                return enclosing;
        }

        return null;
    }

    /// <summary>
    /// Enumerates the recursively reachable children of one AST node by index, in a
    /// fixed deterministic order, without copying any child collection. Children are
    /// exactly the references the recursive consumers (walker, front-end passes,
    /// optimizers, evaluator) follow later. Node kinds without recursive children
    /// return <c>false</c> immediately. Expressions dispatch through the
    /// compiler-exhaustive <see cref="TryGetExprChild"/>; any other unknown node kind
    /// fails loudly instead of being silently treated as a leaf: skipping unknown
    /// children would let a future AST variant smuggle unmeasured depth past this guard.
    /// </summary>
    internal static bool TryGetChild(object node, int index, out object child)
        => TryGetChildEdge(node, index, out child, out _);

    // The property, when present, is the precise incoming edge. On refusal the active frames can
    // replay that edge without searching siblings or retaining a source span per visited node.
    private static bool TryGetChildEdge(object node, int index, out object child, out Property? property)
    {
        property = null;
        switch (node)
        {
            case Expr expr:
                return TryGetExprChild(expr, index, out child);

            // ONE case for every algorithm variant, reading the recursive collections through
            // the internal Lean-total accessors: each variant contributes exactly the
            // collections it OWNS (a builtin has none, a family its opens and branches, a user
            // algorithm its opens, properties, output, and parameter patterns, a callable alias
            // its opens, properties, and its target row as its one output) and the other
            // variants answer the empty list, so a host initializer can no longer place a deep
            // value on a variant whose consumers ignore it — that state is a compile error now
            // — and nothing is enumerated twice.
            case Algorithm algorithm:
            {
                if (algorithm.Parent is { } parent)
                {
                    if (index == 0)
                    {
                        child = parent;
                        return true;
                    }

                    index--;
                }

                var opens = algorithm.Opens;
                if (index < opens.Count)
                {
                    child = opens[index];
                    return true;
                }

                index -= opens.Count;
                var properties = algorithm.Properties;
                if (index < properties.Count)
                {
                    property = properties[index];
                    child = property.Value;
                    return true;
                }

                index -= properties.Count;
                var output = algorithm.Output;
                if (index < output.Count)
                {
                    child = output[index];
                    return true;
                }

                index -= output.Count;
                var branches = algorithm.Branches;
                // Avoid `Count * 2`: IReadOnlyList is caller-supplied, and even a
                // virtual collection reporting a huge legal Count must not overflow
                // the child-index arithmetic. The interleaved order stays exactly
                // Pattern(0), Body(0), Pattern(1), Body(1), ... .
                if (index / 2 < branches.Count)
                {
                    var branch = branches[index / 2];
                    child = index % 2 == 0 ? branch.Pattern : branch.Body;
                    return true;
                }

                // Reaching here proves index >= 2 * Count, so the two subtractions
                // are individually non-negative and cannot overflow.
                index -= branches.Count;
                index -= branches.Count;
                var parameterPatterns = algorithm.ParameterPatterns;
                // A shared implicit-signature template (FE-3) is ONE weightless grouping child, like
                // an argument bundle: K owners sharing an L-wide template walk its patterns once,
                // not L edges each.
                if (parameterPatterns is ImplicitSignatureTemplate signatureTemplate)
                {
                    if (index == 0)
                    {
                        child = signatureTemplate;
                        return true;
                    }

                    child = null!;
                    return false;
                }

                if (index < parameterPatterns.Count)
                {
                    child = parameterPatterns[index];
                    return true;
                }

                child = null!;
                return false;
            }

            // A call or dot-call argument bundle (see PickArgumentBundle): its slots.
            case OutputBundle arguments:
                if (index == arguments.Head.Count && arguments.Tail is { } argumentTail)
                {
                    child = argumentTail;
                    return true;
                }
                return PickFromList(index, arguments.Head, out child);

            // A shared implicit-signature template (FE-3; see the algorithm case): its owner-local
            // head patterns, then its flat shared tail as ONE further grouping child.
            case ImplicitSignatureTemplate signatureTemplate:
            {
                var head = signatureTemplate.Head;
                if (index < head.Count)
                {
                    child = head[index];
                    return true;
                }

                if (index == head.Count && signatureTemplate.Tail is { } tail)
                {
                    child = tail;
                    return true;
                }

                child = null!;
                return false;
            }

            case Pattern.SequenceValue sequenceValue:
                return PickFromList(index, sequenceValue.Items, out child);
            case Pattern.ListValue listValue:
                return PickFromList(index, listValue.Items, out child);
            case Pattern.Bind or Pattern.LitInt or Pattern.LitString or Pattern.LitBool:
                child = null!;
                return false;

            case SequenceValueParameterPattern sequencePattern:
                return PickFromList(index, sequencePattern.Items, out child);
            case ListValueParameterPattern listPattern:
                return PickFromList(index, listPattern.Items, out child);
            case UnpackingParameterPattern unpackingPattern:
                return PickFromList(index, unpackingPattern.Items, out child);
            case CaptureParameterPattern:
                child = null!;
                return false;

            case ScopeCtx scope:
            {
                if (scope.Parent is { } parent)
                {
                    if (index == 0)
                    {
                        child = parent;
                        return true;
                    }

                    index--;
                }

                var opens = scope.Opens;
                if (index < opens.Count)
                {
                    child = opens[index];
                    return true;
                }

                index -= opens.Count;
                var properties = scope.Properties;
                if (index < properties.Count)
                {
                    property = properties[index];
                    child = property.Value;
                    return true;
                }

                child = null!;
                return false;
            }

            default:
                throw new InvalidOperationException(
                    $"AstStructuralPreflight does not know the AST node kind '{node.GetType()}'. "
                    + "Every recursively reachable node kind must enumerate its children here "
                    + "before trees containing it can be accepted safely.");
        }
    }

    /// <summary>
    /// The expression half of <see cref="TryGetChild"/>: compiler-exhaustive over the
    /// closed <see cref="Expr"/> hierarchy, so a new variant cannot be accepted by the
    /// preflight until its children are enumerated here.
    /// </summary>
    internal static bool TryGetExprChild(Expr node, int index, out object child)
        => node switch
        {
            Expr.Unary unary => PickOne(index, unary.Operand, out child),
            Expr.Binary binary => PickTwo(index, binary.Left, binary.Right, out child),
            Expr.Comparison comparison => PickComparisonChild(index, comparison, out child),
            Expr.Index indexExpr => PickIndexChild(index, indexExpr, out child),
            Expr.SequenceConstruct sequenceConstruct => PickTwo(index, sequenceConstruct.Left, sequenceConstruct.Right, out child),
            Expr.SequenceSpread spread => PickOne(index, spread.Operand, out child),
            Expr.Grace grace => PickOne(index, grace.Inner, out child),
            Expr.AlgorithmExpr block => PickOne(index, block.Algorithm, out child),
            Expr.Capture capture => PickFromList(index, capture.Body, out child),
            Expr.Call call => PickCallChild(index, call, out child),
            Expr.DotCall dotCall => PickDotCallChild(index, dotCall, out child),
            Expr.ListLiteral listLiteral => PickFromList(index, listLiteral.Items, out child),
            Expr.Param or Expr.Num or Expr.StringLiteral or Expr.BoolLiteral or Expr.EmptySequence
                or Expr.Resolve or Expr.NativeCall => PickNone(out child),
        };

    /// <summary>The first operand, then each link's operand in chain order.</summary>
    /// <summary>
    /// A selection's children: the receiver (child 0), then every selector slot directly
    /// (children 1..n) — never a weightless grouping child, so the transition weight sees the
    /// selection as each selector edge's parent (an ordinary selector is a machine child of the
    /// selection frame; a spread slot is evaluated during supply formation, a re-entry).
    /// </summary>
    private static bool PickIndexChild(int index, Expr.Index selection, out object child)
    {
        if (index == 0)
        {
            child = selection.Target;
            return true;
        }

        var selectors = selection.Selectors;
        if (index - 1 < selectors.Count)
        {
            child = selectors[index - 1];
            return true;
        }

        child = null!;
        return false;
    }

    private static bool PickComparisonChild(int index, Expr.Comparison comparison, out object child)
    {
        if (index == 0)
        {
            child = comparison.First;
            return true;
        }

        var links = comparison.Links;
        if (index - 1 < links.Count)
        {
            child = links[index - 1].Operand;
            return true;
        }

        child = null!;
        return false;
    }

    private static bool PickCallChild(int index, Expr.Call call, out object child)
    {
        if (index == 0)
        {
            child = call.Function;
            return true;
        }

        return PickArgumentBundle(index - 1, call.Args, out child);
    }

    /// <summary>
    /// A call's argument bundle is ONE child — a weightless grouping node whose children are its
    /// slots — rather than one child per slot: implicit lifting shares one synthesized bundle
    /// between every lifted reference to a callee in a rewrite region (FE-2), so a walk that
    /// memoizes nodes visits the shared bundle once, not once per call edge. An empty bundle adds
    /// no child.
    /// </summary>
    private static bool PickArgumentBundle(int index, OutputBundle arguments, out object child)
    {
        if (index == 0 && arguments.Count > 0)
        {
            child = arguments;
            return true;
        }

        return PickNone(out child);
    }

    private static bool PickDotCallChild(int index, Expr.DotCall dotCall, out object child)
    {
        if (index == 0)
        {
            child = dotCall.Target;
            return true;
        }

        index--;
        // The elaborated lexical-fallback identity is an Expr child
        // (Resolve/Param leaf for parser/front-end trees, but a
        // host-built tree could place anything here), so it is
        // enumerated for the same cycle/depth safety as every other
        // reference the recursive consumers follow.
        if (dotCall.LexicalFallback is { } lexicalFallback)
        {
            if (index == 0)
            {
                child = lexicalFallback;
                return true;
            }

            index--;
        }

        if (dotCall.Args is { } dotArgs)
            return PickArgumentBundle(index, dotArgs, out child);

        return PickNone(out child);
    }

    private static bool PickNone(out object child)
    {
        child = null!;
        return false;
    }

    private static bool PickOne(int index, object only, out object child)
    {
        if (index == 0)
        {
            child = only;
            return true;
        }

        child = null!;
        return false;
    }

    private static bool PickTwo(int index, object first, object second, out object child)
    {
        switch (index)
        {
            case 0:
                child = first;
                return true;
            case 1:
                child = second;
                return true;
            default:
                child = null!;
                return false;
        }
    }

    private static bool PickFromList<T>(int index, IReadOnlyList<T> items, out object child)
        where T : class
    {
        if (index < items.Count)
        {
            child = items[index];
            return true;
        }

        child = null!;
        return false;
    }
}
