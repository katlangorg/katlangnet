namespace KatLang;

/// <summary>
/// Deterministic, run-scoped resource limits for KatLang evaluation.
///
/// <para>The limits are independent and deliberately not collapsed into one number:</para>
/// <list type="bullet">
///   <item><b>Depth</b> (<see cref="MaxDepth"/>) bounds how many dynamic algorithm
///   invocations — user calls, zero-argument property accesses, callback and pattern
///   invocations — may be active at once. Its purpose is host-stack safety. A LOOP STEP
///   invocation (`while`/`repeat`) is deliberately NOT one of them: an iteration
///   repeats work without nesting, so it charges a step and never depth. Recursion
///   routed through loop steps (a step whose body starts a loop over itself) therefore
///   nests host frames the depth budget does not see; it is bounded by the evaluator's
///   host-stack backstop, which every loop passes before its first round and which reports
///   the structured <see cref="EvalError.EvaluationStackExhausted"/> rather than overflowing,
///   and by the loop-nesting limit below.</item>
///   <item><b>Loop nesting</b> (<see cref="MaxLoopNesting"/>) bounds how many
///   <c>while</c>/<c>repeat</c> loops may be running at once: each loop that has started
///   running and has yet to finish counts once, however many rounds it runs and including
///   while it waits for another calculation. Its purpose is bounding the state retained by
///   loops nested through their own steps, which <see cref="MaxDepth"/> does not see and
///   which a run on the asynchronous twin path (see <see cref="MaxDepth"/>) continues on
///   fresh stacks, where no host stack ends it.</item>
///   <item><b>Structural AST depth</b> (<see cref="MaxAstDepth"/>) bounds how deeply
///   the program tree ITSELF is nested, judged by a non-recursive preflight before any
///   recursive validator, optimizer, or evaluator sees the tree. Its purpose is
///   host-stack safety against host-constructed (or pathologically composed) ASTs; it
///   is independent of <see cref="MaxDepth"/>, which governs runtime recursion of a
///   program whose tree is shallow.</item>
///   <item><b>Steps</b> (<see cref="MaxSteps"/>) bounds the cumulative amount of
///   semantic work one run may perform. Its purpose is stopping unbounded or
///   excessive computation such as a non-terminating loop.</item>
///   <item><b>Collections</b> (<see cref="MaxCollectionItems"/> and
///   <see cref="MaxMaterializedItems"/>) bound one persistent collection and cumulative
///   item-slot construction.</item>
///   <item><b>Language strings</b> (<see cref="MaxStringLength"/> and
///   <see cref="MaxMaterializedStringChars"/>) bound one string and cumulative UTF-16
///   units constructed.</item>
///   <item><b>Display</b> (<see cref="MaxDisplayLength"/>) strictly bounds every string
///   returned by <see cref="RunResult.ToDisplayString"/>, <see cref="RunResult.RenderDisplay"/>,
///   and the output formatters.</item>
/// </list>
///
/// <para><b>A limit may stop a run; it never redefines one.</b> Every resource-limit failure
/// (<see cref="EvalError.IsResourceLimit"/>) that evaluation actually reaches is terminal for the
/// run: nothing is evaluated after it — no later argument, callee body, random draw, or host
/// operation — and no argument the program ignores, callee that never reads a parameter, or
/// builtin verdict absorbs it. A run that completes under a limit is therefore exactly the run
/// without it: configuring a tighter limit can make a run fail earlier, but it can never change
/// the value, the random draws, or the host operations of a run that still succeeds. Limits do
/// not make evaluation eager: an argument the language does not evaluate (an unselected
/// <c>if</c> branch, a callback that is never invoked) reaches no limit.</para>
///
/// <para><b>Limits observe a run; they never choose how it runs.</b> Configuring, raising, or
/// removing a limit that a run does not reach changes nothing about that run — not its value,
/// its effects or random draws, its budget accounting, which internal evaluation strategy
/// runs, or whether it completes — and writing a limit's default value is the same as leaving
/// it unset. Every internal evaluation strategy (the generic evaluator, optimized loops, fused
/// sequence pipelines) charges every budget identically, so a limit that IS reached gives the
/// same verdict whichever strategy runs. The one stopping point that is not a semantic limit
/// is the host-stack backstop (<see cref="EvalError.EvaluationStackExhausted"/>; see
/// <see cref="MaxDepth"/>): whether it stops a run depends on the host — the thread and its
/// stack size, the build, the runtime and its JIT state, the platform, and the evaluation route
/// — but never on which limits are configured, and no depth at which it fires is promised.</para>
///
/// <para>Host cancellation and wall-clock timeouts are a third, different concept.
/// They are host policy rather than deterministic semantic budgets, and are not
/// part of this type.</para>
///
/// <para>Limits are immutable configuration. A single instance may be shared by any
/// number of concurrent runs: the mutable counters live in run-scoped evaluation
/// state, never here.</para>
/// </summary>
public sealed record EvaluationLimits
{
    /// <summary>
    /// Internal hard ceiling on dynamic evaluation depth, applied to every evaluation
    /// on every entry point regardless of configuration. <see cref="MaxDepth"/> can
    /// only request a LOWER limit; it can never raise this ceiling.
    ///
    /// <para>This is a deterministic SEMANTIC bound: a program reaches the same depth on
    /// every machine, build, and evaluation strategy, and a run that would exceed it stops
    /// with <see cref="EvalError.EvaluationDepthExceeded"/>. It is NOT a measure of
    /// host-stack capacity and does not predict where the host stack runs out. The native
    /// stack one level of depth costs depends on the shape of the recursion (a plain call,
    /// an <c>if</c>, a collection callback, a chain of lazily demanded arguments), on the
    /// build, the runtime and its JIT state (which changes within one process as code is
    /// recompiled), the platform, the thread's stack size, and the evaluation route. On the
    /// documented minimum 1 MiB stack, many recursive shapes therefore reach the host-stack
    /// backstop described on <see cref="EvalError.EvaluationStackExhausted"/> before this
    /// ceiling; the backstop stops such a run with that structured, terminal error instead
    /// of terminating the process. KatLang promises that error kind, never a recursion
    /// depth at which it fires, and no single portable value could be both useful for real
    /// programs and stack-safe for the heaviest shape on the smallest stack.</para>
    /// </summary>
    public const int MaxSupportedDepth = 128;

    private readonly int? _maxDepth;
    private readonly long? _maxSteps;

    /// <summary>
    /// Maximum number of simultaneously active dynamic algorithm invocations, or
    /// <c>null</c> to use <see cref="MaxSupportedDepth"/>. Values above
    /// <see cref="MaxSupportedDepth"/> are clamped down to it.
    ///
    /// <para>This is RUNTIME recursion depth — how deeply a program calls into
    /// algorithms while executing — and is unrelated to how deeply the program tree
    /// itself is nested. Structural AST depth is a separate pre-evaluation safety
    /// property governed by <see cref="MaxAstDepth"/> and
    /// <see cref="MaxSupportedAstDepth"/>: a recursive program with a tiny AST is
    /// bounded here, while a host-built thousand-level expression spine is rejected by
    /// the structural preflight before evaluation begins.</para>
    ///
    /// <para><b>The host-stack backstop is separate from this limit.</b> Independently of the
    /// deterministic depth limit, evaluation checks the remaining host stack and stops a run
    /// that would exhaust it with the structured, terminal
    /// <see cref="EvalError.EvaluationStackExhausted"/>. Where that happens is a property of
    /// the host, not a language guarantee: it depends on the thread and its stack size, the
    /// build, the runtime and its JIT state (the same run on the same thread can stop early
    /// in a fresh process and complete once its code is recompiled), the platform, and the
    /// route. A run that takes the asynchronous twin path — one configured with an
    /// asynchronous <see cref="HostOperation"/> through
    /// <see cref="Evaluator.RunAsync(Expr, HostOperations, EvaluationLimits?, long?, CancellationToken)"/>
    /// or <see cref="RunOptions.HostOperations"/> on <see cref="KatLangEngine.RunAsync(string, RunOptions?)"/>,
    /// or one whose program has a clause branch that loads its modules on demand (a
    /// deferred module region) — does not stop where its invocation recursion or nested
    /// rows outgrow the current thread's stack: it continues that evaluation on a fresh
    /// thread-pool stack (a stack hop) and completes asynchronously, even when nothing else
    /// suspends, so its invocation recursion is bounded by this deterministic limit and can go
    /// DEEPER than the synchronous evaluator, which would report
    /// <see cref="EvalError.EvaluationStackExhausted"/> there. Recursion routed through loop
    /// steps is continued the same way. Each round charges one step towards <see cref="MaxSteps"/>
    /// and leaves this depth counter unchanged; the loops running at once are bounded by
    /// <see cref="MaxLoopNesting"/> instead.
    /// Synchronous helpers the twin
    /// path shares with the synchronous evaluator (alias chains, receiver and
    /// <c>open</c> navigation, non-recursive sub-evaluations) keep the backstop, so a twin run
    /// can still stop with it, possibly at a SHALLOWER depth than the synchronous evaluator
    /// where such a helper finds less stack. The backstop never depends on which limits are
    /// configured. Hosts must not assume any
    /// particular depth or ratio between routes; a program that must recurse deeply should be
    /// restructured (<c>repeat</c>, <c>while</c>, or shallower recursion) rather than rely on a
    /// measured depth. A sufficiently low <see cref="MaxDepth"/> can make the deterministic
    /// verdict occur first, but it does not replace the independent host-stack checks,
    /// including those for structural nesting.</para>
    /// </summary>
    /// <exception cref="ArgumentOutOfRangeException">The value is zero or negative.</exception>
    public int? MaxDepth
    {
        get => _maxDepth;
        init
        {
            if (value is <= 0)
            {
                throw new ArgumentOutOfRangeException(
                    nameof(MaxDepth), value, "Evaluation depth limit must be at least 1.");
            }

            _maxDepth = value;
        }
    }

    /// <summary>
    /// The loop-nesting limit applied when <see cref="MaxLoopNesting"/> is not set.
    ///
    /// <para>Unlike the other per-run ceilings, the default is lower than the hard ceiling
    /// (<see cref="MaxSupportedLoopNesting"/>): a host whose programs legitimately keep more
    /// loops running at once raises the limit explicitly, up to that ceiling. The value is far
    /// above the nesting ordinary programs reach (a loop inside a loop step is two) and leaves
    /// room for a lazy <c>reduce</c> whose every step keeps a loop waiting for the preceding
    /// accumulator.</para>
    /// </summary>
    public const int DefaultMaxLoopNesting = 1024;

    /// <summary>
    /// Internal hard ceiling on the number of simultaneously running loops, applied to every
    /// evaluation on every entry point regardless of configuration.
    /// <see cref="MaxLoopNesting"/> can request a lower limit, or a higher one up to this
    /// ceiling; nothing can raise the ceiling.
    ///
    /// <para>A deterministic SEMANTIC bound, like <see cref="MaxSupportedDepth"/>: a program
    /// keeps the same number of loops running on every machine, build and evaluation strategy.
    /// It is not a measure of memory or of host-stack capacity. Every running loop retains
    /// state, and how much depends on the program, the build and the evaluation route, so no
    /// byte bound follows from this number; on a synchronous run the host-stack backstop
    /// (<see cref="EvalError.EvaluationStackExhausted"/>) can stop a nested recursion before
    /// any setting of this limit does.</para>
    /// </summary>
    public const int MaxSupportedLoopNesting = 4096;

    private readonly int? _maxLoopNesting;

    /// <summary>
    /// Maximum number of simultaneously running <c>while</c>/<c>repeat</c> loops, or
    /// <c>null</c> to use <see cref="DefaultMaxLoopNesting"/>. Values above
    /// <see cref="MaxSupportedLoopNesting"/> are clamped down to it.
    ///
    /// <para><b>What counts.</b> A loop counts once from the moment it starts running — when
    /// its first round is about to run — until it has finished: through every round, through
    /// the calculation of its final state, and while it waits for another calculation (a
    /// nested loop, a call, a host operation, the accumulator of a lazy <c>reduce</c>). A
    /// <c>repeat</c> of zero rounds runs nothing and never counts. Loops that run one after
    /// another reuse the same allowance: a million rounds of one loop, or a million loops in
    /// sequence, need a limit of one. A run that would start one loop more than the limit
    /// allows ends with <see cref="EvalError.EvaluationLoopNestingExceeded"/>, whose
    /// <c>Limit</c> is the limit actually enforced; the refused loop runs nothing and charges
    /// nothing.</para>
    ///
    /// <para><b>Independent of the other limits.</b> A running loop charges no depth, so this
    /// limit and <see cref="MaxDepth"/> neither add to nor replace one another: lowering one
    /// leaves the other's allowance as it was. Each executed round still charges one step
    /// towards <see cref="MaxSteps"/>, which bounds the cumulative work of a run and not how
    /// much of it is in progress at once. The host-stack backstop described under
    /// <see cref="MaxDepth"/> stays separate too and can stop a synchronous run first.</para>
    /// </summary>
    /// <exception cref="ArgumentOutOfRangeException">The value is zero or negative.</exception>
    public int? MaxLoopNesting
    {
        get => _maxLoopNesting;
        init
        {
            if (value is <= 0)
            {
                throw new ArgumentOutOfRangeException(
                    nameof(MaxLoopNesting), value, "Loop nesting limit must be at least 1.");
            }

            _maxLoopNesting = value;
        }
    }

    /// <summary>
    /// Internal hard ceiling on STRUCTURAL AST depth for EVALUATION — the WEIGHTED
    /// structural depth of the longest parent-to-descendant path of the program
    /// tree (root counts as 1; counted nodes are expressions, algorithms, patterns,
    /// parameter patterns, and scope contexts). The weights are consumer-faithful,
    /// so the value is a structural depth BUDGET rather than a literal node count:
    /// on the evaluator gates a dot-call link costs THREE units (its resolution
    /// machinery consumes several stack frames per link, so ~100 links reach a
    /// 300-unit limit) and the two internal sequence-join kinds
    /// (<see cref="Expr.SequenceConstruct"/>, <see cref="Expr.SequenceSpread"/>)
    /// cost ZERO (every consumer walks their spines iteratively); every other node
    /// costs one unit, and the fully recursive front-end/semantic gates count every
    /// node as one unit. Enforced by a non-recursive
    /// preflight on every evaluator entry point that accepts a preconstructed AST,
    /// BEFORE any recursive validator, optimizer, or evaluator walks the tree.
    /// <see cref="MaxAstDepth"/> can only request a LOWER limit; nothing can raise
    /// this ceiling, because trees beyond it could otherwise terminate the process
    /// with an unhandleable <see cref="StackOverflowException"/> inside recursive
    /// consumers. This same ceiling also gates front-end ELABORATION (parameter
    /// detection, implicit-argument and exposure resolution) and semantic-model
    /// building, whose recursive passes measure in the same fat-frame class as
    /// evaluation — the tree elaboration receives and every tree it publishes, since
    /// formula lifting, bare forwarding and output spreading deepen a tree in
    /// proportion to it, so no parse result exceeds the ceiling its semantic model
    /// applies; only the small-framed walker-class consumers (post-parse
    /// validation walk, module-composition load-invariant walk) run under the larger
    /// raw-syntax gate (<c>AstStructuralPreflight.RawSyntaxMaxAstDepth</c>).
    ///
    /// <para>This bounds the shape of the program TREE and is independent of
    /// <see cref="MaxDepth"/>, which bounds runtime algorithm recursion of an
    /// already-accepted program: a deeply RECURSIVE program has a shallow AST and is
    /// governed by <see cref="MaxDepth"/>; a deeply NESTED program tree is governed
    /// by this ceiling.</para>
    ///
    /// <para><b>Safety invariant.</b> On the documented supported execution
    /// environment — a thread stack of at least 1 MiB (the CLR/Windows default) —
    /// every tree this gate accepts either evaluates normally or returns an
    /// established structured KatLang error; no accepted shape is known to overflow
    /// the process stack. That includes code compiled DURING evaluation: a conditional
    /// branch whose modules load on demand is parsed and elaborated when it is
    /// selected, on whatever stack evaluation has already used, so a compile does not
    /// start near the top of the thread and its structural gates cannot bound the stack
    /// it needs. Every recursive front-end walk therefore probes the runtime's stack
    /// reserve once per level and stops with a structured error —
    /// <see cref="KatLangErrorCode.ModuleElaborationStackExhausted"/>, or the parser's
    /// <see cref="KatLangErrorCode.NestingTooDeep"/> (a module's own text:
    /// <see cref="KatLangErrorCode.ModuleNestingTooDeep"/>) — instead of overflowing.
    /// Where such a probe stops a compile depends on the host, the build and the stack
    /// already in use, and is never promised; it can only refuse a compile that would
    /// otherwise have needed the runtime's last reserve, and a refused branch stays
    /// unpublished, so the same program compiles on a run with more stack. The
    /// evaluator side of the invariant holds because the stack-heavy pure-expression spine
    /// shapes (unary/binary operators, index selection, list literals, and the
    /// internal sequence joins) evaluate ITERATIVELY and so consume no proportional
    /// call stack; dot-call links are weighted at 3 units, which bounds an accepted
    /// chain to ~100 links, and the recursive navigations a link drives — the dot
    /// receiver navigation and the <c>open</c>-target navigation — probe the
    /// runtime's stack reserve once per link, so a chain that does not fit the stack
    /// left stops with <see cref="EvalError.EvaluationStackExhausted"/> at a point
    /// that depends on the host, the build and the stack already in use and is never
    /// promised (a maximal chain can be refused on a 1 MiB thread); nested calls
    /// stop with the structured invocation-depth/stack backstop; and the deepest
    /// remaining recursive shape — nested block/algorithm bodies at 2 counted nodes
    /// per level — was measured to survive 240 nesting levels (~481 counted nodes) on
    /// a 1 MiB Debug stack while this ceiling admits at most 150 levels (~55% of the
    /// measured capacity, and roughly half that in Release), leaving the remainder as
    /// headroom for caller frames, diagnostics, and platform/JIT variation.</para>
    ///
    /// <para><b>Value rationale.</b> 300 is anchored to the language's supported flat
    /// chain contract, not to a crash boundary: the parser admits flat operator and
    /// postfix chains up to <c>Parser.MaxExpressionChainDepth</c> = 256 (a ~258-node
    /// spine, ~260 with engine root wrapping), and the weight-one/iterative shapes
    /// must keep evaluating, with slack for front-end elaboration growth. Dot-call
    /// links are the documented exception: each costs three units and a sufficiently
    /// long otherwise-parseable chain is intentionally rejected. Deeper trees — reachable through
    /// direct host construction or multi-mechanism composed source — are rejected
    /// with the structured <see cref="EvalError.AstDepthLimitExceeded"/> instead of
    /// being consumed at machine-dependent risk. A per-node
    /// <see cref="System.Runtime.CompilerServices.RuntimeHelpers.TryEnsureSufficientExecutionStack"/>
    /// backstop was evaluated and rejected for the expression paths: the runtime's
    /// conservative reserve can reject deep programs that otherwise complete.
    /// Its size depends on the runtime and platform; no fixed fraction of the
    /// thread stack is promised.</para>
    /// </summary>
    public const int MaxSupportedAstDepth = 300;

    private readonly int? _maxAstDepth;

    /// <summary>
    /// Maximum WEIGHTED structural AST depth accepted by the pre-evaluation structural
    /// safety preflight, or <c>null</c> to use <see cref="MaxSupportedAstDepth"/>. Values
    /// above the supported maximum are clamped down to it rather than rejected, so raising
    /// the request can never weaken process safety. Lowering it lets a host constrain how
    /// deeply nested the programs it evaluates may be.
    ///
    /// <para>This limits the nesting of the program tree itself, measured as a
    /// consumer-faithful depth budget rather than a literal node count: a dot-call
    /// link costs 3 units and the internal sequence-join kinds cost 0 (see
    /// <see cref="MaxSupportedAstDepth"/> for the exact weighting and counting). It
    /// is NOT the runtime recursion limit — that is <see cref="MaxDepth"/>.</para>
    /// </summary>
    /// <exception cref="ArgumentOutOfRangeException">The value is zero or negative.</exception>
    public int? MaxAstDepth
    {
        get => _maxAstDepth;
        init
        {
            if (value is <= 0)
            {
                throw new ArgumentOutOfRangeException(
                    nameof(MaxAstDepth), value, "AST structural depth limit must be at least 1.");
            }

            _maxAstDepth = value;
        }
    }

    /// <summary>
    /// Maximum cumulative evaluation steps for one run, or <c>null</c> for no step
    /// budget (the default). One step is charged for each dynamic algorithm
    /// invocation, each loop iteration, each bulk block of 4096 expression-
    /// evaluation work checkpoints, and each bulk block of 4096 structural value-traversal
    /// units (one per inspected child position and per expanded collection completed, and one per
    /// 64 code units of string payload read, by the structural equality and hashing of
    /// <c>contains</c>, <c>distinct</c>, <c>==</c>, <c>!=</c>, repeated-parameter agreement and literal-string matching). The bulk charges bound pathological repeated
    /// evaluation of shared host-built expression subtrees and long structural comparisons
    /// while leaving small ordinary programs' accounting unchanged.
    ///
    /// <para>Steps are LOGICAL work: every internal evaluation strategy — optimized loops
    /// and fused sequence pipelines included — charges exactly the same steps at the same
    /// points as the generic evaluator, so the step count of a run, and the point at which a
    /// budget stops it, does not depend on how the run is executed. Configuring this budget
    /// therefore changes nothing about a run that does not reach it; <see cref="long.MaxValue"/>
    /// is the same as <c>null</c>.</para>
    /// </summary>
    /// <exception cref="ArgumentOutOfRangeException">The value is zero or negative.</exception>
    public long? MaxSteps
    {
        get => _maxSteps;
        init
        {
            if (value is <= 0)
            {
                throw new ArgumentOutOfRangeException(
                    nameof(MaxSteps), value, "Evaluation step limit must be at least 1.");
            }

            _maxSteps = value;
        }
    }

    /// <summary>
    /// Default limits: the always-active hard depth, collection, string, and display
    /// ceilings apply, and loop nesting is bounded by <see cref="DefaultMaxLoopNesting"/>.
    /// Step, cumulative collection, and cumulative string budgets are unconfigured.
    /// </summary>
    public static EvaluationLimits Default { get; } = new();

    /// <summary>
    /// Internal hard ceiling on the number of immediate item slots in ONE collection
    /// materialized by source evaluation, applied to every evaluation on every entry
    /// point regardless of configuration. <see cref="MaxCollectionItems"/> can only
    /// request a LOWER limit.
    ///
    /// <para>Unlike the step budget, this ceiling cannot be opt-in: a single compact
    /// expression such as <c>range(1, 10000000)</c> asks for one enormous allocation
    /// before any step or depth unit is charged, so default entry points need a finite
    /// bound to be process-safe.</para>
    ///
    /// <para>Calibrated by the process-isolated allocation probes (<c>eval-probe</c>,
    /// Windows/Release): a materialized collection costs roughly 190-200 bytes of peak
    /// working set per item, so 100,000 items is about 20 MB, and the worst measured
    /// temporary amplification (nested list construction, ~2.5x peak) still lands near
    /// 50 MB. The value is deliberately far below what this development machine
    /// survives (5,000,000 items = 916 MB): WASM and multi-tenant server embeddings have
    /// much smaller practical budgets. It leaves a 100x margin against the established
    /// <c>range(1, 10000000)</c> reproducer while staying far above the collection sizes
    /// realistic KatLang programs build.</para>
    ///
    /// <para>The same effective limit also bounds every TRANSIENT item supply evaluation forms
    /// (a call's argument supply, a selection's selector supply, a loop step's row supply, and the
    /// slot accumulators of lists and captures): an expanded supply's total size, including written
    /// prefix and suffix slots, is bounded before retaining its expansion. A supply that would hold
    /// more is refused with <see cref="EvalError.CollectionSizeLimitExceeded"/> without building
    /// the oversized expansion. Purely written supplies stay bounded by the source instead;
    /// internal sequence joins stream their leaf occurrences and bound every contribution.</para>
    ///
    /// <para>It also bounds every collection a HOST OPERATION returns, at any depth: each
    /// sequence or list node's immediate item count is admitted against the effective limit
    /// before the value is used or cached, and an oversized one ends the run with
    /// <see cref="EvalError.CollectionSizeLimitExceeded"/>. Admission is a size check, not a
    /// reservation: host-returned values never count toward <see cref="MaxMaterializedItems"/>.</para>
    /// </summary>
    public const int MaxSupportedCollectionItems = 100_000;

    private readonly int? _maxCollectionItems;
    private readonly long? _maxMaterializedItems;

    /// <summary>
    /// Maximum immediate item slots in one materialized sequence or exact list, or
    /// <c>null</c> to use <see cref="MaxSupportedCollectionItems"/>. Values above the
    /// supported maximum are clamped down to it rather than rejected, so raising the
    /// request can never weaken process safety.
    ///
    /// <para>The same effective value also bounds the HOST-ATOM PROJECTION a host REQUESTS of a
    /// run's whole output (<see cref="RunResult.Success.TryGetHostAtoms"/>,
    /// <see cref="KatLangEngine.EvaluateToAtoms"/>/<see cref="KatLangEngine.EvaluateToAtomsAsync"/>
    /// and the flat <c>Evaluator.RunFlat*</c> entry points): projecting opens
    /// every sequence and list boundary recursively, so a value built from many small
    /// collections can project into more atoms than any one of them holds. A projection
    /// past the bound is reported as <see cref="EvalError.CollectionSizeLimitExceeded"/>
    /// with <c>Requested</c> = limit + 1 (a lower bound: the projection stops counting at
    /// the limit) and no source span; the engine's forms wrap it in a context frame naming
    /// the projection. It never fails the evaluation: <see cref="KatLangEngine.Run"/> and
    /// <see cref="KatLangEngine.RunAsync"/> build no flat list, so a run whose value would
    /// flatten past the bound is still a <see cref="RunResult.Success"/> with its structured
    /// value, and only the request is refused.</para>
    /// </summary>
    /// <exception cref="ArgumentOutOfRangeException">The value is zero or negative.</exception>
    public int? MaxCollectionItems
    {
        get => _maxCollectionItems;
        init
        {
            if (value is <= 0)
            {
                throw new ArgumentOutOfRangeException(
                    nameof(MaxCollectionItems), value, "Collection size limit must be at least 1.");
            }

            _maxCollectionItems = value;
        }
    }

    /// <summary>
    /// Maximum cumulative item slots materialized across one whole run, or <c>null</c>
    /// for no cumulative budget (the default). This bounds a program that repeatedly
    /// builds individually legal collections; it counts slots CREATED, and is therefore
    /// deliberately not a live-memory measure — a run that builds and discards many
    /// small collections still pays for each one. Slots are counted LOGICALLY: an internal
    /// strategy that elides a collection the evaluation semantically creates (a fused
    /// <c>filter</c>/<c>count</c> pipeline never allocates its range or its filtered list)
    /// still charges those slots at the same point, so the budget has one meaning on every
    /// strategy and configuring it changes nothing about a run that does not reach it. A value a
    /// host operation RETURNS was constructed by the host, not the run, and is not counted (it is
    /// admitted against <see cref="MaxCollectionItems"/> instead); a collection the run builds from
    /// it is.
    /// </summary>
    /// <exception cref="ArgumentOutOfRangeException">The value is zero or negative.</exception>
    public long? MaxMaterializedItems
    {
        get => _maxMaterializedItems;
        init
        {
            if (value is <= 0)
            {
                throw new ArgumentOutOfRangeException(
                    nameof(MaxMaterializedItems), value, "Materialization limit must be at least 1.");
            }

            _maxMaterializedItems = value;
        }
    }

    /// <summary>
    /// Internal hard ceiling on the length of ONE language string value
    /// (<see cref="Result.Str"/>) created by source evaluation, in UTF-16 code units.
    /// <see cref="MaxStringLength"/> can only request a lower limit.
    ///
    /// <para>KatLang has no way to build a string from parts — <c>'a' + 'b'</c> is a type
    /// error — so a source program cannot grow a string. The producers are string literals
    /// (bounded by the source text), <c>.string</c> on a number (at most about 6,200 units), and
    /// host operations, whose returned strings (at any depth) are admitted against the effective
    /// limit before use, refused with <see cref="EvalError.StringSizeLimitExceeded"/>, and never
    /// counted toward <see cref="MaxMaterializedStringChars"/>. This ceiling therefore exists as
    /// defence in depth rather than to close a known compact-source path; its practical effect is
    /// on host-returned strings and on hand-built ASTs supplied through the public
    /// <see cref="Evaluator"/> API, where an arbitrarily long <c>Expr.StringLiteral</c> is
    /// reachable. If a concatenating operation is ever added to the language, this is the
    /// ceiling it must charge against.</para>
    /// </summary>
    public const int MaxSupportedStringLength = 1_000_000;

    /// <summary>
    /// Internal hard ceiling on the length of ONE rendered display string, in UTF-16 code
    /// units, applied to every public rendering surface.
    /// <see cref="MaxDisplayLength"/> can only request a lower limit.
    ///
    /// <para>This is the string ceiling that closes a real compact-source path. Display
    /// flattens a value recursively, so a value that is legal under every evaluation limit
    /// can still render enormously: nesting a list inside itself
    /// (<c>B = [A, A]</c>, <c>C = [B, B]</c>, ...) adds two item slots per level while
    /// DOUBLING the rendered length, so a handful of lines can ask for gigabytes of text.
    /// A maximal legal collection renders well inside this ceiling — <c>range(1, 100000)</c>
    /// is about 689,000 units — while 1,000,000 units is roughly 2 MB of UTF-16 storage,
    /// which stays affordable for WASM and multi-tenant server embeddings.</para>
    /// </summary>
    public const int MaxSupportedDisplayLength = 1_000_000;

    private readonly int? _maxStringLength;
    private readonly long? _maxMaterializedStringChars;
    private readonly int? _maxDisplayLength;

    /// <summary>
    /// Maximum UTF-16 code units in one language string value, or <c>null</c> to use
    /// <see cref="MaxSupportedStringLength"/>. Values above the supported maximum are
    /// clamped down to it.
    /// </summary>
    /// <exception cref="ArgumentOutOfRangeException">The value is negative.</exception>
    public int? MaxStringLength
    {
        get => _maxStringLength;
        init
        {
            if (value is < 0)
            {
                throw new ArgumentOutOfRangeException(
                    nameof(MaxStringLength), value, "String length limit cannot be negative.");
            }

            _maxStringLength = value;
        }
    }

    /// <summary>
    /// Maximum cumulative UTF-16 code units stored in language string values across one
    /// run, or <c>null</c> for no cumulative budget (the default). Counts units CREATED,
    /// like <see cref="MaxMaterializedItems"/>, so it is not a live-memory measure.
    /// </summary>
    /// <exception cref="ArgumentOutOfRangeException">The value is negative.</exception>
    public long? MaxMaterializedStringChars
    {
        get => _maxMaterializedStringChars;
        init
        {
            if (value is < 0)
            {
                throw new ArgumentOutOfRangeException(
                    nameof(MaxMaterializedStringChars), value, "String materialization limit cannot be negative.");
            }

            _maxMaterializedStringChars = value;
        }
    }

    /// <summary>
    /// Maximum UTF-16 code units returned by one call to
    /// <see cref="RunResult.ToDisplayString"/>, <see cref="RunResult.RenderDisplay"/>, or an
    /// output formatter (which may lower it further through
    /// <see cref="Formatting.OutputFormattingOptions.MaxDisplayLength"/>), or <c>null</c>
    /// to use <see cref="MaxSupportedDisplayLength"/>. This applies to success, parse
    /// failure, evaluation failure, no-output text, and the overflow replacement itself.
    /// Values above the supported maximum are clamped down to it. Whether a rendering
    /// exceeded the limit is reported structurally by <see cref="RunResult.RenderDisplay"/>
    /// (and the output formatters' <c>RenderDisplay</c>) through
    /// <see cref="DisplayRendering.LimitExceeded"/>; the replacement text is never the
    /// signal.
    /// </summary>
    /// <exception cref="ArgumentOutOfRangeException">The value is negative.</exception>
    public int? MaxDisplayLength
    {
        get => _maxDisplayLength;
        init
        {
            if (value is < 0)
            {
                throw new ArgumentOutOfRangeException(
                    nameof(MaxDisplayLength), value, "Display length limit cannot be negative.");
            }

            _maxDisplayLength = value;
        }
    }

    /// <summary>The depth limit actually enforced: the ceiling, or a lower configured value.</summary>
    internal int EffectiveMaxDepth
        => _maxDepth is { } depth && depth < MaxSupportedDepth ? depth : MaxSupportedDepth;

    /// <summary>
    /// The loop-nesting limit actually enforced: the default when unset, otherwise the configured
    /// value, never above the ceiling.
    /// </summary>
    internal int EffectiveMaxLoopNesting
        => _maxLoopNesting is { } loops
            ? Math.Min(loops, MaxSupportedLoopNesting)
            : DefaultMaxLoopNesting;

    /// <summary>The structural AST depth limit actually enforced: the ceiling, or a lower configured value.</summary>
    internal int EffectiveMaxAstDepth
        => _maxAstDepth is { } depth && depth < MaxSupportedAstDepth ? depth : MaxSupportedAstDepth;

    /// <summary>The step limit actually enforced, or <c>null</c> when unbudgeted.</summary>
    internal long? EffectiveMaxSteps => _maxSteps;

    /// <summary>The single-collection limit actually enforced.</summary>
    internal int EffectiveMaxCollectionItems
        => _maxCollectionItems is { } items && items < MaxSupportedCollectionItems
            ? items
            : MaxSupportedCollectionItems;

    /// <summary>The cumulative materialization limit actually enforced, or <c>null</c>.</summary>
    internal long? EffectiveMaxMaterializedItems => _maxMaterializedItems;

    /// <summary>The single-string length limit actually enforced.</summary>
    internal int EffectiveMaxStringLength
        => _maxStringLength is { } length && length < MaxSupportedStringLength
            ? length
            : MaxSupportedStringLength;

    /// <summary>The cumulative string-materialization limit actually enforced, or <c>null</c>.</summary>
    internal long? EffectiveMaxMaterializedStringChars => _maxMaterializedStringChars;

    /// <summary>The rendered-output limit actually enforced.</summary>
    internal int EffectiveMaxDisplayLength
        => _maxDisplayLength is { } length && length < MaxSupportedDisplayLength
            ? length
            : MaxSupportedDisplayLength;
}
