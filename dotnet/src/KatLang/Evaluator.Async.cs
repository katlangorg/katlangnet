using System.Numerics;
using System.Runtime.CompilerServices;
using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using KatLang.Optimizations.Loops;
using KatLang.Optimizations.Sequences;

namespace KatLang;

/// <summary>
/// Asynchronous evaluation surface and the async TWIN FAMILY of the counted evaluator.
///
/// <para><b>Architecture ("sync-delegating async twin spine").</b> The synchronous
/// evaluator in <c>Evaluator.cs</c> remains the semantic oracle. The async entry points
/// below decide ONCE per run which execution family drives evaluation:</para>
/// <list type="number">
///   <item><b>Fast path</b> — when no run component can complete asynchronously (the
///   zero-argument property cache does not implement
///   <see cref="IAsyncZeroArgPropertyResultCache"/>, no ASYNCHRONOUS
///   <see cref="HostOperation"/> is configured, and the tree carries no deferred module
///   region — every run without async host operations whose program has no clause branch
///   that loads its modules on demand), the async entry point executes the ORDINARY
///   synchronous pipeline inline on the calling thread and returns an already-completed
///   task. Behavior, budget accounting, optimizer strategy selection, stack shape, and
///   cancellation are those of the synchronous entry point, by identity — the same code
///   runs. There is no thread offloading and no artificial yielding.</item>
///   <item><b>Async twin path</b> — when a run component IS async-capable, evaluation
///   runs through the <c>*Async</c> twin methods in this file. Each twin MIRRORS its
///   synchronous counterpart's sequencing exactly (marked <c>// MIRROR OF ...</c>) and
///   must be kept in lock-step with it; the twins share every non-evaluating helper
///   (lookup, binding matchers, budget chokepoints, value construction, diagnostics)
///   with the synchronous family and re-implement only the child-evaluation sequencing
///   that must be awaitable. A genuinely asynchronous operation — the internal cache
///   seam, a public asynchronous <see cref="HostOperation"/> awaited at its wrapper-body
///   site, or the module download awaited when a selected deferred branch is materialized
///   — suspends the whole spine and resumes it on completion.</item>
/// </list>
///
/// <para><b>Twin discipline.</b> A twin may call: other <c>*Async</c> twins; shared
/// helpers verified not to evaluate expressions; and the plain synchronous
/// <see cref="Eval"/> only where the dispatched kind is a proven leaf (see
/// <see cref="EvalCountedAsync"/>'s explicitly enumerated sync-delegable leaf
/// group; the dispatch is a compiler-exhaustive switch over the closed
/// <see cref="Expr"/> hierarchy, so a new recursive variant is a build error
/// until it is given a twin case and can never silently fall through to
/// synchronous child evaluation). Twins are COUNTED-family mirrors;
/// where the synchronous code used a plain-evaluation wrapper, the twin awaits the
/// counted core and projects its value — every such wrapper in the synchronous family is
/// itself exactly that projection (for example <c>EvalAlgOutput</c> →
/// <c>EvalAlgOutputCountedCore</c> → <c>ProjectCountedValue</c>), and the plain/counted value
/// equivalence is a Lean-modelled language invariant pinned by the explorer corpus.
/// The async differential suites re-pin the equivalence empirically across the language
/// corpora.</para>
///
/// <para><b>Strategy pinning.</b> The twin path always creates its root context with
/// loop optimization and sequence-pipeline fusion DISABLED, so the twins only ever
/// mirror the generic strategies. Every strategy charges every budget identically
/// (Q-09b; see <c>CreateRootCtx</c>), so results, budget accounting and limit verdicts are
/// unchanged; only internal diagnostics observations (which honestly record the generic
/// strategy) differ. The ROUTE itself is chosen by capability — an async-capable cache, an
/// asynchronous host operation, a deferred module region — never by
/// <see cref="EvaluationLimits"/>. The optimized executors can be taught to cooperate with
/// the twin family later without any architectural change.</para>
///
/// <para><b>Cancellation.</b> Identical to the synchronous contract: the run token lives
/// on the shared <see cref="EvaluationBudget"/> and is observed at the same chokepoints
/// (which are shared code), plus once at entry and once before completion. Requested
/// cancellation escapes as <see cref="OperationCanceledException"/> carrying the supplied
/// token — surfaced through the returned task, as an async API surfaces exceptions — and
/// is never a language outcome: no <see cref="EvalError"/> a host can receive, no retained
/// binding value, no cell completion.</para>
///
/// <para><b>Host termination is carried, not thrown, between its origin and the entry point.</b>
/// A host operation's exception, a faulted host awaitable and host cancellation end the run
/// with that exception — the same object, with its dispatch information — exactly as on the
/// synchronous route. But an exception thrown through the twins crosses about twenty
/// <c>async</c> frames per KatLang call level, and each of them freezes the exception's growing
/// stack trace and restores it into the frame that awaits it: one host failure or one
/// cancellation cost time and memory QUADRATIC in the evaluation depth (727 MB at depth 120;
/// 41.9 GB at 1,000 loop-step levels; a cancelled runaway loop recursion that never returned).
/// The twin path therefore opens a boundary on the run's budget
/// (<see cref="EvaluationBudget.CarriesHostTermination"/>): inside it the exception is retained
/// once, where it arises — the host-operation sites, the budget chokepoints and the need-cell
/// entries that observe the token, a deferred region's materialization — and the run's marker
/// (<see cref="EvalError.HostTermination"/>, terminal for the run like a resource limit)
/// travels up the twins as an ordinary failed result. The entry point closes the boundary on
/// every exit and rethrows the retained exception
/// (<see cref="EvaluationBudget.RethrowHostTermination"/>). The first retained exception is the
/// run's outcome; cells and invocation plans record it exactly as they record a thrown one.
/// The twins themselves do not know the transport: it lives in the shared chokepoints and
/// helpers, so no twin differs from its synchronous counterpart because of it. The synchronous route and a run
/// prepared below these entry points keep throwing. The synchronous walks used to prepare
/// a clause family or collect <c>atoms</c> can throw cancellation locally. Their immediate
/// evaluator callers carry it from there.</para>
///
/// <para><b>Stack.</b> The synchronous family's calibrated stack behavior is untouched.
/// The twin family runs the same dynamic-depth budget and shares the same
/// <c>TryEnsureSufficientExecutionStack</c> probes, but where a twin is about to enter an
/// invocation or argument-evaluation level, a row-loop funnel, a loop that will run a round, or a
/// need cell's asynchronous computation with the host stack below the runtime's reserve (tested a small
/// fixed margin below the site, <see cref="StackHop.ChokepointMargin"/>, so it covers the
/// chokepoint helpers that run the probe), it first
/// awaits a <see cref="StackHop"/> and continues on a fresh thread-pool stack (TWIN-ONLY,
/// marked at each hop site). A twin chain that
/// would have outgrown the host stack therefore completes asynchronously; invocation recursion
/// is bounded by the deterministic depth budget, like a run that genuinely suspends before descending.
/// The probes stay after each hop (a fresh stack that is still low fails structurally),
/// and synchronous helpers the twins call (alias chases, receiver and open navigation,
/// sync-delegated leaves) keep their own backstops. A genuine suspension unwinds the
/// evaluator frames that led to the await; the awaitable and runtime decide which thread
/// and stack later run the continuation, so the stack probes remain necessary after
/// resumption too. The async structural-depth probes in the test suite characterize the
/// twin path's headroom separately.</para>
/// </summary>
public static partial class Evaluator
{
    // ── Async entry points (public) ─────────────────────────────────────────

    /// <summary>
    /// Asynchronous counterpart of <see cref="Run(Expr)"/>. See
    /// <see cref="RunAsync(Expr, EvaluationLimits?, CancellationToken)"/> for the
    /// contract.
    /// </summary>
    /// <exception cref="OperationCanceledException">A selected branch still requires materialization
    /// and the tree's source-processing token was cancelled. The exception carries that token.</exception>
    /// <exception cref="InvalidOperationException">A deferred branch of a recovery tree lacked
    /// the elaboration context needed to compile. See <see cref="ParseResult"/>.</exception>
    public static Task<EvalResult<Result>> RunAsync(Expr expr)
        => RunAsync(expr, limits: null);

    /// <summary>
    /// Asynchronous counterpart of <see cref="Run(Expr, EvaluationLimits?)"/>. See
    /// <see cref="RunAsync(Expr, EvaluationLimits?, CancellationToken)"/> for the
    /// contract.
    /// </summary>
    /// <exception cref="OperationCanceledException">A selected branch still requires materialization
    /// and the tree's source-processing token was cancelled. The exception carries that token.</exception>
    /// <exception cref="InvalidOperationException">A deferred branch of a recovery tree lacked
    /// the elaboration context needed to compile. See <see cref="ParseResult"/>.</exception>
    public static Task<EvalResult<Result>> RunAsync(Expr expr, EvaluationLimits? limits)
        => RunAsync(expr, limits, cancellationToken: default);

    /// <summary>
    /// Asynchronous counterpart of <see cref="Run(Expr, EvaluationLimits?, CancellationToken)"/>.
    ///
    /// <para>For a tree without a deferred module region, an uncancelled run produces
    /// exactly the result, diagnostics, and limit verdict of the synchronous overload, and
    /// because this overload carries no asynchronous host component, the returned task
    /// completes synchronously on the calling thread: this method never schedules
    /// evaluation onto another thread and never yields artificially — host scheduling
    /// (thread placement, offloading) remains the host's responsibility. Genuinely
    /// asynchronous host operations are configured through
    /// <see cref="RunAsync(Expr, HostOperations, EvaluationLimits?, long?, CancellationToken)"/>
    /// (or <see cref="RunOptions.HostOperations"/> at the engine level), where an
    /// incomplete host awaitable suspends and resumes the run.</para>
    ///
    /// <para>A tree carrying a deferred module region — a clause branch whose modules load
    /// only when evaluation selects it, which <see cref="Parser.ParseAsync"/> produces when
    /// <see cref="RunOptions.DownloadCode"/> is configured — is the exception to both
    /// statements: the synchronous overload rejects it with
    /// <see cref="InvalidOperationException"/> before evaluating it, and this overload runs
    /// it on the async twin path, where materializing a selected branch can await the module
    /// downloader and genuinely suspend the run. Such a run has the twin path's host-stack
    /// behavior, described under <see cref="EvaluationLimits.MaxDepth"/>.</para>
    ///
    /// <para>For a tree returned by <see cref="Parser.ParseAsync"/>, evaluate its root only when
    /// <see cref="ParseResult.HasErrors"/> is false. Compiling a deferred branch during evaluation
    /// observes the tree's <see cref="RunOptions.SourceProcessingCancellationToken"/>. Successfully
    /// compiled branches remain available after that token is cancelled.</para>
    ///
    /// <para>Cancellation follows the synchronous contract exactly — same token, same
    /// chokepoints, same completion-boundary observation — except that, as with any
    /// async API, the <see cref="OperationCanceledException"/> is delivered through the
    /// returned task (which transitions to the Canceled state) rather than thrown
    /// synchronously. The exception instance carries this token, or the tree's
    /// source-processing token at a deferred branch's selection as described above;
    /// cancellation is never converted into an <see cref="EvalError"/>.</para>
    /// </summary>
    /// <exception cref="OperationCanceledException">
    /// <paramref name="cancellationToken"/> was cancelled before or during evaluation, or the
    /// source-processing token the tree was parsed with was cancelled before or during
    /// materialization of a selected branch. The exception is delivered through the returned
    /// task and carries the cancelled token (the source-processing token when that selection
    /// observes both).
    /// </exception>
    /// <exception cref="InvalidOperationException">
    /// A deferred branch of a recovery tree lacked the elaboration context needed to compile.
    /// See <see cref="ParseResult"/>.
    /// </exception>
    public static Task<EvalResult<Result>> RunAsync(
        Expr expr, EvaluationLimits? limits, CancellationToken cancellationToken)
        => RunAsync(expr, limits, randomSeed: null, cancellationToken);

    /// <summary>
    /// Asynchronous counterpart of
    /// <see cref="Run(Expr, EvaluationLimits?, long?, CancellationToken)"/>: the same
    /// seed contract (a seeded run's stream is identical whether it evaluates through
    /// this entry point, the synchronous one, or the async twin path), with the
    /// synchronous-completion and cancellation notes of
    /// <see cref="RunAsync(Expr, EvaluationLimits?, CancellationToken)"/>.
    /// </summary>
    /// <exception cref="OperationCanceledException">
    /// <paramref name="cancellationToken"/> was cancelled before or during evaluation, or the
    /// tree's source-processing token at a deferred branch's selection (see
    /// <see cref="RunAsync(Expr, EvaluationLimits?, CancellationToken)"/>).
    /// The exception is delivered through the returned task and carries the cancelled token.
    /// </exception>
    /// <exception cref="ArgumentNullException">
    /// <paramref name="expr"/> is null. Like every exception of the asynchronous entry
    /// points, delivered through the returned task.
    /// </exception>
    /// <exception cref="InvalidOperationException">
    /// A deferred branch of a recovery tree lacked the elaboration context needed to compile.
    /// See <see cref="ParseResult"/>.
    /// </exception>
    public static async Task<EvalResult<Result>> RunAsync(
        Expr expr, EvaluationLimits? limits, long? randomSeed, CancellationToken cancellationToken)
    {
        ArgumentNullException.ThrowIfNull(expr);
        // SEC-F5: an already-cancelled token stops the run before the route decision
        // scans the host-built tree.
        cancellationToken.ThrowIfCancellationRequested();
        // The ONE deferred-region walk of this call; the cache pairing, the route rule and
        // the fast path's synchronous guard all read this answer. It observes the token in
        // blocks of edges, so a large tree is cancellable while its route is decided.
        var treeRequiresAsyncEvaluation = DecideTreeRequiresAsyncEvaluation(
            expr, hostOperations: null, observations: null, cancellationToken);
        return await RunAsync(
            expr,
            CreateRunScopedZeroArgPropertyResultCache(
                expr, hostOperations: null, observationSink: null, treeRequiresAsyncEvaluation),
            limits,
            loopDiagnostics: null,
            sequenceDiagnostics: null,
            observations: null,
            hostOperations: null,
            randomSeed,
            treeRequiresAsyncEvaluation,
            cancellationToken).ConfigureAwait(false);
    }

    /// <summary>
    /// Run evaluation with host operations ambiently in scope and an optional random seed
    /// (<c>null</c> for an unseeded run) — the asynchronous counterpart of
    /// <see cref="Run(Expr, HostOperations, EvaluationLimits?, long?, CancellationToken)"/>
    /// and the entry point that accepts ASYNCHRONOUS operations.
    ///
    /// <para>With only synchronous operations configured, and a tree that carries no
    /// deferred module region, the run keeps the synchronous fast path: the returned task
    /// completes synchronously on the calling thread, and behavior is that of the
    /// synchronous host-operation overload by identity. With at least one asynchronous
    /// operation, or a tree carrying a deferred module region (which the synchronous
    /// overload rejects; see <see cref="RunAsync(Expr, EvaluationLimits?, CancellationToken)"/>),
    /// the run executes through the async twin path. An incomplete
    /// <see cref="ValueTask{TResult}"/> returned by an operation genuinely suspends the
    /// evaluation — no thread is blocked, nothing is replayed — resuming at the same point
    /// when the operation completes. Each operation receives
    /// <paramref name="cancellationToken"/>; host exceptions and faulted awaitables
    /// propagate through the returned task unchanged (see <see cref="HostOperation"/>
    /// for the full contract). A run suspended by an incomplete host awaitable resumes with
    /// its random stream exactly where it left off: nothing is reseeded or replayed, so a
    /// seeded run produces the same KatLang random values whether or not it suspends.
    /// Host-operation results themselves are outside the seeded stream.</para>
    ///
    /// <para>Every arity of the <c>RunAsync</c> family has exactly one overload, so
    /// positional arguments — <c>null</c> literals included — always select exactly one of
    /// them: <c>RunAsync(expr, null, null, token)</c> is the four-argument limits-and-seed
    /// overload.</para>
    ///
    /// <para><b>Recursion depth on the async twin path.</b> When a deeply recursive program
    /// on the twin path outgrows the current thread's stack at an invocation or a nested row,
    /// evaluation continues on a fresh thread-pool stack instead of stopping (a stack hop):
    /// the returned task then completes asynchronously even if nothing else suspends, and
    /// invocation recursion is bounded by the deterministic <see cref="EvaluationLimits.MaxDepth"/>
    /// verdict, so it can go DEEPER than the synchronous evaluator, as a run that genuinely
    /// suspends before descending can. Recursion routed through <c>while</c>/<c>repeat</c> steps
    /// charges no depth and continues on fresh stacks. Each running loop retains heap state, and
    /// <see cref="EvaluationLimits.MaxLoopNesting"/> bounds how many run at once: one loop more
    /// ends the run with <see cref="EvalError.EvaluationLoopNestingExceeded"/>. A finite
    /// <see cref="EvaluationLimits.MaxSteps"/> bounds the rounds executed, and host cancellation
    /// can stop the run.
    /// Synchronous helpers the twin path shares with the
    /// synchronous evaluator keep the host-stack backstop — the structured
    /// <see cref="EvalError.EvaluationStackExhausted"/> — so a twin run can still stop with
    /// it, possibly at a SHALLOWER depth than the synchronous evaluator. Where the backstop
    /// fires depends on the host (thread, build, runtime and JIT state, platform), never on
    /// which limits are configured, and is not a language guarantee (see
    /// <see cref="EvaluationLimits.MaxDepth"/>).</para>
    ///
    /// <para><b>Suppressed execution-context flow.</b> A caller may start this method inside
    /// <see cref="ExecutionContext.SuppressFlow"/>. On the async twin path, a supplied computation
    /// or invocation preparation entered while flow is suppressed continues on the thread pool.
    /// Its cycle tracking follows it across awaits, so a cyclic demand still reports
    /// <see cref="EvalError.DemandCycle"/>. Host operations reached there run without the
    /// caller's ambient state even if their own awaitables complete synchronously.</para>
    /// </summary>
    /// <exception cref="ArgumentNullException">
    /// <paramref name="expr"/> is null, or <paramref name="hostOperations"/> is null — a run
    /// without host operations uses an overload that does not take them. Delivered through
    /// the returned task.
    /// </exception>
    /// <exception cref="OperationCanceledException">
    /// <paramref name="cancellationToken"/> was cancelled before or during evaluation
    /// (including while suspended in a host operation, observed when evaluation
    /// resumes), or the tree's source-processing token at a deferred branch's selection (see
    /// <see cref="RunAsync(Expr, EvaluationLimits?, CancellationToken)"/>). The exception is
    /// delivered through the returned task and carries the cancelled token.
    /// </exception>
    /// <exception cref="InvalidOperationException">
    /// A deferred branch of a recovery tree lacked the elaboration context needed to compile.
    /// See <see cref="ParseResult"/>.
    /// </exception>
    public static async Task<EvalResult<Result>> RunAsync(
        Expr expr,
        HostOperations hostOperations,
        EvaluationLimits? limits,
        long? randomSeed,
        CancellationToken cancellationToken)
    {
        ArgumentNullException.ThrowIfNull(expr);
        ArgumentNullException.ThrowIfNull(hostOperations);
        // SEC-F5: as above — after argument validation, before any tree work.
        cancellationToken.ThrowIfCancellationRequested();
        // As above: at most one deferred-region walk (none with an asynchronous operation),
        // cancellable in blocks of edges.
        var treeRequiresAsyncEvaluation = DecideTreeRequiresAsyncEvaluation(expr, hostOperations, observations: null, cancellationToken);
        return await RunAsync(
            expr,
            CreateRunScopedZeroArgPropertyResultCache(
                expr, hostOperations, observationSink: null, treeRequiresAsyncEvaluation),
            limits,
            loopDiagnostics: null,
            sequenceDiagnostics: null,
            observations: null,
            hostOperations,
            randomSeed,
            treeRequiresAsyncEvaluation,
            cancellationToken).ConfigureAwait(false);
    }

    /// <summary>
    /// Asynchronous counterpart of <see cref="RunFlat(Expr)"/>. See
    /// <see cref="RunFlatAsync(Expr, EvaluationLimits?, CancellationToken)"/> for the
    /// contract.
    /// </summary>
    /// <exception cref="OperationCanceledException">A selected branch still requires materialization
    /// and the tree's source-processing token was cancelled. The exception carries that token.</exception>
    /// <exception cref="InvalidOperationException">A deferred branch of a recovery tree lacked
    /// the elaboration context needed to compile. See <see cref="ParseResult"/>.</exception>
    public static Task<EvalResult<IReadOnlyList<Decimal128>>> RunFlatAsync(Expr expr)
        => RunFlatAsync(expr, limits: null);

    /// <summary>
    /// Asynchronous counterpart of <see cref="RunFlat(Expr, EvaluationLimits?)"/>. See
    /// <see cref="RunFlatAsync(Expr, EvaluationLimits?, CancellationToken)"/> for the
    /// contract.
    /// </summary>
    /// <exception cref="OperationCanceledException">A selected branch still requires materialization
    /// and the tree's source-processing token was cancelled. The exception carries that token.</exception>
    /// <exception cref="InvalidOperationException">A deferred branch of a recovery tree lacked
    /// the elaboration context needed to compile. See <see cref="ParseResult"/>.</exception>
    public static Task<EvalResult<IReadOnlyList<Decimal128>>> RunFlatAsync(Expr expr, EvaluationLimits? limits)
        => RunFlatAsync(expr, limits, cancellationToken: default);

    /// <summary>
    /// Asynchronous counterpart of
    /// <see cref="RunFlat(Expr, EvaluationLimits?, CancellationToken)"/>, with the same
    /// synchronous-completion and cancellation notes as
    /// <see cref="RunAsync(Expr, EvaluationLimits?, CancellationToken)"/>.
    /// </summary>
    /// <exception cref="OperationCanceledException">
    /// <paramref name="cancellationToken"/> was cancelled before or during evaluation
    /// or the bounded host projection, or the tree's source-processing token at a deferred
    /// branch's selection (see <see cref="RunAsync(Expr, EvaluationLimits?, CancellationToken)"/>).
    /// The exception is delivered through the returned task and carries the cancelled token.
    /// </exception>
    /// <exception cref="InvalidOperationException">
    /// A deferred branch of a recovery tree lacked the elaboration context needed to compile.
    /// See <see cref="ParseResult"/>.
    /// </exception>
    public static Task<EvalResult<IReadOnlyList<Decimal128>>> RunFlatAsync(
        Expr expr, EvaluationLimits? limits, CancellationToken cancellationToken)
        => RunFlatAsync(expr, limits, randomSeed: null, cancellationToken);

    /// <summary>
    /// Asynchronous counterpart of
    /// <see cref="RunFlat(Expr, EvaluationLimits?, long?, CancellationToken)"/>, with the
    /// same seed contract and the synchronous-completion and cancellation notes of
    /// <see cref="RunFlatAsync(Expr, EvaluationLimits?, CancellationToken)"/>.
    /// </summary>
    /// <exception cref="OperationCanceledException">
    /// <paramref name="cancellationToken"/> was cancelled before or during evaluation
    /// or the bounded host projection, or the tree's source-processing token at a deferred
    /// branch's selection (see <see cref="RunAsync(Expr, EvaluationLimits?, CancellationToken)"/>).
    /// The exception is delivered through the returned task and carries the cancelled token.
    /// </exception>
    /// <exception cref="InvalidOperationException">
    /// A deferred branch of a recovery tree lacked the elaboration context needed to compile.
    /// See <see cref="ParseResult"/>.
    /// </exception>
    public static async Task<EvalResult<IReadOnlyList<Decimal128>>> RunFlatAsync(
        Expr expr, EvaluationLimits? limits, long? randomSeed, CancellationToken cancellationToken)
        => ProjectFlatHostAtoms(
            await RunAsync(expr, limits, randomSeed, cancellationToken).ConfigureAwait(false),
            limits,
            cancellationToken);

    /// <summary>
    /// Asynchronous counterpart of
    /// <see cref="RunFlat(Expr, HostOperations, EvaluationLimits?, long?, CancellationToken)"/>.
    /// Incomplete host awaitables suspend evaluation. The numeric projection is bounded by
    /// the effective collection limit, and every exception is delivered through the task.
    /// </summary>
    /// <exception cref="ArgumentNullException"><paramref name="expr"/> or <paramref name="hostOperations"/> is null.</exception>
    /// <exception cref="OperationCanceledException">
    /// Evaluation or projection was cancelled through <paramref name="cancellationToken"/>, or
    /// the tree's source-processing token was cancelled at a deferred branch's selection (see
    /// <see cref="RunAsync(Expr, EvaluationLimits?, CancellationToken)"/>); the exception carries
    /// the cancelled token.
    /// </exception>
    /// <exception cref="InvalidOperationException">
    /// A deferred branch of a recovery tree lacked the elaboration context needed to compile.
    /// See <see cref="ParseResult"/>.
    /// </exception>
    public static async Task<EvalResult<IReadOnlyList<Decimal128>>> RunFlatAsync(
        Expr expr, HostOperations hostOperations, EvaluationLimits? limits, long? randomSeed, CancellationToken cancellationToken)
        => ProjectFlatHostAtoms(
            await RunAsync(expr, hostOperations, limits, randomSeed, cancellationToken).ConfigureAwait(false),
            limits,
            cancellationToken);

    // ── Async entry points (internal) ───────────────────────────────────────

    /// <summary>
    /// The ONE rule that selects the execution family for an async entry point: only a
    /// run component that can complete asynchronously justifies the async twin path.
    /// There are exactly three such components — an async-capable zero-argument property
    /// cache (the internal Phase 2 seam), a configured ASYNCHRONOUS host operation (the
    /// public Phase 3 surface, which awaits at its wrapper-body site), and a deferred
    /// module region anywhere in the tree (B2c: materializing a selected branch can await
    /// the module downloader; <see cref="DeferredModuleRegion.RequiresAsyncEvaluation"/>).
    /// Everything else — including a configuration of purely SYNCHRONOUS host operations,
    /// whose delegates complete inline by contract — takes the synchronous pipeline inline:
    /// the honest optimum, since nothing could suspend.
    ///
    /// <para>The tree component is read from <paramref name="treeRequiresAsyncEvaluation"/>
    /// when the entry already decided it for this call
    /// (<see cref="DecideTreeRequiresAsyncEvaluation"/>); otherwise the tree is walked here and
    /// the fact is written back, so the fast path's synchronous guard reuses it — one walk
    /// per run either way. The first two components are checked first and need no walk.</para>
    ///
    /// <para><b>The one route walk that takes no token.</b> The walk here is reached only by an internal
    /// caller that supplies a synchronous-only cache, no asynchronous host operation and no decided fact. Its
    /// answer is a configuration verdict: a deferred region routes the call to the twin path, whose cache-pairing
    /// guard rejects the cache even under a cancelled token (<see cref="PrepareAsyncTwinRun"/>), while its absence
    /// selects the fast path, which observes the token first. Observing the token here could only replace that
    /// rejection by a cancellation, so the walk runs to its first placeholder or to the end of the graph
    /// unobserved: at most every node and edge of the tree once, reading the host-supplied AST collections. Every public entry decides
    /// its fact with a cancellable walk before it constructs its cache
    /// (<see cref="DecideTreeRequiresAsyncEvaluation"/>), so this window is never public.</para>
    /// </summary>
    private static bool RequiresAsyncEvaluationPath(
        Expr expr,
        IZeroArgPropertyResultCache zeroArgPropertyResultCache,
        HostOperations? hostOperations,
        ref TreeRouteFact? treeRequiresAsyncEvaluation)
        => zeroArgPropertyResultCache is IAsyncZeroArgPropertyResultCache
            || hostOperations?.ContainsAsynchronousOperations == true
            // B2c: a root carrying deferred module regions — materializing a selected branch
            // awaits the module downloader, the third and only other run component that can
            // complete asynchronously.
            || (treeRequiresAsyncEvaluation ??= TreeRouteFact.Decide(expr)).RequiresAsyncEvaluation;

    /// <summary>
    /// The tree half of ONE async entry call's route: whether the tree carries a deferred module
    /// region (<see cref="TreeRouteFact.RequiresAsyncEvaluation"/>, decided by
    /// <see cref="DeferredModuleRegion.RequiresAsyncEvaluation"/>'s walk), and how many distinct nodes that
    /// walk visited (<see cref="TreeRouteFact.NodeCountHint"/>: the whole graph when the answer is
    /// <c>false</c>, fewer when the walk stopped at a placeholder). The count is a CAPACITY HINT only,
    /// for the structural preflight's table over the same graph — the fast path's preparation
    /// (<see cref="PrepareSynchronousRun"/>) and the twin path's (<see cref="PrepareAsyncTwinRun"/>) hand it
    /// to the preflight as the synchronous guard's own walk would — and decides no route, refusal or
    /// verdict. Like the answer, it lives only as long as the call (see
    /// <see cref="DecideTreeRequiresAsyncEvaluation"/>).
    /// </summary>
    internal readonly record struct TreeRouteFact(bool RequiresAsyncEvaluation, int NodeCountHint)
    {
        /// <summary>
        /// The fact one walk of <paramref name="expr"/> decides. A cancellable <paramref name="cancellationToken"/> is
        /// observed in blocks of the walk's edges (<see cref="FrontEndCancellationCheckpoint.EvaluatorRoute"/>): a
        /// cancelled walk decides no fact. Only a caller whose next step observes the same token anyway may pass one —
        /// never the route rule's own walk, which also decides the cache-pairing guard
        /// (<see cref="RequiresAsyncEvaluationPath"/>).
        /// </summary>
        internal static TreeRouteFact Decide(
            Expr expr, FrontEndTraversalObservations? observations = null, CancellationToken cancellationToken = default)
            => new(DeferredModuleRegion.RequiresAsyncEvaluationCounting(expr, out var nodeCount, tables: null, observations,
                cancellationToken), nodeCount);
    }

    /// <summary>
    /// The deferred-region routing fact of ONE async entry call, decided at most once, in the
    /// call's synchronous prefix (no host code runs and nothing is awaited before every
    /// consumer has read it, so it cannot go stale), and handed to the cache-pairing factory,
    /// the route rule, the fast path's synchronous guard and the twin path's cache-pairing guard.
    /// It is never stored on the tree, a cache, the options or any static field: routing stays
    /// answered by the tree. It also carries the deciding walk's node count to the run's
    /// structural preflight (<see cref="TreeRouteFact.NodeCountHint"/>), capacity only.
    /// <c>null</c> — no walk — when an asynchronous host operation is configured: every
    /// consumer then short-circuits on that component before it would read the fact (and a
    /// consumer handed <c>null</c> walks the tree itself, so <c>null</c> is always safe).
    /// <para>The deciding walk observes the call's <paramref name="cancellationToken"/> before its first edge and after
    /// every <see cref="AstStructuralPreflight.CancellationCheckpointEdges"/> edges
    /// (<see cref="FrontEndCancellationCheckpoint.EvaluatorRoute"/>, recorded in <paramref name="observations"/>), so an
    /// entry cancelled while it decides its route stops within one block with that token and constructs no cache. Only an
    /// entry that builds its cache from this fact passes a token (the public <c>RunAsync</c> family,
    /// <see cref="KatLangEngine.RunAsync"/> and the observed harness funnel), and there it preempts no verdict: the
    /// cache-pairing guard cannot fail for a cache paired by this fact, and both routes observe the same token before
    /// any check that could (<see cref="PrepareSynchronousRun"/>, <see cref="PrepareAsyncTwinRun"/>). An uncancelled walk
    /// decides exactly the fact it decided without a token.</para>
    /// </summary>
    internal static TreeRouteFact? DecideTreeRequiresAsyncEvaluation(
        Expr expr,
        HostOperations? hostOperations,
        FrontEndTraversalObservations? observations = null,
        CancellationToken cancellationToken = default)
        => hostOperations?.ContainsAsynchronousOperations == true
            ? null
            : TreeRouteFact.Decide(expr, observations, cancellationToken);

    /// <summary>
    /// Routing enforcement for the twin path's property seam: the twin family awaits
    /// the cache's asynchronous member at every zero-argument property access, and a
    /// synchronous-only cache cannot host that await (its callback would have to be
    /// evaluated eagerly, double-evaluating on hits). A run that selects the twin path
    /// through asynchronous host operations or a deferred module region must therefore
    /// also carry an async-capable cache; the public entry points construct one, and this
    /// guard makes the requirement fail-loud for internal callers instead of surfacing later
    /// as the twin family's mid-run ownership exception.
    /// </summary>
    private static void ThrowIfAsyncHostOperationsWithoutAsyncCapableCache(
        Expr expr,
        IZeroArgPropertyResultCache zeroArgPropertyResultCache,
        HostOperations? hostOperations,
        TreeRouteFact? treeRequiresAsyncEvaluation)
    {
        if (zeroArgPropertyResultCache is IAsyncZeroArgPropertyResultCache)
            return;

        if (hostOperations?.ContainsAsynchronousOperations == true)
        {
            throw new InvalidOperationException(
                "Asynchronous host operations require an async-capable zero-argument property result cache " +
                "for the run; use an async evaluation entry point that constructs one.");
        }

        // The call's once-decided tree fact when the route rule (or the entry) already read it;
        // null — never the case on a route that reaches this check with a synchronous cache and
        // no asynchronous host operation — walks the tree here, as before.
        if (treeRequiresAsyncEvaluation?.RequiresAsyncEvaluation ?? DeferredModuleRegion.RequiresAsyncEvaluation(expr))
        {
            throw new InvalidOperationException(
                "A program with deferred module regions (conditional branches whose module dependencies load " +
                "on demand) requires an async-capable zero-argument property result cache for the run; use an " +
                "async evaluation entry point that constructs one.");
        }
    }

    /// <summary>
    /// The ONE cache-pairing rule for constructing a run's zero-argument property
    /// result cache from its host-operation configuration and its tree: a configuration
    /// containing an ASYNCHRONOUS operation, or a tree carrying a deferred module region,
    /// routes the run through the async twin path, which awaits the property seam — so it
    /// is paired with the async-capable run-scoped cache; every other run (no host
    /// operations or purely synchronous ones, and no deferred module region) keeps the
    /// ordinary run-scoped cache and with it the synchronous fast path.
    /// Every call constructs a FRESH cache belonging to one run alone — the pairing
    /// rule never introduces sharing. An engine run's optional
    /// <paramref name="observationSink"/> is attached to whichever cache the rule selects and
    /// takes no part in the selection.
    /// <see cref="ThrowIfAsyncHostOperationsWithoutAsyncCapableCache"/> enforces the
    /// same pairing fail-loud for internal callers that supply their own cache.
    /// An entry that already decided the tree fact for this call passes it as
    /// <paramref name="treeRequiresAsyncEvaluation"/> (<see cref="DecideTreeRequiresAsyncEvaluation"/>);
    /// <c>null</c> walks the tree here, as before.
    /// </summary>
    internal static IZeroArgPropertyResultCache CreateRunScopedZeroArgPropertyResultCache(
        Expr expr,
        HostOperations? hostOperations,
        RootPropertyObservationSink? observationSink = null,
        TreeRouteFact? treeRequiresAsyncEvaluation = null)
        => hostOperations?.ContainsAsynchronousOperations == true
            // B2c: a root carrying deferred module regions runs on the twin path too, and
            // so pairs with the async-capable cache by the same rule.
            || (treeRequiresAsyncEvaluation?.RequiresAsyncEvaluation ?? DeferredModuleRegion.RequiresAsyncEvaluation(expr))
            ? new RunScopedAsyncZeroArgPropertyResultCache(observationSink)
            : new RunScopedZeroArgPropertyResultCache(observationSink, collectStatistics: false);

    /// <summary>
    /// Run-entry preparation for the ASYNC TWIN family — the twin-path counterpart of
    /// <see cref="PrepareSynchronousRun"/>, sharing the same synchronous
    /// <see cref="PrepareAdmittedRun"/> sequence (nothing in run preparation awaits).
    /// The per-family differences are exactly two and live here: the entry guard is the
    /// cache-pairing ownership check, raised BEFORE the first token observation (an
    /// internal wiring bug fails loud even under a cancelled token), and the root
    /// context pins loop optimization and sequence-pipeline fusion OFF — the twin
    /// family mirrors the generic strategies only, and limit verdicts are
    /// strategy-independent by the budget architecture (see <c>CreateRootCtx</c>), so
    /// this is an internal execution-strategy selection, never a semantic one.
    /// <paramref name="treeRequiresAsyncEvaluation"/> is the call's tree fact as the route rule
    /// left it (<see cref="RequiresAsyncEvaluationPath"/>), handed to the cache-pairing guard so
    /// it does not walk the tree again; <c>null</c> lets the guard walk it. A decided fact also
    /// sizes the structural preflight's table (<see cref="TreeRouteFact.NodeCountHint"/>, capacity
    /// only); without one — an asynchronous host operation or an async-capable cache routed the
    /// call before any walk — the preflight starts from capacity 0, as before.
    /// </summary>
    private static PreparedRun PrepareAsyncTwinRun(
        Expr expr,
        IZeroArgPropertyResultCache zeroArgPropertyResultCache,
        LoopOptimizationDiagnostics? loopDiagnostics,
        SequencePipelineDiagnostics? sequenceDiagnostics,
        EvaluationLimits? limits,
        EvaluationObservations? observations,
        HostOperations? hostOperations,
        long? randomSeed,
        TreeRouteFact? treeRequiresAsyncEvaluation,
        CancellationToken cancellationToken)
    {
        ThrowIfAsyncHostOperationsWithoutAsyncCapableCache(expr, zeroArgPropertyResultCache, hostOperations, treeRequiresAsyncEvaluation);
        cancellationToken.ThrowIfCancellationRequested();

        return PrepareAdmittedRun(
            expr,
            zeroArgPropertyResultCache,
            enableLoopOptimization: false,
            loopDiagnostics,
            enableSequencePipelineOptimization: false,
            sequenceDiagnostics,
            limits,
            observations,
            hostOperations,
            randomSeed,
            asynchronousRun: true,
            // The twin's guard walks no tree here: the preflight sizes from the call's decided fact,
            // when a walk decided one, and from 0 otherwise.
            nodeCountHint: treeRequiresAsyncEvaluation?.NodeCountHint ?? 0,
            // The hand-over between this run's admission passes: the preflight's table storage to
            // the validation walk (no entry guard set exists on this path).
            new PreEvaluationTables(),
            cancellationToken);
    }

    /// <summary>
    /// Internal async run: routes to the synchronous pipeline (fast path) or the async
    /// twin family, per <see cref="RequiresAsyncEvaluationPath"/>. The twin path shares
    /// the internal synchronous
    /// <see cref="Run(Expr, IZeroArgPropertyResultCache, bool, LoopOptimizationDiagnostics?, bool, SequencePipelineDiagnostics?, EvaluationLimits?, EvaluationObservations?, HostOperations?, long?, TreeRouteFact?, CancellationToken)"/>
    /// overload's run preparation (through <see cref="PrepareAsyncTwinRun"/>, which pins
    /// the generic strategies — see the class doc) and differs only in its twin dispatch.
    /// <paramref name="treeRequiresAsyncEvaluation"/> is the caller's once-per-call tree fact
    /// (<see cref="DecideTreeRequiresAsyncEvaluation"/>); <c>null</c> lets the route rule
    /// decide it, still once.
    /// </summary>
    internal static async ValueTask<EvalResult<Result>> RunAsync(
        Expr expr,
        IZeroArgPropertyResultCache zeroArgPropertyResultCache,
        EvaluationLimits? limits = null,
        LoopOptimizationDiagnostics? loopDiagnostics = null,
        SequencePipelineDiagnostics? sequenceDiagnostics = null,
        EvaluationObservations? observations = null,
        HostOperations? hostOperations = null,
        long? randomSeed = null,
        TreeRouteFact? treeRequiresAsyncEvaluation = null,
        CancellationToken cancellationToken = default)
    {
        ArgumentNullException.ThrowIfNull(zeroArgPropertyResultCache);

        if (!RequiresAsyncEvaluationPath(expr, zeroArgPropertyResultCache, hostOperations, ref treeRequiresAsyncEvaluation))
        {
            // Fast path: the synchronous pipeline IS the async result. Same code, same
            // budget accounting, same optimizer eligibility as the sync entry point.
            // Synchronous host operations run here too — their delegates complete
            // inline by contract, so nothing could suspend.
            return Run(
                expr,
                zeroArgPropertyResultCache,
                enableLoopOptimization: true,
                loopDiagnostics,
                enableSequencePipelineOptimization: true,
                sequenceDiagnostics,
                limits,
                observations,
                hostOperations,
                randomSeed,
                treeRequiresAsyncEvaluation,
                cancellationToken);
        }

        // Twin path: the same shared preparation as the internal synchronous Run(...);
        // only the dispatch below is twin-specific.
        using var preparation = PrepareAsyncTwinRun(
            expr, zeroArgPropertyResultCache, loopDiagnostics, sequenceDiagnostics, limits, observations, hostOperations, randomSeed,
            treeRequiresAsyncEvaluation, cancellationToken);
        if (preparation.Error is { } preparationError)
            return preparationError;

        var ctx = preparation.Ctx;
        EvalResult<Result> result;
        // THE HOST-TERMINATION BOUNDARY of the twin path (EvaluationBudget.CarriesHostTermination):
        // inside it a host exception or cancellation is retained by the run and carried upward by
        // value; it is closed on every exit and the retained exception is rethrown here, once.
        ctx.Budget.OpenHostTerminationBoundary();
        try
        {
            if (expr is Expr.AlgorithmExpr(var alg))
            {
                result = ProjectCountedValue(await EvalRootProgramCountedAsync(alg, expr.Span, ctx).ConfigureAwait(false));
            }
            else
            {
                var countedR = await EvalCountedAsync(expr, ctx, []).ConfigureAwait(false);
                result = countedR.IsError
                    ? countedR.Error
                    : EvalResult<Result>.Ok(countedR.Value.Value);
            }

            // THE RUN RESULT IS MATERIALIZED while the run is active (issue #204): inside the
            // host-termination boundary, awaiting.
            result = await MaterializeRunOutputAsync(result, ctx).ConfigureAwait(false);
        }
        finally
        {
            ctx.Budget.CloseHostTerminationBoundary();
        }

        ctx.Budget.RethrowHostTermination();

        // The run result boundary and the completion-boundary observation, exactly as on the
        // synchronous path.
        result = ExportRunValue(result, expr, ctx);
        ctx.Budget.ObserveCancellation();
        return result;
    }

    /// <summary>Async twin of the internal <see cref="RunCounted(Expr, IZeroArgPropertyResultCache, EvaluationLimits?, HostOperations?, long?, TreeRouteFact?, CancellationToken)"/>.</summary>
    internal static async ValueTask<EvalResult<CountedResult>> RunCountedAsync(
        Expr expr,
        IZeroArgPropertyResultCache zeroArgPropertyResultCache,
        EvaluationLimits? limits = null,
        HostOperations? hostOperations = null,
        long? randomSeed = null,
        CancellationToken cancellationToken = default)
    {
        ArgumentNullException.ThrowIfNull(zeroArgPropertyResultCache);

        // Decided by the route rule (at most one walk) and reused by the fast path's guard.
        TreeRouteFact? treeRequiresAsyncEvaluation = null;
        if (!RequiresAsyncEvaluationPath(expr, zeroArgPropertyResultCache, hostOperations, ref treeRequiresAsyncEvaluation))
            return RunCounted(expr, zeroArgPropertyResultCache, limits, hostOperations, randomSeed, treeRequiresAsyncEvaluation, cancellationToken);

        // Twin path: the same shared preparation as RunCounted; only the dispatch
        // below is twin-specific.
        using var preparation = PrepareAsyncTwinRun(
            expr, zeroArgPropertyResultCache, loopDiagnostics: null, sequenceDiagnostics: null, limits, observations: null, hostOperations, randomSeed,
            treeRequiresAsyncEvaluation, cancellationToken);
        if (preparation.Error is { } preparationError)
            return preparationError;

        var ctx = preparation.Ctx;
        EvalResult<CountedResult> evaluated;
        // The twin path's host-termination boundary (see RunAsync above).
        ctx.Budget.OpenHostTerminationBoundary();
        try
        {
            evaluated = expr is Expr.AlgorithmExpr(var alg)
                ? await EvalRootProgramCountedAsync(alg, expr.Span, ctx).ConfigureAwait(false)
                : await EvalCountedAsync(expr, ctx, []).ConfigureAwait(false);
            // THE RUN RESULT IS MATERIALIZED while the run is active (issue #204).
            evaluated = await MaterializeRunOutputAsync(evaluated, ctx).ConfigureAwait(false);
        }
        finally
        {
            ctx.Budget.CloseHostTerminationBoundary();
        }

        ctx.Budget.RethrowHostTermination();
        var result = ExportRunValue(evaluated, expr, ctx);

        ctx.Budget.ObserveCancellation();
        return result;
    }

    /// <summary>
    /// Async twin of the internal <see cref="RunCountedWithTopLevelProperties"/> — the funnel
    /// <see cref="KatLangEngine.RunAsync"/> evaluates through, with the same ordered reads of
    /// <paramref name="topLevelPropertyNames"/> after a successful output and the same
    /// first-failure stop. <paramref name="treeRequiresAsyncEvaluation"/>
    /// is the caller's once-per-call tree fact (<see cref="DecideTreeRequiresAsyncEvaluation"/>);
    /// <c>null</c> lets the route rule decide it, still once.
    /// </summary>
    internal static async ValueTask<EvalResult<CountedRootProgramResult>> RunCountedWithTopLevelPropertiesAsync(
        Expr expr,
        IReadOnlyList<string> topLevelPropertyNames,
        IZeroArgPropertyResultCache zeroArgPropertyResultCache,
        EvaluationLimits? limits = null,
        HostOperations? hostOperations = null,
        long? randomSeed = null,
        TreeRouteFact? treeRequiresAsyncEvaluation = null,
        CancellationToken cancellationToken = default)
    {
        ArgumentNullException.ThrowIfNull(zeroArgPropertyResultCache);
        RequireTopLevelPropertyNames(topLevelPropertyNames);

        if (!RequiresAsyncEvaluationPath(expr, zeroArgPropertyResultCache, hostOperations, ref treeRequiresAsyncEvaluation))
        {
            return RunCountedWithTopLevelProperties(
                expr, topLevelPropertyNames, zeroArgPropertyResultCache, limits, hostOperations, randomSeed,
                treeRequiresAsyncEvaluation, cancellationToken);
        }

        // Twin path: the same shared preparation as RunCountedWithTopLevelProperties;
        // only the dispatch below is twin-specific.
        using var preparation = PrepareAsyncTwinRun(
            expr, zeroArgPropertyResultCache, loopDiagnostics: null, sequenceDiagnostics: null, limits, observations: null, hostOperations, randomSeed,
            treeRequiresAsyncEvaluation, cancellationToken);
        if (preparation.Error is { } preparationError)
            return preparationError;

        var ctx = preparation.Ctx;
        EvalResult<CountedRootProgramResult> result;
        // The twin path's host-termination boundary (see RunAsync above).
        ctx.Budget.OpenHostTerminationBoundary();
        try
        {
            if (expr is Expr.AlgorithmExpr(var alg))
            {
                result = await EvalRootProgramCountedWithTopLevelPropertiesAsync(alg, expr.Span, ctx, topLevelPropertyNames)
                    .ConfigureAwait(false);
            }
            else
            {
                var outputR = await EvalCountedAsync(expr, ctx, []).ConfigureAwait(false);
                // THE RUN RESULT IS MATERIALIZED while the run is active (issue #204).
                outputR = await MaterializeRunOutputAsync(outputR, ctx).ConfigureAwait(false);
                result = outputR.IsError
                    ? outputR.Error
                    : EvalResult<CountedRootProgramResult>.Ok(
                        new CountedRootProgramResult(outputR.Value, new CountedResult?[topLevelPropertyNames.Count]));
            }
        }
        finally
        {
            ctx.Budget.CloseHostTerminationBoundary();
        }

        ctx.Budget.RethrowHostTermination();
        result = ExportRunValue(result, expr, topLevelPropertyNames, ctx);
        ctx.Budget.ObserveCancellation();
        return result;
    }

    /// <summary>
    /// Async twin of the <see cref="RunCountedObserved"/> harness entry point: same
    /// budget hand-back so async tests can compare the OPERATIONAL counters a twin-path
    /// run actually charged against a synchronous baseline. <paramref name="rootOutputRows"/> is the
    /// same caller-made root output-row recorder seam, attached across the twin's evaluation.
    /// </summary>
    internal static async ValueTask<(EvalResult<CountedResult> Result, EvaluationBudget Budget)> RunCountedObservedAsync(
        Expr expr,
        EvaluationLimits? limits = null,
        IZeroArgPropertyResultCache? zeroArgPropertyResultCache = null,
        LoopOptimizationDiagnostics? loopDiagnostics = null,
        SequencePipelineDiagnostics? sequenceDiagnostics = null,
        EvaluationObservations? observations = null,
        HostOperations? hostOperations = null,
        long? randomSeed = null,
        RootOutputRowRecorder? rootOutputRows = null,
        CancellationToken cancellationToken = default)
    {
        // At most one deferred-region walk for this call: decided here when this entry builds
        // the cache — cancellable, and observed like the run's admission passes — otherwise by
        // the route rule; the fast path's guard reuses it either way.
        var treeRequiresAsyncEvaluation = zeroArgPropertyResultCache is null
            ? DecideTreeRequiresAsyncEvaluation(expr, hostOperations, observations?.PreEvaluationTraversal, cancellationToken)
            : null;
        var cache = zeroArgPropertyResultCache
            ?? CreateRunScopedZeroArgPropertyResultCache(
                expr, hostOperations, observationSink: null, treeRequiresAsyncEvaluation);
        if (!RequiresAsyncEvaluationPath(expr, cache, hostOperations, ref treeRequiresAsyncEvaluation))
        {
            return RunCountedObserved(
                expr,
                limits,
                enableOptimizations: true,
                cache,
                loopDiagnostics,
                sequenceDiagnostics,
                observations,
                hostOperations,
                randomSeed,
                treeRequiresAsyncEvaluation,
                rootOutputRows,
                cancellationToken: cancellationToken);
        }

        // Twin path: the same shared preparation as RunCountedObserved; only the
        // dispatch below is twin-specific.
        using var preparation = PrepareAsyncTwinRun(
            expr, cache, loopDiagnostics, sequenceDiagnostics, limits, observations, hostOperations, randomSeed,
            treeRequiresAsyncEvaluation, cancellationToken);
        if (preparation.Error is { } preparationError)
            return (preparationError, preparation.Budget);

        var ctx = preparation.Ctx;
        EvalResult<CountedResult> evaluated;
        ctx.Budget.RootOutputRows = rootOutputRows;
        // The twin path's host-termination boundary (see RunAsync above).
        ctx.Budget.OpenHostTerminationBoundary();
        try
        {
            evaluated = expr is Expr.AlgorithmExpr(var alg)
                ? await EvalRootProgramCountedAsync(alg, expr.Span, ctx).ConfigureAwait(false)
                : await EvalCountedAsync(expr, ctx, []).ConfigureAwait(false);
            // THE RUN RESULT IS MATERIALIZED while the run is active (issue #204).
            evaluated = await MaterializeRunOutputAsync(evaluated, ctx).ConfigureAwait(false);
        }
        finally
        {
            ctx.Budget.CloseHostTerminationBoundary();
            ctx.Budget.RootOutputRows = null;
        }

        ctx.Budget.RethrowHostTermination();
        var result = ExportRunValue(evaluated, expr, ctx);
        ctx.Budget.ObserveCancellation();
        return (result, ctx.Budget);
    }

    // ── Root program twins ──────────────────────────────────────────────────

    /// <summary>
    /// MIRROR OF <see cref="EvalRootProgramCounted"/> — keep in lock-step. The async plain route
    /// reads it through <see cref="ProjectCountedValue"/>, exactly as the synchronous one does.
    /// </summary>
    private static ValueTask<EvalResult<CountedResult>> EvalRootProgramCountedAsync(Algorithm alg, SourceSpan? span, EvalCtx ctx)
        => EvalWiredRootProgramCountedAsync(WireToCaller(ctx, alg), span, ctx);

    /// <summary>MIRROR OF <see cref="EvalWiredRootProgramCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalWiredRootProgramCountedAsync(Algorithm wired, SourceSpan? span, EvalCtx ctx)
    {
        if (AcceptsZeroSuppliedArguments(wired))
        {
            var result = await EvalZeroArgumentDemandOutputCountedAsync(wired, ctx, []).ConfigureAwait(false);
            if (result.IsError
                && result.Error is EvalError.MissingOutput
                && wired is Algorithm.User { Output.Count: 0 })
            {
                return new EvalError.WithContext(new ProgramEvaluationContext(), result.Error)
                {
                    Span = result.Error.Span ?? span,
                };
            }

            return result;
        }

        return await EvalRootWithMissingInputsCountedAsync(wired, span, ctx).ConfigureAwait(false);
    }

    /// <summary>MIRROR OF <see cref="EvalRootWithMissingInputsCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalRootWithMissingInputsCountedAsync(Algorithm wired, SourceSpan? span, EvalCtx ctx)
    {
        if (RootRowGate(wired, span) is { } gate)
        {
            if (gate.Row == 0)
                return gate.Refusal;

            var offered = ArmRootRowGate(gate, ctx);
            try
            {
                return await EvalAlgOutputCountedCoreAsync(wired, ctx, []).ConfigureAwait(false);
            }
            finally
            {
                DisarmRootRowGate(offered, ctx);
            }
        }

        return MissingImplicitArguments<CountedResult>(wired, WholeRootReportSpan(wired, span));
    }

    /// <summary>MIRROR OF <see cref="EvalRootProgramCountedWithTopLevelProperties"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedRootProgramResult>> EvalRootProgramCountedWithTopLevelPropertiesAsync(
        Algorithm alg,
        SourceSpan? span,
        EvalCtx ctx,
        IReadOnlyList<string> topLevelPropertyNames)
    {
        // ONE wired instance feeds the output and every property read (the property cache's owner identity).
        var wired = WireToCaller(ctx, alg);
        // The root claims the recorder on row-loop entry. Clear an unclaimed offer on every exit.
        var rootOutputRows = new RootOutputRowRecorder(wired.Output);
        EvalResult<CountedResult> outputR;
        ctx.Budget.RootOutputRows = rootOutputRows;
        try
        {
            outputR = await EvalWiredRootProgramCountedAsync(wired, span, ctx).ConfigureAwait(false);
        }
        finally
        {
            ctx.Budget.RootOutputRows = null;
        }
        if (outputR.IsError)
            return outputR.Error;

        // Read only now that the root output succeeded: counts never accompany a failure.
        var rootRowSlotCounts = rootOutputRows.TakeSlotCounts();

        // THE RUN RESULT IS MATERIALIZED (issue #204) — see the synchronous twin.
        outputR = await MaterializeRunOutputAsync(outputR, ctx).ConfigureAwait(false);
        if (outputR.IsError)
            return outputR.Error;

        // In the given order; the first failing read is the run's failure and no later name is read.
        var properties = new CountedResult?[topLevelPropertyNames.Count];
        for (var i = 0; i < properties.Length; i++)
        {
            var propertyR = await EvalTopLevelZeroArgPropertyCountedAsync(wired, topLevelPropertyNames[i], ctx, []).ConfigureAwait(false);
            if (propertyR.IsError)
                return propertyR.Error;

            if (propertyR.Value is { } read)
            {
                var wholeR = await MaterializeRunOutputAsync(EvalResult<CountedResult>.Ok(read), ctx).ConfigureAwait(false);
                if (wholeR.IsError)
                    return wholeR.Error;
                properties[i] = wholeR.Value;
            }
        }

        return EvalResult<CountedRootProgramResult>.Ok(
            new CountedRootProgramResult(outputR.Value, properties) { RootRowSlotCounts = rootRowSlotCounts });
    }

    /// <summary>MIRROR OF <see cref="EvalTopLevelZeroArgPropertyCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult?>> EvalTopLevelZeroArgPropertyCountedAsync(
        Algorithm alg,
        string name,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        var binding = LookupPropBinding(alg, name, ctx.Budget);
        if (binding is null)
            return EvalResult<CountedResult?>.Ok(null);

        // An alias binding reads its VALUE terminal (OD-E, M4★): the terminal binding's own entry, or a
        // runtime-target alias's binding cell — never an entry of its own.
        var resolvedR = await NormalizeTopLevelBindingAsync(alg, binding, ChildOf(alg, binding.Value), ctx).ConfigureAwait(false);
        if (resolvedR.IsError)
            return resolvedR.Error;
        var resolvedAlgorithm = resolvedR.Value.ResolvedAlgorithm;
        var span = binding.FirstDeclarationSpan;
        // A named top-level property read is an ordinary zero-argument value demand, so
        // the ONE law decides and shapes its report: a callable that cannot accept zero
        // supplied arguments is the property-context mismatch naming its true minimum
        // supply, and a clause family keeps its ordinary dispatch failure.
        if (resolvedAlgorithm is not Algorithm.Alias
            && ZeroArgumentValueDemandRejection(ZeroArgumentDemandShape.Property, name, span, resolvedAlgorithm) is { } rejection)
            return rejection;

        var propertyR = WithPropertyContextOnMissingOutput(
            resolvedR.Value.Binding.Name,
            span,
            resolvedAlgorithm,
            await ReadValueBindingCountedAsync(resolvedR.Value, ctx, valEnv).ConfigureAwait(false));

        return propertyR.IsError
            ? propertyR.Error
            : EvalResult<CountedResult?>.Ok(propertyR.Value);
    }

    // ── Main dispatch twin ──────────────────────────────────────────────────

    /// <summary>
    /// MIRROR OF <see cref="EvalParamCounted"/> — identical by construction. The
    /// parameter's supplied cell is demanded through the async seam
    /// (<see cref="NeedCell.DemandAsync"/>): its first VALUE demand evaluates the supplied
    /// computation once and every later read reuses that outcome (AT-MOST-ONCE ARGUMENT
    /// VALUE EVALUATION). Every other tier is a lookup with no child evaluation, read by
    /// the synchronous twin.
    /// </summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalParamCountedAsync(
        string name,
        SourceSpan? span,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        ctx = ParameterContext(name, ctx, ref valEnv);
        return LookupNeed(ctx.NeedEnv, name) is { } need
            ? DemandParameter(need, await need.DemandAsync().ConfigureAwait(FoldTrampoline.CaptureFoldContext), name, span)
            : EvalParamCounted(name, span, ctx, valEnv);
    }

    /// <summary>MIRROR OF <see cref="LookupNativeArgument"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<Result>> LookupNativeArgumentAsync(
        EvalCtx ctx,
        ValEnv valEnv,
        string name)
        => ProjectCountedValue(await EvalParamCountedAsync(name, span: null, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext));

    /// <summary>MIRROR OF <see cref="ApplyMathNativeCall"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<Result>> ApplyMathNativeCallAsync(
        string fnName,
        IReadOnlyList<string> argNames,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        var count = argNames.Count;
        var held = new MathNativeArgumentPair();
        var wide = (uint)count > MathNativeArgumentPair.Capacity ? new Decimal128[count] : null;
        for (var i = 0; i < argNames.Count; i++)
        {
            var valR = await LookupNativeArgumentAsync(ctx, valEnv, argNames[i]).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            if (valR.IsError) return valR.Error;
            // MIRROR of ApplyMathNativeCall: the ONE numeric coercion.
            var numR = ExpectInt(valR.Value);
            if (numR.IsError) return numR.Error;
            if (wide is not null) wide[i] = numR.Value;
            else ((Span<Decimal128>)held)[..count][i] = numR.Value;
        }

        return ApplyHeldMathNative(fnName, in held, wide, count, ctx.Budget.RandomSource);
    }

    /// <summary>MIRROR OF <see cref="CollectHostOperationArguments"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<IReadOnlyList<Result>>> CollectHostOperationArgumentsAsync(
        IReadOnlyList<string> argNames,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        if (argNames.Count == 0)
            return EvalResult<IReadOnlyList<Result>>.Ok([]);

        var arguments = new Result[argNames.Count];
        for (var i = 0; i < argNames.Count; i++)
        {
            var valueR = await LookupNativeArgumentAsync(ctx, valEnv, argNames[i]).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            if (valueR.IsError) return valueR.Error;
            // MIRROR — a host operation receives concrete values (issue #204).
            valueR = await MaterializeRunOutputAsync(valueR, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            if (valueR.IsError) return valueR.Error;
            // MIRROR — a call reference never reaches host code.
            if (HostArgumentBoundaryError(valueR.Value, ctx.Budget, ctx.Observations?.StructuralTraversal) is { } refused) return refused;
            arguments[i] = valueR.Value;
        }

        return EvalResult<IReadOnlyList<Result>>.Ok(SafeReadOnlyCollection.Over(arguments));
    }

    /// <summary>MIRROR OF <see cref="InvokeSynchronousHostOperation"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<Result>> InvokeSynchronousHostOperationAsync(
        HostOperation hostOperation,
        IReadOnlyList<string> argNames,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        if (hostOperation.SynchronousImplementation is not { } implementation)
        {
            throw new InvalidOperationException(
                $"Asynchronous host operation '{hostOperation.Name}' reached the synchronous evaluator; " +
                "async host configurations must route through the async evaluation path.");
        }

        if (ValidateHostOperationNativeSignature(hostOperation, argNames) is { } signatureError)
            return signatureError;

        if (TryInvokeMetaReceiver(hostOperation, argNames, ctx) is { } metaReceived)
            return metaReceived;

        var argumentsR = await CollectHostOperationArgumentsAsync(argNames, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (argumentsR.IsError) return argumentsR.Error;

        // An asynchronous twin run carries the operation's exception by value (see the helper).
        if (ctx.Budget.CarriesHostTermination)
            return InvokeSynchronousHostOperationCarryingTermination(
                hostOperation, implementation, argumentsR.Value, ctx.Budget, ctx.Observations?.StructuralTraversal);

        var value = implementation(argumentsR.Value, ctx.Budget.CancellationToken);
        return NormalizeHostOperationValue(hostOperation, value, ctx.Budget, ctx.Observations?.StructuralTraversal);
    }

    /// <summary>
    /// MIRROR OF <see cref="EvalNativeCall"/> — keep in lock-step. Only the
    /// declared-argument reads are awaited; the member computation itself is the
    /// SHARED <see cref="ApplyMathNative"/> over the SAME run stream
    /// (<c>ctx.Budget.RandomSource</c>), so neither the native member set nor the
    /// random draw order can drift between the two paths — a suspension before this
    /// point resumes with the stream where it left off, never reseeded or replayed.
    /// Asynchronous host operations never reach here — <see cref="EvalCountedAsync"/>
    /// intercepts them at their own await site.
    /// </summary>
    private static async ValueTask<EvalResult<Result>> EvalNativeCallAsync(
        string fnName,
        IReadOnlyList<string> argNames,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        if (ctx.Budget.HostOperations is { } hostOperations
            && fnName.StartsWith(HostOperations.NativeNamePrefix, StringComparison.Ordinal)
            && hostOperations.TryGetByNativeName(fnName, out var hostOperation))
        {
            return await InvokeSynchronousHostOperationAsync(hostOperation, argNames, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        }

        return await ApplyMathNativeCallAsync(fnName, argNames, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
    }

    /// <summary>
    /// MIRROR OF <see cref="EvalCounted"/> — keep in lock-step, case for case.
    /// Cases whose synchronous counterpart delegated to the PLAIN evaluator award the
    /// counted twin's value projection instead; each such case notes the substitution.
    /// </summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalCountedAsync(
        Expr expr,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        // Bulk pathological-work bound — identical charging to the synchronous dispatch heads.
        if (ctx.Budget.TryChargeExpressionNodeWork() is { } nodeWorkError)
            return nodeWorkError;

        // MIRROR OF EvalCounted's compiler-exhaustive switch expression, case for case. A
        // new Expr variant is a build error here until it is given an explicit twin case
        // or joins the proven-leaf delegation group at the end — so a recursive variant
        // can never silently bypass the async twin family by evaluating its children
        // synchronously.
        // The Param and Resolve arms read the expression's span here rather than through the sync
        // twin's `EvalParamCountedOf` / `EvalResolveCountedOf` leaf frames: those exist for the
        // SYNCHRONOUS stack envelope (a span copy per dispatch frame), whereas this state
        // machine hoists its temporaries; the positioned outcome is identical either way.
        return expr switch
        {
            Expr.Param(var name) => await EvalParamCountedAsync(name, expr.Span, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext),

            Expr.SequenceSpread => await EvalSequenceSpreadCountedAsync(expr, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext),

            Expr.SequenceConstruct => await EvalSequenceConstructCountedAsync(expr, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext),

            Expr.Unary or Expr.Binary or Expr.Comparison or Expr.Index or Expr.ListLiteral
                => await EvalExpressionSpineCountedAsync(expr, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext),

            Expr.EmptySequence(var depth) => CountValue(BuildEmptySequenceValue(depth)),

            Expr.AlgorithmExpr(var alg) => CountValue(await EvalAlgorithmExprValueAsync(expr, alg, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext)),

            Expr.Capture(var captureBody) => CountValue(WithPreferredSpanOf(
                expr, captureBody,
                await EvalCaptureValueAsync(captureBody, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext))),

            Expr.Resolve reference => await EvalResolveCountedAsync(reference, reference.Span, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext),

            Expr.DotCall dotCallExpr => WithSpanOf(expr, WithDotCallCtx(dotCallExpr, ctx,
                WithOutputSpreadNotes(dotCallExpr, await EvalDotCallCountedAsync(dotCallExpr, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext)))),

            Expr.Call(var func, var callArgs) => WithSpanOf(expr,
                await EvalCallCountedExprAsync(func, callArgs, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext)),

            // THE Phase 3 await site: an ASYNCHRONOUS host operation completes by
            // suspending the spine here. Every other native — a synchronous host
            // operation or a built-in Math member — takes the ordinary twin case
            // below, which awaits its declared-argument reads.
            Expr.NativeCall(var nativeFnName, var nativeArgNames)
                when ctx.Budget.HostOperations is { } hostOperations
                    && nativeFnName.StartsWith(HostOperations.NativeNamePrefix, StringComparison.Ordinal)
                    && hostOperations.TryGetByNativeName(nativeFnName, out var hostOperation)
                    && hostOperation.IsAsynchronous
                => await EvalAsynchronousHostOperationCountedAsync(
                    hostOperation, nativeArgNames, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext),

            // A native wrapper's declared-argument reads ARE ordinary
            // Expr.Param value reads (LookupNativeArgument), so a demanded
            // algorithm-channel binding re-enters an algorithm body — that
            // makes NativeCall a recursive variant, not a leaf, and it must
            // stay on the twin family.
            Expr.NativeCall(var nativeFnName, var nativeArgNames)
                => CountValue(await EvalNativeCallAsync(nativeFnName, nativeArgNames, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext)),

            // SYNC-DELEGABLE LEAVES — the only kinds allowed to run through
            // the synchronous evaluator on the twin path: none evaluates a
            // child expression, so delegating to the synchronous leaf core here
            // is exact — the same leaf code the synchronous counted dispatch
            // runs. The core is UNCHARGED (EvalLeafUncharged): this head already
            // charged the node's one bulk-work checkpoint, and entering the
            // plain Eval head instead charged a second one, so a leaf the
            // synchronous spine delivers through plain Eval cost one checkpoint
            // there and two here — the two strategies' step verdicts diverged at
            // scale. Grace is the illegal-in-eval catch-all (a structured
            // error, no child evaluation). Keep this classification in
            // lock-step with EvalCounted.
            Expr.Num or Expr.StringLiteral or Expr.BoolLiteral or Expr.Grace => CountValue(EvalLeafUncharged(expr, ctx)),
        };
    }

    /// <summary>
    /// MIRROR OF <see cref="EvalAlgorithmExprValue"/> — keep in lock-step. The sync
    /// helper calls the plain <c>EvalAlgOutput</c>; the twin awaits the counted core and
    /// projects its value (the plain wrapper is that projection).
    /// </summary>
    private static async ValueTask<EvalResult<Result>> EvalAlgorithmExprValueAsync(
        Expr expr,
        Algorithm alg,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        if (alg is Algorithm.Alias)
            return await EvalInlineAliasValueAsync(expr, alg, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);

        var wired = WireToCaller(ctx, alg);
        var blockSpan = PreferExpressionSpan(expr.Span, wired.Output);
        if (ZeroArgumentValueDemandRejection(ZeroArgumentDemandShape.Block, name: null, blockSpan, wired) is { } rejection)
            return rejection;
        return WithSpan(blockSpan, await EvalZeroArgumentDemandOutputAsync(wired, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
    }

    /// <summary>
    /// MIRROR OF <see cref="EvalResolveCounted"/> — keep in lock-step: the zero-argument
    /// property access is awaited on the async cache seam.
    /// </summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalResolveCountedAsync(
        Expr.Resolve reference,
        SourceSpan? span,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        var name = reference.Name;
        if (ctx.CallStack.Count == 0)
            return new EvalError.UnknownName(name) { Span = span };

        var resolvedR = await LookupLexicalForValueAsync(ctx.CallStack[0], name, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (resolvedR.IsError)
            return AtSpanIfMissing(resolvedR.Error, span);

        if (resolvedR.Value.ResolvedAlgorithm is not Algorithm.Alias
            && ZeroArgumentValueDemandRejection(ZeroArgumentDemandShape.Property, name, span, resolvedR.Value.ResolvedAlgorithm) is { } rejection)
            return WithForwardingGap(rejection, reference);

        var propertyR = WithPropertyContextOnMissingOutput(resolvedR.Value.Binding.Name, span, resolvedR.Value.ResolvedAlgorithm,
            await ReadValueBindingCountedAsync(resolvedR.Value, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
        return propertyR.IsError
            ? propertyR.Error
            : CountValue(propertyR.Value.Value);
    }

    // ── Expression-spine machine twin ───────────────────────────────────────

    /// <summary>
    /// MIRROR OF <see cref="EvalExpressionSpineCounted"/> — keep in lock-step.
    /// The machine stays ITERATIVE (one explicit frame stack, O(1) CLR stack per spine
    /// node, one async state machine for the whole spine); only its delegated non-spine
    /// children are awaited. Two mechanical differences from the synchronous text, both
    /// forced by <c>await</c>:
    /// <list type="bullet">
    ///   <item>frames are addressed by INDEX (<c>frames[top].X</c> element access)
    ///   instead of a <c>ref</c> local, because a <c>ref</c> local may not live across an
    ///   await; array element access mutates in place identically;</item>
    ///   <item>delegated children go through the counted twin and project the value the
    ///   synchronous machine obtained from plain <see cref="Eval"/> (the plain result is
    ///   that projection).</item>
    /// </list>
    /// </summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalExpressionSpineCountedAsync(
        Expr root,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        var frames = new ExpressionSpineFrame[ExpressionSpineInitialFrameCapacity];
        var frameCount = 0;
        frames[frameCount++] = new ExpressionSpineFrame(root);

        CountedResult pendingChild = default;
        var hasPendingChild = false;

        while (true)
        {
            // Bulk pathological-work bound: each frame transition contributes to the
            // same cheap bulk-work counter as the synchronous machine.
            if (ctx.Budget.TryChargeExpressionNodeWork() is { } nodeWorkError)
                return nodeWorkError;

            var top = frameCount - 1;
            EvalResult<CountedResult>? completed = null;
            Expr? requestedChild = null;

            switch (frames[top].Node)
            {
                case Expr.Unary(var unaryOp, var operand):
                    {
                        if (!hasPendingChild)
                        {
                            requestedChild = operand;
                            break;
                        }

                        hasPendingChild = false;
                        var unaryR = ApplyUnaryOperator(unaryOp, pendingChild.Value, frames[top].Node.Span);
                        completed = unaryR.IsError
                            ? unaryR.Error
                            : EvalResult<CountedResult>.Ok(new CountedResult(
                                unaryR.Value, unaryR.Value.ValueCount()));
                        break;
                    }

                case Expr.Binary(var op, var left, var right):
                    {
                        if (frames[top].Phase == 0)
                        {
                            if (!hasPendingChild)
                            {
                                requestedChild = left;
                                break;
                            }

                            hasPendingChild = false;
                            frames[top].FirstValue = pendingChild.Value;
                            // SHORT CIRCUIT: the left operand of `and` / `or` is judged before
                            // the right one is scheduled. A decided result — or the left
                            // operand's rejection — completes the frame here, and the right
                            // operand is never requested.
                            completed = CompleteBinaryAfterLeftOperand(op, left, right, pendingChild.Value, frames[top].Node.Span);
                            if (completed is not null)
                                break;

                            frames[top].Phase = 1;
                            requestedChild = right;
                            break;
                        }

                        hasPendingChild = false;
                        var binaryR = ApplyBinaryOperator(
                            op, left, right, frames[top].FirstValue!, pendingChild.Value, frames[top].Node.Span);
                        completed = binaryR.IsError
                            ? binaryR.Error
                            : EvalResult<CountedResult>.Ok(new CountedResult(
                                binaryR.Value, binaryR.Value.ValueCount()));
                        break;
                    }

                case Expr.Comparison(var first, var links):
                    {
                        if (frames[top].Phase == 0)
                        {
                            if (!hasPendingChild)
                            {
                                requestedChild = first;
                                break;
                            }

                            hasPendingChild = false;
                            frames[top].FirstValue = pendingChild.Value;
                            frames[top].Phase = 1;
                            if (links.Count == 0)
                            {
                                completed = EvalResult<CountedResult>.Ok(new CountedResult(new Result.Bool(true), 1));
                                break;
                            }

                            requestedChild = links[0].Operand;
                            break;
                        }

                        hasPendingChild = false;
                        var link = links[frames[top].Phase - 1];
                        var previousOperand = frames[top].Phase == 1 ? first : links[frames[top].Phase - 2].Operand;
                        var linkRight = pendingChild.Value;
                        if (link.Op is ComparisonOp.Eq or ComparisonOp.Ne && ctx.Budget.HasLazyLists)
                        {
                            // EQUALITY COMPARES WHOLE VALUES (issue #204): both operands are
                            // materialized, awaiting, the left one before the right one.
                            var wholeLeft = await MaterializeValue(frames[top].FirstValue!, ctx, asynchronous: true).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                            if (wholeLeft.IsError)
                            {
                                completed = wholeLeft.Error;
                                break;
                            }

                            var wholeRight = await MaterializeValue(linkRight, ctx, asynchronous: true).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                            if (wholeRight.IsError)
                            {
                                completed = wholeRight.Error;
                                break;
                            }

                            frames[top].FirstValue = wholeLeft.Value;
                            linkRight = wholeRight.Value;
                        }

                        var linkR = ApplyComparison(
                            link.Op, previousOperand, link.Operand, frames[top].FirstValue!, linkRight, frames[top].Node.Span, ctx);
                        if (linkR.IsError)
                        {
                            completed = linkR.Error;
                            break;
                        }

                        if (!linkR.Value)
                            frames[top].ComparisonFailed = true;
                        frames[top].FirstValue = linkRight;
                        frames[top].Phase++;
                        if (frames[top].Phase <= links.Count)
                        {
                            requestedChild = links[frames[top].Phase - 1].Operand;
                            break;
                        }

                        completed = EvalResult<CountedResult>.Ok(new CountedResult(new Result.Bool(!frames[top].ComparisonFailed), 1));
                        break;
                    }

                case Expr.Index selection:
                    {
                        // MIRROR of the sync Index case: the receiver once, the supply formed
                        // in written order, the supplied selectors left to right through the ONE
                        // AdvanceSelection step, then the capture.
                        if (frames[top].Phase == 0)
                        {
                            if (!hasPendingChild)
                            {
                                var retainedSlice = await WrittenCollectorSliceAsync(selection.Target, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                                if (EnterRetainedSelection(ref frames[top], retainedSlice, ctx) is { } terminal)
                                {
                                    completed = terminal;
                                    break;
                                }

                                if (frames[top].RetainedSlice is null)
                                {
                                    requestedChild = selection.Target;
                                    break;
                                }
                            }
                            else
                            {
                                hasPendingChild = false;
                                frames[top].FirstValue = pendingChild.Value;
                            }

                            frames[top].Phase = 1;
                            if (RequiresSelectorFormation(selection.Selectors, ctx))
                            {
                                var formed = await FormSelectionSupply(selection, ctx, valEnv, asynchronous: true).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                                if (formed.IsError)
                                {
                                    completed = formed.Error;
                                    break;
                                }

                                frames[top].Selection = formed.Value;
                            }
                        }

                        completed = AdvanceSelection(ref frames[top], hasPendingChild ? pendingChild.Value : null, ctx, out requestedChild, out var selectorCell, out var viewIndex);
                        hasPendingChild = false;
                        if (selectorCell is not null)
                        {
                            var demanded = await selectorCell.DemandAsync().ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                            completed = demanded.IsError
                                ? SelectorFailure(demanded.Error, frames[top])
                                : AdvanceSelection(ref frames[top], demanded.Value.Value, ctx, out requestedChild, out _, out viewIndex);
                        }

                        // MIRROR of the sync machine's step: a retained collector's ONE cell, or an argument
                        // view's (S2): the view's cells, the ONE cell at the validated position, its demand,
                        // then its acceptance.
                        if (viewIndex >= 0 && frames[top].RetainedSlice is { } retained)
                        {
                            var retainedValue = await retained[viewIndex].DemandAsync().ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                            completed = AcceptRetainedSelection(ref frames[top], retainedValue, ctx);
                        }
                        else if (viewIndex >= 0 && frames[top].FirstValue is Result.ListValue { Lazy: { } positions })
                        {
                            // A list evaluated on demand (issue #204) — see the sync machine.
                            var read = await ReadLazyPosition(positions, viewIndex, asynchronous: true).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                            completed = AcceptLazySelection(ref frames[top], read, ctx);
                        }
                        else if (viewIndex >= 0)
                        {
                            var view = (Result.CallReference)frames[top].FirstValue!;
                            var viewCells = await PrepareArgumentViewAsync(view, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                            var viewCell = ArgumentViewSelectionCell(viewCells, viewIndex, frames[top]);
                            if (viewCell.IsError)
                                completed = viewCell.Error;
                            else
                            {
                                var viewValue = await viewCell.Value.DemandAsync().ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                                completed = AcceptArgumentViewSelection(ref frames[top], viewValue, ctx);
                            }
                        }

                        break;
                    }

                case Expr.ListLiteral(var elements):
                    {
                        // LAZY COLLECTIONS (issue #204) — see the synchronous machine.
                        completed = await EvalListLiteralAsync(elements, frames[top].Node.Span, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                        break;
                    }

                default:
                    throw new InvalidOperationException(
                        $"EvalExpressionSpineCountedAsync received the non-spine node kind '{frames[top].Node.GetType()}'.");
            }

            if (requestedChild is not null)
            {
                if (IsExpressionSpineNode(requestedChild))
                {
                    if (frameCount == frames.Length)
                        Array.Resize(ref frames, frames.Length * 2);
                    frames[frameCount++] = new ExpressionSpineFrame(requestedChild);
                    continue;
                }

                // Delegated child: the synchronous machine calls plain Eval here; the
                // twin awaits the counted dispatch and projects the same value.
                var childR = await EvalCountedAsync(requestedChild, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                if (childR.IsError)
                {
                    completed = childR.Error;
                }
                else
                {
                    pendingChild = new CountedResult(childR.Value.Value, childR.Value.Value.ValueCount());
                    hasPendingChild = true;
                    continue;
                }
            }

            if (completed is not { } completedResult)
                continue;

            if (completedResult.IsError)
            {
                // Unwind exactly like the recursive returns — see the synchronous machine.
                var error = completedResult.Error;
                var decorateTopFrame = requestedChild is not null;
                while (frameCount > 0)
                {
                    if (decorateTopFrame)
                        error = DecorateSpineChildError(error, frames[frameCount - 1]);

                    decorateTopFrame = true;
                    frameCount--;
                }

                // MIRROR: a missing output escaping the spine is nested (Q-36).
                return NestMissingOutput(error);
            }

            frameCount--;
            if (frameCount == 0)
                return completedResult;

            pendingChild = completedResult.Value;
            hasPendingChild = true;
        }
    }

    // ── Algorithm output / capture twins ────────────────────────────────────

    /// <summary>MIRROR OF <see cref="EvalAlgOutputPreparedCore"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<PreparedAlgorithmOutput>> EvalAlgOutputPreparedCoreAsync(
        Algorithm alg,
        EvalCtx ctx,
        ValEnv valEnv,
        bool invoked = false)
    {
        if (alg.DeferredRegion is { } region)
        {
            var materialized = await MaterializeRequiredRegionAsync(region, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            if (materialized.IsError)
                return materialized.Error;
            // The materialized body takes the placeholder's parameter patterns and parent: Lean's
            // total withParameterPatterns and withParent, both narrowing to the owning variant.
            alg = WithParent(materialized.Value.WithParameterPatterns(alg.ParameterPatterns), alg.Parent);
        }

        if (alg is Algorithm.Builtin(var builtin))
        {
            var countedR = EvalBuiltinValueCounted(builtin);
            return countedR.IsError
                ? countedR.Error
                : EvalResult<PreparedAlgorithmOutput>.Ok(new(
                    countedR.Value,
                    CountedTopLevelValues(countedR.Value)));
        }

        if (FirstDuplicateProperty(alg, ctx.Budget) is { } duplicate)
            return new EvalError.DuplicateProperty(duplicate.Name);

        if (ConditionalValueAccessError("conditional", alg) is { } conditionalError)
            return conditionalError;

        if (alg is Algorithm.User { Output: { Count: 0 } })
            return new EvalError.MissingOutput();

        return await EvalOutputRowsPreparedAsync(alg.Output, EnterAlgorithmBody(alg, ctx, valEnv, invoked: invoked), ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
    }

    /// <summary>MIRROR OF <see cref="EvalOutputRowsPrepared"/>.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ValueTask<EvalResult<PreparedAlgorithmOutput>> EvalOutputRowsPreparedAsync(
        IReadOnlyList<Expr> rows, EvalCtx rowCtx, EvalCtx reserveCtx, ValEnv valEnv)
        => RootOutputRowRecorder.Claim(reserveCtx.Budget, rows) is { } recorder
            ? EvalOutputRowsPreparedCoreAsync(recorder, rowCtx, reserveCtx, valEnv)
            : EvalOutputRowsPreparedCoreAsync(new OrdinaryOutputRows(rows), rowCtx, reserveCtx, valEnv);

    /// <summary>
    /// MIRROR OF <see cref="EvalOutputRowsPreparedCore"/> — keep in lock-step, INCLUDING
    /// the STRUCTURAL-NESTING STACK BACKSTOP at the head, which both families carry
    /// (rationale on the synchronous funnel: static nesting multiplied by dynamic
    /// recursion descends uncharged between two chokepoint probes). The twin needed it
    /// first because its async state-machine frames are larger than the calibrated
    /// synchronous frames, so this probe may stop a chain EARLIER than the synchronous
    /// one does on the same program; like the invocation-chokepoint probe it can only
    /// stop evaluation earlier than a physical overflow with the established structured
    /// error, never change a run that has host stack headroom, and it moves no budget
    /// counter. TWIN-ONLY difference: the probe is preceded by a <see cref="StackHop"/>, so
    /// on a low host stack the twin continues on a fresh one and the probe fires only if
    /// that stack is low too.
    /// </summary>
    private static async ValueTask<EvalResult<PreparedAlgorithmOutput>> EvalOutputRowsPreparedCoreAsync<TRows>(
        TRows source,
        EvalCtx rowCtx,
        EvalCtx reserveCtx,
        ValEnv valEnv)
        where TRows : IOutputRowSource
    {
        // TWIN-ONLY (intentional difference from the synchronous mirror): see StackHop.
        if (StackHop.HostStackIsLow()) await new StackHop();
        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack())
            return new EvalError.EvaluationStackExhausted();

        var results = new List<Result>();
        var emittedCount = 0;
        TransientSupply bound = default;
        // Indexed, as in the synchronous funnel (no bundle enumerator per body evaluation).
        for (var row = 0; row < source.Rows.Count; row++)
        {
            // THE ROOT ROW GATE (Q-42): the root's row source alone can refuse a row on entry. No local holds the
            // refusal: a Debug async state machine keeps every local as a field, in every body's row loop.
            if (typeof(TRows) != typeof(OrdinaryOutputRows) && source.RefusalBefore(row) is not null)
                return source.RefusalBefore(row)!;

            var expr = source.Rows[row];
            var countedR = await EvalCountedAsync(expr, rowCtx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            // A row is a SUBORDINATE computation of the body or capture (Q-36).
            if (countedR.IsError) return NestOutputRowFailure(countedR.Error, source.Rows, in rowCtx);

            // The row-slot accumulator is transient-bounded BEFORE it grows (SEC-01): once `(A*, A*)`
            // passes the limit the remaining rows are formed count-only and the capture's own
            // reservation below refuses the full size.
            if (expr is Expr.SequenceSpread)
            {
                AddCountedTopLevelValuesBounded(results, countedR.Value, reserveCtx.Budget, ref bound, expansion: true);
                emittedCount += countedR.Value.EmittedCount;
            }
            else
            {
                // A non-spread output expression is always one visible output slot,
                // even when it evaluates to the empty sequence value `()`.
                AddSlotBounded(results, countedR.Value.Value, reserveCtx.Budget, ref bound);
                emittedCount += countedR.Value.EmittedCount == 0 ? 1 : countedR.Value.EmittedCount;
            }

            if (typeof(TRows) != typeof(OrdinaryOutputRows))
                source.RecordRow(row, results.Count);
        }

        if (bound.Overflowed)
            return RefuseOverflowedCaptureAtRows(reserveCtx.Budget, bound, source.Rows);
        var capturedR = MakeCheckedSequenceCaptureAtRows(reserveCtx.Budget, results, source.Rows);
        if (capturedR.IsError) return capturedR.Error;

        var counted = new CountedResult(capturedR.Value, emittedCount);
        return EvalResult<PreparedAlgorithmOutput>.Ok(new(counted, results));
    }

    /// <summary>MIRROR OF <see cref="EvalCapturePreparedCore"/> — keep in lock-step.</summary>
    private static ValueTask<EvalResult<PreparedAlgorithmOutput>> EvalCapturePreparedCoreAsync(
        OutputBundle body,
        EvalCtx ctx,
        ValEnv valEnv)
        => EvalOutputRowsPreparedAsync(body, ctx, ctx, valEnv);

    /// <summary>MIRROR OF <see cref="EvalCaptureCountedCore"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalCaptureCountedCoreAsync(
        OutputBundle body,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        var preparedR = await EvalCapturePreparedCoreAsync(body, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        return preparedR.IsError
            ? preparedR.Error
            : EvalResult<CountedResult>.Ok(preparedR.Value.Counted);
    }

    /// <summary>MIRROR OF <see cref="EvalCaptureValue"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<Result>> EvalCaptureValueAsync(
        OutputBundle body,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        var countedR = await EvalCaptureCountedCoreAsync(body, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        return countedR.IsError
            ? countedR.Error
            : EvalResult<Result>.Ok(countedR.Value.Value);
    }

    /// <summary>MIRROR OF <see cref="EvalAlgOutputCountedCore"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalAlgOutputCountedCoreAsync(
        Algorithm alg,
        EvalCtx ctx,
        ValEnv valEnv,
        bool invoked = false)
    {
        var preparedR = await EvalAlgOutputPreparedCoreAsync(alg, ctx, valEnv, invoked).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        return preparedR.IsError
            ? preparedR.Error
            : EvalResult<CountedResult>.Ok(preparedR.Value.Counted);
    }

    /// <summary>
    /// MIRROR OF <see cref="EvalAlgOutputCore"/> — keep in
    /// lock-step. The synchronous wrapper projects <see cref="EvalAlgOutputCountedCore"/>;
    /// this async twin projects the identical counted field from the shared prepared core
    /// directly, avoiding a redundant async wrapper without owning any semantics.
    /// </summary>
    private static async ValueTask<EvalResult<Result>> EvalAlgOutputValueAsync(
        Algorithm alg,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        var preparedR = await EvalAlgOutputPreparedCoreAsync(alg, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        return preparedR.IsError
            ? preparedR.Error
            : EvalResult<Result>.Ok(preparedR.Value.Counted.Value);
    }

    /// <summary>MIRROR OF <see cref="EvalAlgOutputSlots"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<IReadOnlyList<Result>>> EvalAlgOutputSlotsAsync(
        Algorithm alg,
        EvalCtx ctx,
        ValEnv valEnv,
        IReadOnlyList<string>? parameterNames = null)
    {
        if (alg is Algorithm.Builtin(var builtin))
        {
            var countedR = EvalBuiltinValueCounted(builtin);
            return countedR.IsError
                ? countedR.Error
                : EvalResult<IReadOnlyList<Result>>.Ok([countedR.Value.Value]);
        }

        if (OutputRowsAccessError(alg, ctx) is { } accessError)
            return accessError;

        var slots = new List<Result>();
        TransientSupply bound = default;
        SourceSpan? overflowAt = null;
        var pushedCtx = EnterAlgorithmBody(alg, ctx, valEnv, parameterNames, invoked: true);
        foreach (var expr in alg.Output)
        {
            var countedR = await EvalCountedAsync(expr, pushedCtx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            if (countedR.IsError) return countedR.Error;
            AddOutputRowItems(slots, expr, countedR.Value, ctx.Budget, ref bound, ref overflowAt);
        }

        return bound.Overflowed
            ? RefuseTransientSupply(ctx.Budget, bound, overflowAt)
            : EvalResult<IReadOnlyList<Result>>.Ok(slots);
    }

    /// <summary>MIRROR OF <see cref="EvalWhileVerdictSlots"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<IReadOnlyList<Result>?>> EvalWhileVerdictSlotsAsync(
        Algorithm alg,
        EvalCtx ctx,
        ValEnv valEnv,
        IReadOnlyList<string>? parameterNames = null)
    {
        if (alg is Algorithm.Builtin(var builtin))
        {
            var countedR = EvalBuiltinValueCounted(builtin);
            return countedR.IsError ? countedR.Error : WhileVerdictOfSupply([countedR.Value.Value]);
        }

        if (OutputRowsAccessError(alg, ctx) is { } accessError)
            return accessError;

        var rows = alg.Output;
        var slots = new List<Result>(rows.Count);
        var pushedCtx = EnterAlgorithmBody(alg, ctx, valEnv, parameterNames, invoked: true);
        var flagRow = rows.Count - 1;
        CountedResult flagRowValue = default;
        TransientSupply discovery = default;
        SourceSpan? overflowAt = null;
        for (; flagRow >= 0; flagRow--)
        {
            var countedR = await EvalCountedAsync(rows[flagRow], pushedCtx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            if (countedR.IsError) return countedR.Error;
            AddOutputRowItems(slots, rows[flagRow], countedR.Value, ctx.Budget, ref discovery, ref overflowAt);
            // A flag row whose items alone pass the ceiling cannot be read (SEC-01).
            if (discovery.Overflowed)
                return RefuseTransientSupply(ctx.Budget, discovery, overflowAt);
            if (slots.Count != 0)
            {
                flagRowValue = countedR.Value;
                break;
            }
        }

        if (flagRow < 0)
            return new EvalError.WithContext(WhileStepWithoutFlagContext, new EvalError.BadArity());
        var flag = ContinuationFlagOfRow(rows[flagRow], slots[^1]);
        if (flag.IsError) return flag.Error;
        if (!flag.Value) return EvalResult<IReadOnlyList<Result>?>.Ok(null);

        if (flagRow > 0)
        {
            slots.Clear();
            TransientSupply bound = default;
            for (var i = 0; i < flagRow; i++)
            {
                var countedR = await EvalCountedAsync(rows[i], pushedCtx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                if (countedR.IsError) return countedR.Error;
                AddOutputRowItems(slots, rows[i], countedR.Value, ctx.Budget, ref bound, ref overflowAt);
            }
            AddOutputRowItems(slots, rows[flagRow], flagRowValue, ctx.Budget, ref bound, ref overflowAt);
            if (bound.Overflowed)
                return RefuseTransientSupply(ctx.Budget, bound, overflowAt);
        }

        return EvalResult<IReadOnlyList<Result>?>.Ok(WhileNextStateSlots(slots));
    }

    // ── Explicit written-slot twins ─────────────────────────────────────────

    /// <summary>MIRROR OF <see cref="EvalExplicitSequenceValueItems"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<IReadOnlyList<Result>>> EvalExplicitSequenceValueItemsAsync(
        Algorithm alg,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        if (alg is Algorithm.Builtin(var builtin))
        {
            var countedR = EvalBuiltinValueCounted(builtin);
            return countedR.IsError
                ? countedR.Error
                : EvalResult<IReadOnlyList<Result>>.Ok(CountedTopLevelValues(countedR.Value));
        }

        if (FirstDuplicateProperty(alg, ctx.Budget) is { } duplicate)
            return new EvalError.DuplicateProperty(duplicate.Name);

        if (ConditionalValueAccessError("conditional", alg) is { } conditionalError)
            return conditionalError;

        if (alg is Algorithm.User { Output.Count: 0 })
            return new EvalError.MissingOutput();

        return await EvalExplicitSequenceValueRowSlotsAsync(alg.Output, EnterAlgorithmBody(alg, ctx, valEnv), valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
    }

    /// <summary>
    /// MIRROR OF <see cref="EvalExplicitSequenceValueRowSlots"/> — keep in lock-step,
    /// INCLUDING the structural-nesting stack backstop both families carry (see
    /// <see cref="EvalOutputRowsPreparedCoreAsync"/>): nested written groups recurse
    /// through this family without touching the ordinary dispatch or any invocation
    /// chokepoint. TWIN-ONLY difference: the probe is preceded by a <see cref="StackHop"/>.
    /// </summary>
    private static async ValueTask<EvalResult<IReadOnlyList<Result>>> EvalExplicitSequenceValueRowSlotsAsync(
        IReadOnlyList<Expr> rows,
        EvalCtx rowCtx,
        ValEnv valEnv)
    {
        // TWIN-ONLY (intentional difference from the synchronous mirror): see StackHop.
        if (StackHop.HostStackIsLow()) await new StackHop();
        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack())
            return new EvalError.EvaluationStackExhausted();

        var slots = new List<Result>();
        // SEC-01: an overflowed group forms count-only; its owner's reservation refuses the full size.
        TransientSupply bound = default;
        foreach (var expr in rows)
        {
            var exprSlotsR = await EvalExplicitSequenceValueExprSlotsAsync(expr, rowCtx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            // A row is a SUBORDINATE computation of the body or capture (Q-36).
            if (exprSlotsR.IsError) return NestMissingOutput(exprSlotsR.Error);
            AddSlotsBounded(slots, exprSlotsR.Value, rowCtx.Budget, ref bound, expr is Expr.SequenceSpread);
        }

        return bound.Overflowed
            ? RefuseOverflowedCaptureAtRows(rowCtx.Budget, bound, rows)
            : EvalResult<IReadOnlyList<Result>>.Ok(slots);
    }

    /// <summary>MIRROR OF <see cref="EvalExplicitSequenceValueExprSlots"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<IReadOnlyList<Result>>> EvalExplicitSequenceValueExprSlotsAsync(
        Expr expr,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        // MIRROR: both unfolding arms position their failure at the written slot.
        if (expr is Expr.Capture(var captureBody))
        {
            var nestedItemsR = WithPreferredSpanOf(
                expr,
                captureBody,
                await EvalExplicitSequenceValueRowSlotsAsync(captureBody, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
            if (nestedItemsR.IsError) return nestedItemsR.Error;

            return MakeCheckedUnfoldedSlot(ctx.Budget, nestedItemsR.Value, expr, captureBody);
        }

        if (expr is Expr.AlgorithmExpr(var algorithm))
        {
            var wired = WireToCaller(ctx, algorithm);
            // MIRROR: only the plain-output arm may bypass zero-supply binding/dispatch.
            if (!RequiresZeroArgumentSupplyBinding(wired))
            {
                var nestedItemsR = WithPreferredSpanOf(
                    expr,
                    wired.Output,
                    await EvalExplicitSequenceValueItemsAsync(wired, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
                if (nestedItemsR.IsError) return nestedItemsR.Error;

                return MakeCheckedUnfoldedSlot(ctx.Budget, nestedItemsR.Value, expr, wired.Output);
            }
        }

        var countedR = await EvalCountedAsync(expr, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (countedR.IsError) return countedR.Error;

        // WRITTEN-SLOT REIFICATION — see the synchronous twin.
        return expr is Expr.SequenceSpread
            ? EvalResult<IReadOnlyList<Result>>.Ok(CountedTopLevelValues(countedR.Value))
            : EvalResult<IReadOnlyList<Result>>.Ok([countedR.Value.Value]);
    }

    // ── Zero-argument demand twins ─────────────────────────────────────────

    /// <summary>
    /// MIRROR OF <see cref="EvalZeroArgumentDemandOutputCounted"/> — keep in lock-step,
    /// including the split: the common no-pattern arm delegates straight to the core the
    /// demand sites awaited before (no extra state machine), and only a collecting-only
    /// or clause signature enters the binding arm.
    /// </summary>
    private static ValueTask<EvalResult<CountedResult>> EvalZeroArgumentDemandOutputCountedAsync(
        Algorithm algorithm,
        EvalCtx ctx,
        ValEnv valEnv)
        => RequiresZeroArgumentSupplyBinding(algorithm)
            ? EvalBoundZeroArgumentDemandOutputCountedAsync(algorithm, ctx, valEnv)
            : EvalAlgOutputCountedCoreAsync(algorithm, ctx, valEnv);

    /// <summary>MIRROR OF <see cref="EvalZeroArgumentDemandOutput"/> — keep in lock-step.</summary>
    private static ValueTask<EvalResult<Result>> EvalZeroArgumentDemandOutputAsync(
        Algorithm algorithm,
        EvalCtx ctx,
        ValEnv valEnv)
        => RequiresZeroArgumentSupplyBinding(algorithm)
            ? ProjectBoundZeroArgumentDemandValueAsync(algorithm, ctx, valEnv)
            : EvalAlgOutputValueAsync(algorithm, ctx, valEnv);

    /// <summary>MIRROR OF <see cref="EvalBoundZeroArgumentDemandOutputCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalBoundZeroArgumentDemandOutputCountedAsync(
        Algorithm algorithm,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        if (algorithm is Algorithm.Alias)
            return await EvalAliasZeroArgumentDemandCountedAsync(algorithm, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);

        if (algorithm is Algorithm.Conditional)
        {
            return await EvalConditionalCallCountedAsync(
                algorithm,
                OutputBundle.Empty,
                ctx,
                valEnv,
                CallDiagnosticName.FromKnown("conditional")).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        }

        // Binding the EMPTY supply cannot suspend — there are no arguments to evaluate —
        // so the twins share the one synchronous binder.
        var bindingsR = BindZeroArgumentSupply(algorithm, ctx);
        if (bindingsR.IsError) return bindingsR.Error;

        var names = algorithm.Params;
        var boundCtx = WithNeedBindings(ctx, bindingsR.Value!, names);
        var boundValues = ShadowValEnv(valEnv, names);
        return await EvalBoundUserBodyCountedAsync(algorithm, boundCtx, boundValues, names, invoked: false)
            .ConfigureAwait(FoldTrampoline.CaptureFoldContext);
    }

    private static async ValueTask<EvalResult<Result>> ProjectBoundZeroArgumentDemandValueAsync(
        Algorithm algorithm,
        EvalCtx ctx,
        ValEnv valEnv)
        => ProjectCountedValue(
            await EvalBoundZeroArgumentDemandOutputCountedAsync(algorithm, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext));

    // ── Zero-argument property twins (the async host seam) ──────────────────

    /// <summary>MIRROR OF <see cref="EvaluateZeroArgPropertyResult"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<ZeroArgPropertyResult>> EvaluateZeroArgPropertyResultAsync(
        Algorithm resolvedAlgorithm,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        var countedR = EntersInDeclaringContext(resolvedAlgorithm)
            ? await EvalPropertyOwnerBodyCountedAsync(resolvedAlgorithm, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext)
            : await EvalZeroArgumentDemandOutputCountedAsync(resolvedAlgorithm, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (countedR.IsError)
            return countedR.Error;

        return EvalResult<ZeroArgPropertyResult>.Ok(
            new ZeroArgPropertyResult(countedR.Value.Value, countedR.Value.EmittedCount));
    }

    /// <summary>MIRROR OF <see cref="EvaluateDetachedZeroArgPropertyResult"/> — keep in lock-step.</summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    private static async ValueTask<EvalResult<ZeroArgPropertyResult>> EvaluateDetachedZeroArgPropertyResultAsync(
        Algorithm resolvedAlgorithm,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        // The exported evaluation is SERVED while it runs (ledger R-1; Lean `servingDetached`): an input
        // read it demands in a retained cell's computation, however deferred, is judged against its watermark.
        var detached = DetachedEvaluation(ctx, valEnv, resolvedAlgorithm.Parent, out var values);
        detached.Budget.EnterServing(detached.ServingOwners);
        try { return await EvaluateZeroArgPropertyResultAsync(resolvedAlgorithm, detached, values).ConfigureAwait(FoldTrampoline.CaptureFoldContext); }
        finally { detached.Budget.ExitServing(); }
    }

    /// <summary>MIRROR OF <see cref="EvalPropertyOwnerBodyCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalPropertyOwnerBodyCountedAsync(
        Algorithm algorithm,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        if (algorithm.ParameterPatterns.Count != 0)
            return await EvalCollectingPropertyOwnerBodyCountedAsync(algorithm, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);

        if (OutputRowsAccessError(algorithm, ctx) is { } accessError)
            return accessError;

        var bodyCtx = EnterAlgorithmBody(algorithm, ctx, valEnv,
            inheritedBindingIdentity: PropertyReadBindingIdentity(algorithm, ctx, valEnv));
        var preparedR = await EvalOutputRowsPreparedAsync(algorithm.Output, bodyCtx, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        return preparedR.IsError
            ? preparedR.Error
            : EvalResult<CountedResult>.Ok(preparedR.Value.Counted);
    }

    /// <summary>MIRROR OF <see cref="EvalCollectingPropertyOwnerBodyCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalCollectingPropertyOwnerBodyCountedAsync(
        Algorithm algorithm,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        // Binding the EMPTY supply cannot suspend — there are no arguments to evaluate — so the
        // twins share the one synchronous binder, as the demand funnel's twins do.
        var bindingsR = BindZeroArgumentSupply(algorithm, ctx);
        if (bindingsR.IsError) return bindingsR.Error;

        if (OutputRowsAccessError(algorithm, ctx) is { } accessError)
            return accessError;

        var names = algorithm.Params;
        var boundCtx = WithNeedBindings(ctx, bindingsR.Value!, names);
        var boundValues = ShadowValEnv(valEnv, names);
        var bodyCtx = EnterAlgorithmBody(algorithm, boundCtx, boundValues, names,
            inheritedBindingIdentity: PropertyReadBindingIdentity(algorithm, ctx, valEnv));
        var preparedR = await EvalOutputRowsPreparedAsync(algorithm.Output, bodyCtx, boundCtx, boundValues).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        return preparedR.IsError
            ? preparedR.Error
            : EvalResult<CountedResult>.Ok(preparedR.Value.Counted);
    }

    /// <summary>MIRROR OF <see cref="GetOrEvaluateZeroArgPropertyResult"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<ZeroArgPropertyResult>> GetOrEvaluateZeroArgPropertyResultAsync(
        PropertyDeclaringOwner owner,
        Property binding,
        ZeroArgPropertyAccessKind accessKind,
        Algorithm resolvedAlgorithm,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        // Charged dynamic invocation boundary, entered BEFORE the cache is consulted —
        // the SAME enter helper and scoped release as the synchronous twin
        // (Evaluator.BudgetScopes.cs), disposed on every completion path including
        // exceptional unwind through a suspended seam await.
        // TWIN-ONLY (intentional difference from the synchronous mirror): see StackHop.
        if (StackHop.HostStackIsLow()) await new StackHop();
        if (TryEnterDynamicInvocation(ctx, binding.FirstDeclarationSpan, out var level) is { } limitError)
            return limitError;

        using (level)
        {
            return await GetOrEvaluateZeroArgPropertyResultCoreAsync(
                owner, binding, accessKind, resolvedAlgorithm, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        }
    }

    /// <summary>
    /// MIRROR OF <see cref="GetOrEvaluateZeroArgPropertyResultCore"/> — keep in lock-step.
    /// This is the async PROPERTY-CACHE seam. Phase 3's public asynchronous host
    /// operations have their separate, single await site in
    /// <see cref="EvalAsynchronousHostOperationCountedAsync"/>.
    /// </summary>
    private static async ValueTask<EvalResult<ZeroArgPropertyResult>> GetOrEvaluateZeroArgPropertyResultCoreAsync(
        PropertyDeclaringOwner owner,
        Property binding,
        ZeroArgPropertyAccessKind accessKind,
        Algorithm resolvedAlgorithm,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        // The async twin family is entered only where the run's cache is async-capable or offers the
        // twins its view (a synchronous run's fold continued on the heap, EvalCtx.PropertyAccessCache), and the
        // cache reference is never replaced during a run, so any other cache here is an evaluator
        // ownership bug — fail loud rather than silently blocking or bypassing the host's cache.
        if (ctx.PropertyAccessCache is not IAsyncZeroArgPropertyResultCache asyncCache)
        {
            throw new InvalidOperationException(
                "Async evaluation requires an async-capable zero-argument property result cache on the run context.");
        }

        if (ctx.CallStack is AnnotatedReadOnlyList<Algorithm> && AnnotatedLocalOnlyRead(owner, binding, resolvedAlgorithm, ctx) is { } refused)
            return refused;

        return await asyncCache.GetOrEvaluateAsync(
            ZeroArgPropertyReadExecution(owner, binding, accessKind, resolvedAlgorithm, ctx, valEnv),
            IsExported(binding)
                ? () => EvaluateDetachedZeroArgPropertyResultAsync(resolvedAlgorithm, ctx, valEnv)
                : () => EvaluateZeroArgPropertyResultAsync(resolvedAlgorithm, ctx, valEnv)).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
    }

    /// <summary>MIRROR OF <see cref="EvalZeroArgPropertyAccessCounted(PropertyDeclaringOwner, Property, ZeroArgPropertyAccessKind, Algorithm, EvalCtx, IReadOnlyList{ValueTuple{string, Result}})"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalZeroArgPropertyAccessCountedAsync(
        PropertyDeclaringOwner owner,
        Property binding,
        ZeroArgPropertyAccessKind accessKind,
        Algorithm resolvedAlgorithm,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        var propertyR = await GetOrEvaluateZeroArgPropertyResultAsync(
            owner, binding, accessKind, resolvedAlgorithm, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        return propertyR.IsError
            ? propertyR.Error
            : EvalResult<CountedResult>.Ok(new CountedResult(propertyR.Value.Value, propertyR.Value.EmittedCount));
    }

    /// <summary>MIRROR OF <see cref="EvalZeroArgPropertyAccessCounted(ResolvedLexicalProperty, EvalCtx, IReadOnlyList{ValueTuple{string, Result}})"/> — keep in lock-step.</summary>
    private static ValueTask<EvalResult<CountedResult>> EvalZeroArgPropertyAccessCountedAsync(
        ResolvedLexicalProperty resolvedProperty,
        EvalCtx ctx,
        ValEnv valEnv)
        => EvalZeroArgPropertyAccessCountedAsync(
            resolvedProperty.Owner,
            resolvedProperty.Binding,
            ZeroArgPropertyAccessKind.CountedLexical,
            resolvedProperty.ResolvedAlgorithm,
            ctx,
            valEnv);

    /// <summary>
    /// Awaits one ASYNCHRONOUS host operation at its wrapper-body evaluation site — the
    /// public Phase 3 counterpart of the internal cache seam await. Argument collection
    /// and the result contract are the synchronous
    /// <see cref="InvokeSynchronousHostOperation"/>'s, with exactly one difference: the
    /// implementation's <see cref="ValueTask{TResult}"/> is awaited, so an incomplete
    /// awaitable suspends the whole spine and resumes it — never re-invoking the
    /// operation — when the host completes it. Host exceptions and faulted awaitables
    /// propagate unchanged; the invocation runs inside the wrapper call's already-charged region.
    /// Argument scanning and return admission charge their structural work through the shared
    /// boundaries, exactly as synchronous dispatch does.
    /// </summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalAsynchronousHostOperationCountedAsync(
        HostOperation hostOperation,
        IReadOnlyList<string> argNames,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        if (ValidateHostOperationNativeSignature(hostOperation, argNames) is { } signatureError)
            return signatureError;

        // The declared-argument reads are ordinary Expr.Param value reads and can
        // demand an algorithm-channel binding's value, so they take the twin.
        var argumentsR = await CollectHostOperationArgumentsAsync(argNames, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (argumentsR.IsError) return argumentsR.Error;

        EvalResult<Result> normalizedR;
        try
        {
            var value = await FoldTrampoline.InvokeExternal(hostOperation.AsynchronousImplementation!,
                argumentsR.Value, ctx.Budget.CancellationToken).ConfigureAwait(FoldTrampoline.CaptureFoldContext);

            // Deterministic post-resumption observation: a token cancelled while the run
            // was suspended in the host operation is honored as soon as evaluation resumes,
            // rather than at whichever charging chokepoint happens to come next.
            // Observation-only — no counter moves, matching every other observation point.
            // Inside the run's host-termination boundary the cancellation is retained and
            // comes back as the run's marker; anywhere else it throws from here.
            if (ctx.Budget.ObserveToken(ctx.Budget.CancellationToken) is { } cancelled)
                return cancelled;

            // Shared canonical-value and admission boundary (null contract included) — see
            // NormalizeHostOperationValue; a cancelled-while-suspended run was already
            // honored above, so only genuinely successful values are normalized and admitted.
            normalizedR = NormalizeHostOperationValue(hostOperation, value, ctx.Budget, ctx.Observations?.StructuralTraversal);
        }
        // THE CARRIED HOST FAILURE (an asynchronous twin run's host-termination boundary): the
        // delegate's own throw, its faulted or cancelled awaitable, and the null-return contract
        // violation are retained by the run — the original exception object — here, in the one
        // frame that awaited the operation, and the run's marker goes up by value. The run's
        // entry point rethrows the retained exception. Outside the boundary the filter is false
        // and the exception propagates from this await exactly as before.
        catch (Exception error) when (ctx.Budget.CarriesHostTermination)
        {
            return ctx.Budget.RetainHostTermination(error);
        }

        if (normalizedR.IsError) return normalizedR.Error;
        var normalized = normalizedR.Value;
        return EvalResult<CountedResult>.Ok(new CountedResult(normalized, normalized.ValueCount()));
    }

    /// <summary>MIRROR OF <see cref="EvalResolvedAlgOutputForValueDemand"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<Result>> EvalResolvedAlgOutputForValueDemandAsync(
        Algorithm algorithm,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        // TWIN-ONLY (intentional difference from the synchronous mirror): see StackHop.
        if (StackHop.HostStackIsLow()) await new StackHop();
        if (TryEnterArgumentEvaluationLevel(ctx, out var level) is { } limitError)
            return limitError;

        using (level)
        {
            return await EvalZeroArgumentDemandOutputAsync(algorithm, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        }
    }

    // ── Call twins ──────────────────────────────────────────────────────────

    /// <summary>
    /// MIRROR OF <see cref="EvalCallCountedExpr"/> — keep in lock-step. The sequence
    /// pipeline attempt is omitted: the async root context pins fusion off, so the
    /// synchronous counterpart would not fuse either; the guard makes the pinning
    /// violation loud instead of silently diverging.
    /// </summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalCallCountedExprAsync(
        Expr func,
        OutputBundle args,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        ThrowIfAsyncStrategyPinningViolated(ctx);
        // META-S3-1: a callee spelled `X.Algorithm` (see the synchronous twin).
        if (IsAlgorithmEdgeCallee(func))
            return WithOutputSpreadNotesInsideFrame(args, await EvalAlgorithmCalleeCallCountedAsync((Expr.DotCall)func, args, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext));

        var diagnosticName = CallDiagnosticName.FromExpression(func);
        // META-S3-0b: the ONE callee law through the async resolution adapter.
        var calleeR = await ResolveCalleeAsync(func, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (calleeR.IsError)
            return CalleeResolutionFailure(diagnosticName, ctx, calleeR.Error);

        // MIRROR — CACHE-PUB-1: the origin-carrying dispatch of a possibly zero-supply call.
        if (MayFormZeroSupply(args) && TakesOriginDispatch(calleeR.Value))
            return WithCallCtx(
                diagnosticName,
                ctx,
                WithOutputSpreadNotes(args,
                    await EvalOriginCallCountedAsync(CalleeOrigin.Written(func), calleeR.Value, args, ctx, valEnv, diagnosticName).ConfigureAwait(FoldTrampoline.CaptureFoldContext)));

        // MIRROR — declaration-level output spreading's note on the call's own failure, before its frame.
        return WithCallCtx(
            diagnosticName,
            ctx,
            WithOutputSpreadNotes(args, await EvalResolvedCallCountedAsync(calleeR.Value, args, ctx, valEnv, diagnosticName).ConfigureAwait(FoldTrampoline.CaptureFoldContext)));
    }

    /// <summary>
    /// The async twin family mirrors the GENERIC loop and sequence strategies only, and
    /// the async root context construction pins both optimizations off. Reaching a twin
    /// of an ASYNCHRONOUS run with either flag enabled is an evaluator ownership bug — fail
    /// loud (like <see cref="EvaluationBudget.ExitInvocation"/> underflow) rather than
    /// silently running a strategy the twin family does not mirror. A SYNCHRONOUS run reaches
    /// the twins only where a long <c>reduce</c> fold continues on the heap
    /// (<see cref="FoldTrampoline"/>): its context keeps the run's flags, and the twins run
    /// the generic strategies they mirror, which charge every budget exactly as the
    /// optimized ones do (Q-09b), so no value, effect, charge or verdict differs.
    /// </summary>
    private static void ThrowIfAsyncStrategyPinningViolated(EvalCtx ctx)
    {
        if (ctx.Budget.IsAsynchronousRun && (ctx.EnableLoopOptimization || ctx.EnableSequencePipelineOptimization))
        {
            throw new InvalidOperationException(
                "Async evaluation requires the generic loop and sequence strategies; the async root context must pin both optimizations off.");
        }
    }

    /// <summary>MIRROR OF <see cref="EvalResolvedCallCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalResolvedCallCountedAsync(
        Algorithm callee,
        OutputBundle args,
        EvalCtx ctx,
        ValEnv valEnv,
        CallDiagnosticName calleeName)
    {
        // MIRROR — call(alias) = call(target).
        if (callee is Algorithm.Alias)
            return await EvalAliasCallCountedAsync(callee, args, ctx, valEnv, calleeName).ConfigureAwait(FoldTrampoline.CaptureFoldContext);

        if (callee is Algorithm.Builtin(var builtinId))
        {
            var argAlgsR = await ResolveNeedSupply(args, ctx, valEnv, asynchronous: true, callee).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            if (argAlgsR.IsError) return argAlgsR.Error;
            return NestMissingOutput(await ApplyBuiltinCountedResolvedAsync(builtinId, argAlgsR.Value, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
        }

        if (TryGetFlatBinderUserEquivalent(callee) is { } simpleCallee)
            return await EvalUserCallCountedAsync(
                simpleCallee,
                args,
                ctx,
                valEnv,
                calleeName).ConfigureAwait(FoldTrampoline.CaptureFoldContext);

        if (callee is Algorithm.Conditional)
            return await EvalConditionalCallCountedAsync(callee, args, ctx, valEnv, calleeName).ConfigureAwait(FoldTrampoline.CaptureFoldContext);

        return await EvalUserCallCountedAsync(
            callee,
            args,
            ctx,
            valEnv,
            calleeName).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
    }

    /// <summary>MIRROR OF <see cref="EvalUserCallCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalUserCallCountedAsync(
        Algorithm callee, OutputBundle args,
        EvalCtx ctx,
        ValEnv valEnv,
        CallDiagnosticName calleeName)
    {
        // Charged dynamic invocation boundary (see EvaluationBudget) — the SAME enter
        // helper and scoped release as the synchronous twin (Evaluator.BudgetScopes.cs).
        // TWIN-ONLY (intentional difference from the synchronous mirror): see StackHop.
        if (StackHop.HostStackIsLow()) await new StackHop();
        if (TryEnterDynamicInvocation(ctx, UserCallLimitSpan(args), out var level) is { } limitError)
            return limitError;

        using (level)
        {
            return await EvalUserCallCountedCoreAsync(callee, args, ctx, valEnv, calleeName).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        }
    }

    /// <summary>MIRROR OF <see cref="EvalUserCallCountedCore"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalUserCallCountedCoreAsync(
        Algorithm callee, OutputBundle args,
        EvalCtx ctx,
        ValEnv valEnv,
        CallDiagnosticName calleeName)
    {
        if (callee is Algorithm.User { AssignmentDeconstructionTarget: { } target } helper
            && await TryProjectSharedDeconstructionTargetAsync(helper, target, args, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext) is { } projected)
            return projected.IsError ? projected.Error : EvalResult<CountedResult>.Ok(new(projected.Value, projected.Value.ValueCount()));
        return await EvalNeedUserBody(callee, args, ctx, valEnv, calleeName).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
    }

    /// <summary>MIRROR OF <see cref="TryProjectSharedDeconstructionTarget"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<Result>?> TryProjectSharedDeconstructionTargetAsync(
        Algorithm.User helper,
        AssignmentDeconstructionTarget target,
        OutputBundle args,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        if (DeconstructionProjectionName(helper, target) is not { } name)
            return null;
        var boundR = SharedDeconstructionBind(helper, target, args, ctx, valEnv) is { } shared
            ? await ctx.DeconstructionBindingCache.GetOrBindAsync(shared,
                () => BindNeedDeconstruction(helper, args, ctx, valEnv, asynchronous: true)).ConfigureAwait(FoldTrampoline.CaptureFoldContext)
            : await BindNeedDeconstruction(helper, args, ctx, valEnv, asynchronous: true).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (boundR.IsError) return boundR.Error;
        return ProjectCountedValue(await boundR.Value[name].DemandAsync().ConfigureAwait(FoldTrampoline.CaptureFoldContext));
    }

    /// <summary>MIRROR OF <see cref="EvalConditionalCallCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalConditionalCallCountedAsync(
        Algorithm callee, OutputBundle args,
        EvalCtx ctx,
        ValEnv valEnv,
        CallDiagnosticName calleeName)
    {
        // Charged dynamic invocation boundary; this counted core owns the
        // boundary for both counted evaluation and its plain projection.
        // TWIN-ONLY (intentional difference from the synchronous mirror): see StackHop.
        if (StackHop.HostStackIsLow()) await new StackHop();
        if (ctx.Budget.TryEnterInvocation() is { } limitError)
            return AtFirstSpanIfMissing(limitError, args);

        try
        {
            return await EvalConditionalCallCountedCoreAsync(callee, args, ctx, valEnv, calleeName).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        }
        finally
        {
            ctx.Budget.ExitInvocation();
        }
    }

    /// <summary>MIRROR OF <see cref="EvalConditionalCallCountedCore"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalConditionalCallCountedCoreAsync(
        Algorithm callee, OutputBundle args,
        EvalCtx ctx,
        ValEnv valEnv,
        CallDiagnosticName calleeName)
    {
        return await EvalNeedFamilyBody(callee, args, ctx, valEnv, calleeName).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
    }



    // ── Argument-assembly and binding twins ─────────────────────────────────

    /// <summary>MIRROR OF <see cref="RejectDotStringIntrinsicArguments"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalError?> RejectDotStringIntrinsicArgumentsAsync(
        OutputBundle? argsOpt,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        if (argsOpt is null)
            return null;

        var inputsR = await FormNeedSupply(argsOpt, ctx, valEnv, asynchronous: true).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (inputsR.IsError)
            return inputsR.Error;

        return inputsR.Value.Count == 0 ? null : new EvalError.ArityMismatch(0, inputsR.Value.Count);
    }









    // ── Builtin twins ───────────────────────────────────────────────────────

    /// <summary>MIRROR OF <see cref="ApplyBuiltinCountedResolved"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> ApplyBuiltinCountedResolvedAsync(
        BuiltinId builtin,
        IReadOnlyList<ResolvedArgumentAlgorithm> resolvedArgs,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        if (GetSequenceBuiltinMetadata(builtin) is { } metadata)
            return await ApplyBuiltinCountedSequenceAsync(builtin, metadata, resolvedArgs, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);

        // Supplied cells — see the synchronous twin.
        var args = resolvedArgs;

        // META binding first — see the synchronous twin.
        if (BuiltinRegistry.GetBuiltin(builtin) is { DeclaresMetaParameter: true } metaBuiltin)
            return await ApplyMetaBuiltinCounted(metaBuiltin, args, ctx, valEnv, asynchronous: true).ConfigureAwait(FoldTrampoline.CaptureFoldContext);

        switch (builtin, args.Count)
        {
            // `tick()` — see the synchronous twin (the primitive itself never awaits).
            case (BuiltinId.@tick, 0):
                return ExecuteTick(ctx);

            case (BuiltinId.@if, 3):
                {
                    var condR = await EvalResolvedArgumentValueAsync(args[0], ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                    if (condR.IsError) return condR.Error;
                    var truth = condR.Value.AsBool();
                    if (truth is null)
                        return new EvalError.TypeMismatch(BooleanRequiredMessage("if condition", condR.Value));

                    // The selected branch is one value boundary — see the synchronous twin.
                    var branchR = truth.Value
                        ? await EvalResolvedArgumentCountedAsync(args[1], ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext)
                        : await EvalResolvedArgumentCountedAsync(args[2], ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                    if (branchR.IsError) return branchR.Error;
                    return EvalResult<CountedResult>.Ok(
                        new CountedResult(branchR.Value.Value, branchR.Value.Value.ValueCount()));
                }

            case (BuiltinId.@atoms, 1):
                {
                    var atomsR = await EvalResolvedArgumentValueAsync(args[0], ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                    if (atomsR.IsError) return atomsR.Error;
                    // `atoms` reads the WHOLE value (issue #204) — see the synchronous twin.
                    var wholeR = await MaterializeValue(atomsR.Value, ctx, asynchronous: true).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                    if (wholeR.IsError) return wholeR.Error;
                    return MakeLanguageAtomsResult(ctx, wholeR.Value);
                }

            case (BuiltinId.@range, 2):
                {
                    var rangeR = await EvalBuiltinRangeArgumentsAsync(args, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                    if (rangeR.IsError) return rangeR.Error;

                    // A list value is always one visible value, including `[]`.
                    var rangeValueR = BuildInclusiveRangeChecked(ctx, rangeR.Value);
                    return rangeValueR.IsError
                        ? rangeValueR.Error
                        : EvalResult<CountedResult>.Ok(new CountedResult(rangeValueR.Value, 1));
                }

            default:
                return WrongBuiltinArity(builtin, args.Count);
        }
    }

    /// <summary>
    /// MIRROR OF <see cref="EvalBuiltinRangeArguments"/> — keep in lock-step.
    /// Only child-evaluation sequencing is twinned; bound VALIDATION is the shared
    /// <see cref="ValidateRangeBound"/>, so the range bound policy (whole integer,
    /// magnitude within the exact-unit-step domain, canonical integer representation)
    /// cannot drift between the sync and async paths.
    /// </summary>
    private static async ValueTask<EvalResult<InclusiveRange>> EvalBuiltinRangeArgumentsAsync(
        IReadOnlyList<ResolvedArgumentAlgorithm> args,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        if (args.Count != 2)
            return WrongBuiltinArity(BuiltinId.@range, args.Count);

        var startR = await EvalResolvedArgumentValueAsync(args[0], ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (startR.IsError) return startR.Error;
        var startIntR = ValidateRangeBound(startR.Value, "range start");
        if (startIntR.IsError) return startIntR.Error;

        var stopR = await EvalResolvedArgumentValueAsync(args[1], ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (stopR.IsError) return stopR.Error;
        var stopIntR = ValidateRangeBound(stopR.Value, "range stop");
        if (stopIntR.IsError) return stopIntR.Error;

        return EvalResult<InclusiveRange>.Ok(new InclusiveRange(startIntR.Value, stopIntR.Value));
    }

    /// <summary>MIRROR OF <see cref="EvalResolvedArgumentCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalResolvedArgumentCountedAsync(
        ResolvedArgumentAlgorithm arg,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        if (arg.Cell is { } cell)
        {
            var result = await cell.DemandAsync().ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            return arg.Source is Expr.Param(var name) ? DemandParameter(cell, result, name, arg.Source.Span) : result;
        }
        if (arg.Algorithm is not { } algorithm)
            return new EvalError.BadArity();

        // The ONE zero-argument value-demand law decides before any body (or the argument
        // level) is entered — see the synchronous twin.
        if (ZeroArgumentValueDemandError(arg.Source, algorithm) is { } rejection)
            return rejection;

        return BlameDemandedArgumentForMissingOutput(
            arg.Source,
            await EvalArgumentAlgOutputCountedAsync(algorithm, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
    }

    /// <summary>MIRROR OF <see cref="EvalResolvedArgument"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<Result>> EvalResolvedArgumentValueAsync(
        ResolvedArgumentAlgorithm arg,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        var countedR = await EvalResolvedArgumentCountedAsync(arg, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        return countedR.IsError
            ? countedR.Error
            : EvalResult<Result>.Ok(countedR.Value.Value);
    }

    /// <summary>MIRROR OF <see cref="EvalArgumentAlgOutputCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalArgumentAlgOutputCountedAsync(
        Algorithm algorithm,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        // The SAME enter helper and scoped release as the synchronous twin
        // (Evaluator.BudgetScopes.cs).
        // TWIN-ONLY (intentional difference from the synchronous mirror): see StackHop.
        if (StackHop.HostStackIsLow()) await new StackHop();
        if (TryEnterArgumentEvaluationLevel(ctx, out var level) is { } limitError)
            return limitError;

        using (level)
        {
            return await EvalZeroArgumentDemandOutputCountedAsync(algorithm, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        }
    }

    /// <summary>MIRROR OF <see cref="DemandSequenceBuiltinCallItemValue"/> — keep in lock-step.</summary>
    private static async ValueTask<VariadicCallItem> DemandSequenceBuiltinCallItemValueAsync(
        VariadicCallItem item,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        if (item.Cell is { } cell && item.Value is null && item.ValueError is null)
        {
            var result = await cell.DemandAsync().ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            return FinishNeedCallItemDemand(item, cell, result, ctx);
        }

        if (item.Value is not null
            || item.ValueError is not null
            || item.Algorithm is not { } algorithm
            || !AcceptsZeroArgumentValueDemand(item.Callable ?? algorithm))
        {
            return item;
        }

        var demandedR = await EvalArgumentAlgOutputCountedAsync(algorithm, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        return demandedR.IsError
            ? item with { ValueError = BlameDemandedArgumentForMissingOutput(item.Source, demandedR).Error }
            : item with { Value = demandedR.Value.Value };
    }

    /// <summary>MIRROR OF <see cref="BindSequenceBuiltinArguments"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<BoundSequenceBuiltinArguments>> BindSequenceBuiltinArgumentsAsync(
        BuiltinId builtin,
        SequenceBuiltinMetadata metadata,
        IReadOnlyList<ResolvedArgumentAlgorithm> args,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        var descriptor = BuiltinRegistry.GetBuiltin(builtin);
        var signature = descriptor.PlainSignature;
        // Call-item assembly evaluates nothing, so both engines share it.
        var items = BuildCallableCallItems(args);

        // Collection builtins are ordinary fixed-arity callables — see the synchronous twin.
        var expectedArgCount = 1 + metadata.SuffixArgs.Count;
        if (items.Count != expectedArgCount)
        {
            return new EvalError.ArityMismatch(expectedArgCount, items.Count)
            {
                Signature = signature,
            };
        }

        // A retained collector bound as the whole collection — see the synchronous twin.
        if (ReadsRetainedCollector(builtin) && items[0].Cell is { } collectionCell
            && await RetainedCellSliceAsync(collectionCell, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext) is { } retained)
        {
            var retainedControls = await PrepareSequenceBuiltinControlsAsync(builtin, metadata, items, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            return retainedControls.IsError
                ? retainedControls.Error
                : EvalResult<BoundSequenceBuiltinArguments>.Ok(new BoundSequenceBuiltinArguments(default!, retainedControls.Value, null, retained));
        }

        // The `collection` parameter is a VALUE position — see the synchronous twin.
        var collectionItem = await DemandSequenceBuiltinCallItemValueAsync(items[0], ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (collectionItem.Value is null)
            return SequenceBuiltinValueDemandError(collectionItem) ?? new EvalError.BadArity();

        // An argument view bound as the whole collection (CallReference S2) — see the synchronous twin.
        if (collectionItem.Value is Result.CallReference { IsArgumentView: true } view)
            return ReadsArgumentView(builtin)
                ? EvalResult<BoundSequenceBuiltinArguments>.Ok(new BoundSequenceBuiltinArguments(default!, [], view))
                : ArgumentViewUnsupported(builtin);

        // LAZY COLLECTIONS (issue #204) — see the synchronous twin.
        var collectionValue = collectionItem.Value;
        if (BindsPositions(builtin, collectionValue))
        {
            var positionalControls = await PrepareSequenceBuiltinControlsAsync(builtin, metadata, items, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            return positionalControls.IsError
                ? positionalControls.Error
                : EvalResult<BoundSequenceBuiltinArguments>.Ok(
                    new BoundSequenceBuiltinArguments(default!, positionalControls.Value) { Positions = PositionsOf(collectionValue) });
        }

        if (collectionValue is Result.ListValue { Lazy: not null })
        {
            var level = await ForceLevel(collectionValue, ctx, asynchronous: true).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            if (level.IsError) return level.Error;
            collectionValue = level.Value;
        }

        var collectionValues = BuiltinCollectionItems(collectionValue);

        var collected = new CollectedSequenceBuiltinInput(collectionValues);
        var preparedInputR = PrepareSequenceBuiltinInput(builtin, metadata, collected);
        if (preparedInputR.IsError) return preparedInputR.Error;

        var suffixArgsR = await PrepareSequenceBuiltinControlsAsync(builtin, metadata, items, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (suffixArgsR.IsError) return suffixArgsR.Error;

        return EvalResult<BoundSequenceBuiltinArguments>.Ok(
            new BoundSequenceBuiltinArguments(preparedInputR.Value, suffixArgsR.Value));
    }

    /// <summary>MIRROR OF <see cref="PrepareSequenceBuiltinControls"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<IReadOnlyList<PreparedSequenceBuiltinSuffixArg>>> PrepareSequenceBuiltinControlsAsync(
        BuiltinId builtin,
        SequenceBuiltinMetadata metadata,
        IReadOnlyList<VariadicCallItem> items,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        var suffixArgs = metadata.SuffixArgs.Count == 0 ? [] : new PreparedSequenceBuiltinSuffixArg[metadata.SuffixArgs.Count];
        for (var index = 0; index < suffixArgs.Length; index++)
        {
            // A Value / WholeNumber control is a VALUE position, so it is demanded here —
            // asynchronously, before the shared synchronous preparation reads it (the
            // preparer's own demand then finds the item already resolved). An Algorithm
            // control is a CALLBACK slot and is never demanded, and a DEFERRED value control
            // (reduce's initial) is retained undemanded by the shared preparation.
            var controlItem = items[1 + index];
            if (metadata.SuffixArgs[index] is { Kind: not SequenceBuiltinSuffixArgKind.Algorithm, Deferred: false })
                controlItem = await DemandSequenceBuiltinCallItemValueAsync(controlItem, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);

            var preparedArgR = PrepareSequenceBuiltinSuffixArg(
                builtin,
                metadata.SuffixArgs[index],
                controlItem,
                ctx,
                valEnv);
            if (preparedArgR.IsError) return preparedArgR.Error;

            suffixArgs[index] = preparedArgR.Value;
        }

        return EvalResult<IReadOnlyList<PreparedSequenceBuiltinSuffixArg>>.Ok(suffixArgs);
    }

    /// <summary>MIRROR OF <see cref="ApplyBuiltinCountedSequence"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> ApplyBuiltinCountedSequenceAsync(
        BuiltinId builtin,
        SequenceBuiltinMetadata metadata,
        IReadOnlyList<ResolvedArgumentAlgorithm> args,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        var boundR = await BindSequenceBuiltinArgumentsAsync(builtin, metadata, args, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (boundR.IsError) return boundR.Error;
        if (boundR.Value.ArgumentView is { } argumentView)
            return await EvalArgumentViewBuiltinAsync(builtin, argumentView, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (boundR.Value.RetainedSlice is { } retainedSlice)
            return await EvalRetainedCollectorBuiltin(builtin, metadata, boundR.Value.SuffixArgs, retainedSlice, ctx, asynchronous: true).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        // POSITIONS READ ON DEMAND (issue #204) — see the synchronous twin.
        if (boundR.Value.Positions is { } positions)
            return await EvalPositionalBuiltin(builtin, metadata, boundR.Value.SuffixArgs, positions, ctx, valEnv, asynchronous: true).ConfigureAwait(FoldTrampoline.CaptureFoldContext);

        // An ordinary call: the view, slice and position routes have returned above.
        var (preparedInput, suffixArgs, _, _) = boundR.Value;
        // The callback arm iterates these items through a CollectionIterationItems view made in the arm.
        var collectionItems = preparedInput.FlattenedItems;

        // `contains` and `distinct` compare WHOLE values (issue #204) — see the synchronous twin.
        if (builtin is BuiltinId.@contains or BuiltinId.@distinct && ctx.Budget.HasLazyLists)
        {
            var comparedR = await MaterializeComparedOperands(builtin, preparedInput, suffixArgs, ctx, asynchronous: true).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            if (comparedR.IsError) return comparedR.Error;
            (preparedInput, suffixArgs) = comparedR.Value;
        }

        // Only the callback-driven builtin left on this route (reduce) awaits. Every other builtin
        // is the synchronous ApplyValueSequenceBuiltinCounted, shared with the synchronous twin.
        switch (builtin)
        {
            case BuiltinId.@reduce:
                {
                    // `initial` is a DEFERRED control: binding retained the supplied computation
                    // undemanded, and the fold demands it when it reaches its start.
                    var initialR = ExpectPreparedDeferredSuffixArg(builtin, metadata.SuffixArgs, suffixArgs, 1);
                    if (initialR.IsError) return initialR.Error;
                    // An empty collection demands the start once and returns its value; the fold
                    // finishes without projecting the reducer.
                    if (collectionItems.Count == 0)
                        return await EvalReduceInitialAsync(initialR.Value, metadata.SuffixArgs[1], ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);

                    // META-S3-0b: the ONE synchronous slot projection; its awaited outcome is consumed by the async resolution.
                    var stepR = await ExpectPreparedAlgorithmSuffixArgAsync(builtin, metadata.SuffixArgs, suffixArgs, 0, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                    if (stepR.IsError) return stepR.Error;

                    return await EvalReduceCounted(
                        new CollectionIterationItems(collectionItems),
                        stepR.Value,
                        initialR.Value,
                        metadata.SuffixArgs[1],
                        ctx,
                        valEnv,
                        asynchronous: true).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                }

            default:
                return ApplyValueSequenceBuiltinCounted(builtin, metadata.SuffixArgs, preparedInput, suffixArgs, args.Count, ctx);
        }
    }

    // ── Callback twins ──────────────────────────────────────────────────────

    /// <summary>MIRROR OF <see cref="EvalResolvedCallbackCallCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalResolvedCallbackCallCountedAsync(
        Algorithm callee,
        IReadOnlyList<CountedResult> args,
        EvalCtx ctx,
        ValEnv valEnv,
        string calleeName = "conditional")
    {
        // MIRROR — a callback that is an alias is its target, before the invocation charge.
        if (callee is Algorithm.Alias)
            return await EvalAliasCallbackCallCountedAsync(callee, args, ctx, valEnv, calleeName).ConfigureAwait(FoldTrampoline.CaptureFoldContext);

        // Charged dynamic invocation boundary — the single callback dispatch chokepoint.
        // TWIN-ONLY (intentional difference from the synchronous mirror): see StackHop.
        if (StackHop.HostStackIsLow()) await new StackHop();
        if (ctx.Budget.TryEnterInvocation() is { } limitError)
            return limitError;

        try
        {
            return await EvalResolvedCallbackCallCountedCoreAsync(callee, args, ctx, valEnv, calleeName).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        }
        finally
        {
            ctx.Budget.ExitInvocation();
        }
    }

    /// <summary>MIRROR OF <see cref="EvalResolvedCallbackCallCountedCore"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalResolvedCallbackCallCountedCoreAsync(
        Algorithm callee,
        IReadOnlyList<CountedResult> args,
        EvalCtx ctx,
        ValEnv valEnv,
        string calleeName)
    {
        return await EvalNeedCallbackBody(callee, args, ctx, valEnv, calleeName, asynchronous: true).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
    }

    /// <summary>MIRROR OF <see cref="EvalSequenceCallbackCallCounted"/> — keep in lock-step.</summary>
    private static ValueTask<EvalResult<CountedResult>> EvalSequenceCallbackCallCountedAsync(
        Algorithm callee,
        CountedResult item,
        EvalCtx ctx,
        ValEnv valEnv,
        string calleeName = "conditional")
        => EvalResolvedCallbackCallCountedAsync(callee, [CountedSequenceCallbackItem(item)], ctx, valEnv, calleeName);

    // ── map/filter/reduce twins ─────────────────────────────────────────────

    /// <summary>MIRROR OF <see cref="EvalReduceInitial"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalReduceInitialAsync(
        VariadicCallItem initial,
        SequenceBuiltinSuffixArgDescriptor descriptor,
        EvalCtx ctx,
        ValEnv valEnv)
        => ReduceInitialValue(descriptor, await DemandSequenceBuiltinCallItemValueAsync(initial, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext));

    /// <summary>
    /// MIRROR OF <see cref="EvalFilterPredicateTruth"/> — keep in lock-step (the
    /// synchronous plain callback wrapper is the counted twin's value projection).
    /// </summary>
    private static async ValueTask<EvalResult<bool>> EvalFilterPredicateTruthAsync(
        Algorithm predicateAlg,
        CountedResult item,
        int index,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        var predicateCountedR = await EvalSequenceCallbackCallCountedAsync(
            predicateAlg, item, ctx, valEnv, FilterPredicateFrameName).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        var predicateR = WithFilterItemCtx(
            item.Value,
            index,
            ctx,
            predicateCountedR.IsError
                ? EvalResult<Result>.Err(predicateCountedR.Error)
                : EvalResult<Result>.Ok(predicateCountedR.Value.Value));
        if (predicateR.IsError)
            return predicateR.Error;

        // MIRROR of EvalFilterPredicateTruth: the predicate must return a Boolean value.
        var truth = predicateR.Value.AsBool();
        if (truth is null)
            return new EvalError.TypeMismatch(BooleanRequiredMessage("filter predicate result", predicateR.Value));

        return EvalResult<bool>.Ok(truth.Value);
    }

    // ── Loop twins ──────────────────────────────────────────────────────────

    /// <summary>
    /// MIRROR OF <see cref="EvalDotCallCounted"/> — keep in lock-step. The sequence
    /// pipeline attempt is omitted under the async strategy pinning (see
    /// <see cref="ThrowIfAsyncStrategyPinningViolated"/>).
    /// </summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalDotCallCountedAsync(
        Expr.DotCall dotCall,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        ThrowIfAsyncStrategyPinningViolated(ctx);

        var target = dotCall.Target;
        var name = dotCall.Name;
        var argsOpt = dotCall.Args;

        // META-S3-0b: receiver navigation can project a parameter's cell — resolved asynchronously.
        var navigated = await ResolveDotReceiverAsync(target, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (navigated.IsError && !IsAbsentIdentity(navigated.Error))
            return navigated.Error;
        var targetAlg = navigated.IsError ? null : navigated.Value.Receiver;
        var receiverIsStructuralMember = navigated.IsOk && navigated.Value.IsStructuralMember;

        // MIRROR — ONE structural lookup decides the route (SelectDotEdge); a member named `string` wins too.
        if (SelectDotEdge(dotCall, targetAlg, ctx, out var route, out var prop) is { } selectionError)
            return selectionError;

        if (route == DotEdgeRoute.Member)
        {
            var wired = ChildOfInContext(targetAlg!, prop!.Value, ctx);
            // MIRROR — a member that is an alias is read and called as its target.
            if (wired is Algorithm.Alias)
                return MarkNestedMemberInvocationOutput(await EvalAliasMemberCountedAsync(targetAlg!, prop, wired, argsOpt, name, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
            // MIRROR — a member read with NO argument list is the ONE structural member read.
            if (argsOpt is null)
                return await EvalStructuralMemberReadAsync(targetAlg!, prop, wired, name, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);

            // MIRROR — CACHE-PUB-1: a possibly zero-supply member call names the selected member binding.
            if (MayFormZeroSupply(argsOpt) && TakesOriginDispatch(wired))
                return MarkNestedMemberInvocationOutput(await EvalOriginCallCountedAsync(CalleeOrigin.Bound(targetAlg!, prop), wired, argsOpt, ctx, valEnv,
                    CallDiagnosticName.FromKnown(name)).ConfigureAwait(FoldTrampoline.CaptureFoldContext));

            return MarkNestedMemberInvocationOutput(await EvalResolvedCallCountedAsync(
                wired,
                argsOpt,
                ctx,
                valEnv,
                CallDiagnosticName.FromKnown(name)).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
        }

        // MIRROR — a structural miss: the intrinsics, or the extension call.
        switch (route)
        {
            case DotEdgeRoute.StringIntrinsic:
            {
                if (await RejectDotStringIntrinsicArgumentsAsync(argsOpt, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext) is { } arityRejection)
                    return arityRejection;
                Result value;
                if (targetAlg is null)
                {
                    // The synchronous twin evaluates the value-only target with plain
                    // Eval; the counted twin's value projection is the same value.
                    var valCountedR = await EvalCountedAsync(target, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                    if (valCountedR.IsError) return NestMissingOutput(valCountedR.Error);
                    value = valCountedR.Value.Value;
                }
                else if (targetAlg is Algorithm.Alias)
                {
                    // MIRROR — the `.string` receiver is judged on the alias's target.
                    return await EvalAliasDotStringCountedAsync(target, targetAlg, receiverIsStructuralMember, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                }
                else
                {
                    var val = NestMissingOutput(await EvalDotStringReceiverAlgOutputAsync(target, targetAlg, receiverIsStructuralMember, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
                    if (val.IsError) return val.Error;
                    value = val.Value;
                }
                var outR = ResultToString(ctx, value);
                if (outR.IsError) return outR.Error;
                return EvalResult<CountedResult>.Ok(new CountedResult(outR.Value, outR.Value.ValueCount()));
            }
            case DotEdgeRoute.InvokeIntrinsic:
                return targetAlg is null
                    ? await EvalDotInvokeValueReceiverCountedAsync(dotCall, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext)
                    : await EvalDotInvokeIntrinsicCountedAsync(dotCall, targetAlg, receiverIsStructuralMember, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            case DotEdgeRoute.ArgumentsIntrinsic:
                return targetAlg is null
                    ? await EvalDotArgumentsValueReceiverCountedAsync(dotCall, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext)
                    : await EvalDotArgumentsIntrinsicCountedAsync(dotCall, targetAlg, receiverIsStructuralMember, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            case DotEdgeRoute.AlgorithmIntrinsic:
                return targetAlg is null
                    ? await EvalDotAlgorithmValueReceiverCountedAsync(dotCall, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext)
                    : await EvalDotAlgorithmIntrinsicCountedAsync(dotCall, targetAlg, receiverIsStructuralMember, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            default:
                return await CallLexicalWithReceiverCountedAsync(dotCall, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        }
    }

    /// <summary>MIRROR OF <see cref="EvalDotReferenceIntrinsicReceiver"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<Result>> EvalDotReferenceIntrinsicReceiverAsync(
        Expr.DotCall dotCall, Algorithm targetAlg, bool receiverIsStructuralMember, EvalCtx ctx, ValEnv valEnv)
    {
        Algorithm? demandAlg = null;
        if (targetAlg is Algorithm.Alias alias)
        {
            var terminal = await ResolveAliasValueTerminalAsync(alias, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            if (terminal.IsError) return terminal.Error;
            demandAlg = terminal.Value.Algorithm;
        }
        return NestMissingOutput(await EvalDotStringReceiverAlgOutputAsync(dotCall.Target, targetAlg, receiverIsStructuralMember, ctx, valEnv, demandAlg).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
    }

    /// <summary>MIRROR OF <see cref="EvalDotArgumentsIntrinsicCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalDotArgumentsIntrinsicCountedAsync(
        Expr.DotCall dotCall, Algorithm targetAlg, bool receiverIsStructuralMember, EvalCtx ctx, ValEnv valEnv)
    {
        if (RejectDotArgumentsIntrinsicArguments(dotCall.Args) is { } rejection)
            return rejection;
        var receiver = await EvalDotReferenceIntrinsicReceiverAsync(dotCall, targetAlg, receiverIsStructuralMember, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        return receiver.IsError ? receiver.Error : ArgumentsOfCallReferenceValue(receiver.Value, ctx);
    }

    /// <summary>MIRROR OF <see cref="EvalDotArgumentsValueReceiverCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalDotArgumentsValueReceiverCountedAsync(Expr.DotCall dotCall, EvalCtx ctx, ValEnv valEnv)
    {
        if (RejectDotArgumentsIntrinsicArguments(dotCall.Args) is { } rejection)
            return rejection;
        // The synchronous twin evaluates the value-only target with plain Eval; the counted twin's
        // value projection is the same value.
        var receiver = NestMissingOutput(await EvalCountedAsync(dotCall.Target, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
        return receiver.IsError ? receiver.Error : ArgumentsOfCallReferenceValue(receiver.Value.Value, ctx);
    }

    /// <summary>MIRROR OF <see cref="RejectDotInvokeIntrinsicArguments"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalError?> RejectDotInvokeIntrinsicArgumentsAsync(OutputBundle? argsOpt, EvalCtx ctx, ValEnv valEnv)
        => argsOpt is null
            ? new EvalError.IllegalInEval(InvokeRequiresArgumentListMessage)
            : await RejectDotStringIntrinsicArgumentsAsync(argsOpt, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);

    /// <summary>MIRROR OF <see cref="EvalDotInvokeIntrinsicCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalDotInvokeIntrinsicCountedAsync(
        Expr.DotCall dotCall, Algorithm targetAlg, bool receiverIsStructuralMember, EvalCtx ctx, ValEnv valEnv)
    {
        if (await RejectDotInvokeIntrinsicArgumentsAsync(dotCall.Args, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext) is { } rejection)
            return rejection;
        var receiver = await EvalDotReferenceIntrinsicReceiverAsync(dotCall, targetAlg, receiverIsStructuralMember, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        return receiver.IsError ? receiver.Error : await InvokeCallReferenceValueAsync(receiver.Value, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
    }

    /// <summary>MIRROR OF <see cref="EvalDotInvokeValueReceiverCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalDotInvokeValueReceiverCountedAsync(Expr.DotCall dotCall, EvalCtx ctx, ValEnv valEnv)
    {
        if (await RejectDotInvokeIntrinsicArgumentsAsync(dotCall.Args, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext) is { } rejection)
            return rejection;
        // The synchronous twin evaluates the value-only target with plain Eval; the counted twin's
        // value projection is the same value.
        var receiver = NestMissingOutput(await EvalCountedAsync(dotCall.Target, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
        return receiver.IsError ? receiver.Error : await InvokeCallReferenceValueAsync(receiver.Value.Value, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
    }

    /// <summary>MIRROR OF <see cref="CallLexicalWithReceiverCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> CallLexicalWithReceiverCountedAsync(
        Expr.DotCall dotCall,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        // Stored-fallback consumption — see CallLexicalWithReceiverCounted. DOT-CALL
        // PASSES A VALUE: the receiver is the ordinary first argument of `F(R, args)`.
        if (dotCall.EffectiveLexicalFallback is not Expr.Resolve(var fallbackName))
            return await CallLexicalFallbackCalleeWithReceiverCountedAsync(dotCall, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);

        // META-S3-2: the fallback name may be a runtime-target alias, whose CALLABLE is awaited.
        var calleeR = await ResolveAsync(ctx, (fallbackName, ctx), static state => ResolveNamedAlgorithm(state.fallbackName, span: null, state.ctx)).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (calleeR.IsError) return calleeR.Error;
        return await EvalResolvedCallCountedAsync(
            calleeR.Value,
            BuildLexicalReceiverCallArgs(dotCall.Target, dotCall.Args),
            ctx,
            valEnv,
            CallDiagnosticName.FromKnown(fallbackName)).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
    }

    /// <summary>
    /// MIRROR OF <see cref="CallLexicalFallbackCalleeWithReceiverCounted"/> — keep in
    /// lock-step. (The synchronous twin's NoInlining attribute serves the native
    /// stack-margin calibration of the recursive dot-chain frame; an async twin's logic
    /// lives in its state machine's MoveNext and is not subject to that inlining
    /// concern.)
    /// </summary>
    private static async ValueTask<EvalResult<CountedResult>> CallLexicalFallbackCalleeWithReceiverCountedAsync(
        Expr.DotCall dotCall,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        // META-S3-0b: a parameter fallback projects its cell — resolved asynchronously.
        var calleeR = await ResolveAsync(ctx, (dotCall.EffectiveLexicalFallback, ctx), static state => ResolveAlg(state.EffectiveLexicalFallback, state.ctx)).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (calleeR.IsError) return calleeR.Error;
        return await EvalResolvedCallCountedAsync(
            calleeR.Value,
            BuildLexicalReceiverCallArgs(dotCall.Target, dotCall.Args),
            ctx,
            valEnv,
            CallDiagnosticName.FromKnown(dotCall.Name)).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
    }

    /// <summary>MIRROR OF <see cref="EvalDotStringReceiverAlgOutput"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<Result>> EvalDotStringReceiverAlgOutputAsync(
        Expr target,
        Algorithm targetAlg,
        bool receiverIsStructuralMember,
        EvalCtx ctx,
        ValEnv valEnv,
        Algorithm? demandAlg = null)
    {
        // A parameter bound to a supplied cell is a VALUE demand of that cell, reported as the
        // written argument reports it, before (and instead of) the zero-argument law — see the
        // synchronous twin.
        if (target is Expr.Param(var needName) && LookupNeed(ParameterContext(needName, ctx, ref valEnv).NeedEnv, needName) is not null)
            return ProjectCountedValue(await EvalParamCountedAsync(needName, target.Span, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext));

        // Every other receiver is demanded for its VALUE with zero arguments through the ONE
        // law — see the synchronous twin (an alias receiver is judged on its VALUE terminal's algorithm).
        if (ZeroArgumentValueDemandError(target, demandAlg ?? targetAlg) is { } rejection)
            return rejection;

        // The accepted receiver is READ exactly as a value position reads it — see the
        // synchronous twin.
        switch (target)
        {
            case Expr.Param(var name):
                // MIRROR OF the synchronous twin: the ordinary value-position parameter read (a
                // parameter with a supplied cell returned above): its counted or bound value, and
                // BadArity for a binding that has only an algorithm channel, which is never evaluated.
                return ProjectCountedValue(await EvalParamCountedAsync(name, target.Span, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext));

            case Expr.Resolve(var name):
                return await EvalDotStringLexicalPropertyReceiverAsync(target, name, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);

            case Expr.DotCall edge when receiverIsStructuralMember:
                return await EvalDotStringStructuralMemberReceiverAsync(edge, targetAlg, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);

            default:
                return await EvalZeroArgumentDemandOutputAsync(targetAlg, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        }
    }

    /// <summary>MIRROR OF <see cref="EvalDotStringLexicalPropertyReceiver"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<Result>> EvalDotStringLexicalPropertyReceiverAsync(
        Expr target,
        string name,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        if (ctx.CallStack.Count == 0)
            return new EvalError.UnknownName(name) { Span = target.Span };

        var resolvedR = await ResolveAsync(ctx, (owner: ctx.CallStack[0], name, ctx), static state => LookupLexicalNoted(state.owner, state.name, state.ctx)).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (resolvedR.IsError)
            return AtSpanIfMissing(resolvedR.Error, target.Span);

        // MIRROR — a receiver reached THROUGH an alias reads its VALUE terminal.
        if (resolvedR.Value.ResolvedAlgorithm is Algorithm.Alias)
            return await EvalAliasDotStringLexicalReceiverAsync(target, resolvedR.Value, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);

        // TWIN-ONLY (intentional difference from the synchronous mirror): see StackHop.
        if (StackHop.HostStackIsLow()) await new StackHop();
        if (TryEnterArgumentEvaluationLevel(ctx, out var level) is { } limitError)
            return limitError;

        using (level)
        {
            return ProjectCountedValue(await EvalZeroArgPropertyAccessCountedAsync(resolvedR.Value, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
        }
    }

    /// <summary>MIRROR OF <see cref="EvalDotStringStructuralMemberReceiver"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<Result>> EvalDotStringStructuralMemberReceiverAsync(
        Expr.DotCall edge,
        Algorithm targetAlg,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        // META-S3-0b: the container's re-navigation goes through the async resolution adapter
        // too, so its correctness follows from the general rule (an awaited outcome is consumed
        // or replayed), not from an earlier navigation having completed the same projection.
        var navigated = await ResolveDotReceiverAsync(edge.Target, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (navigated.IsOk && LookupPropBinding(navigated.Value.Receiver, edge.Name, ctx.Budget) is { } member)
        {
            // TWIN-ONLY (intentional difference from the synchronous mirror): see StackHop.
            if (StackHop.HostStackIsLow()) await new StackHop();
            if (TryEnterArgumentEvaluationLevel(ctx, out var level) is { } limitError)
                return limitError;

            using (level)
            {
                if (ChildOfInContext(navigated.Value.Receiver, member.Value, ctx) is Algorithm.Alias memberAlias)
                {
                    var terminal = await ResolveAliasValueTerminalAsync(memberAlias, ctx, member).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                    return terminal.IsError
                        ? terminal.Error
                        : ProjectCountedValue(await ReadAliasTerminalCountedAsync(terminal.Value, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
                }

                return ProjectCountedValue(await EvalZeroArgPropertyAccessCountedAsync(
                    navigated.Value.Receiver,
                    member,
                    ZeroArgPropertyAccessKind.CountedStructural,
                    TryGetFlatBinderUserEquivalent(targetAlg) ?? targetAlg,
                    ctx,
                    valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
            }
        }

        return await EvalResolvedAlgOutputForValueDemandAsync(targetAlg, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
    }

    // ── Sequence-join twins ─────────────────────────────────────────────────

    /// <summary>MIRROR OF <see cref="EvalSequenceConstructCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalSequenceConstructCountedAsync(
        Expr expr,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        var leaves = SequenceConstructLeaves(expr);
        var items = new List<Result>();
        // MIRROR OF the sync join: stream shared-AST occurrences and bound plain leaves too.
        TransientSupply bound = new() { HasExpansion = true };

        foreach (var leaf in leaves)
        {
            if (leaf is Expr.SequenceSpread)
            {
                // A spread leaf supplies exactly the spread EXPRESSION's items, read
                // back like a spread output row (see the synchronous twin).
                var spreadR = await EvalCountedAsync(leaf, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                // MIRROR: a leaf is a SUBORDINATE computation of the join (Q-36).
                if (spreadR.IsError) return NestMissingOutput(spreadR.Error);

                AddCountedTopLevelValuesBounded(items, spreadR.Value, ctx.Budget, ref bound, expansion: true);
                continue;
            }

            // The synchronous twin evaluates the leaf with plain Eval; the counted
            // twin's value projection is the same value.
            var valueR = await EvalCountedAsync(leaf, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            if (valueR.IsError) return NestMissingOutput(valueR.Error);

            if (valueR.Value.Value.ValueCount() != 0)
                AddSlotBounded(items, valueR.Value.Value, ctx.Budget, ref bound);
        }

        // SEC-01: an overflowed join was formed count-only; its reservation refuses the full size.
        if ((bound.Overflowed ? ReserveCollection(ctx, bound.Total) : ReserveSequenceCapture(ctx, items.Count)) is { } sequenceLimitError)
            return sequenceLimitError;

        var value = CombineOutputSlots(items);
        return EvalResult<CountedResult>.Ok(new CountedResult(
            value,
            value.ValueCount()));
    }

    /// <summary>MIRROR OF <see cref="EvalSequenceSpreadOperandValue"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<Result>> EvalSequenceSpreadOperandValueAsync(
        Expr expr,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        if (expr is Expr.Capture(var captureBody))
        {
            var captureSpan = PreferExpressionSpan(expr.Span, captureBody);
            var captureR = WithSpan(captureSpan, await EvalCaptureValueAsync(captureBody, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
            if (captureR.IsError)
                return SpreadOperandFailure(expr, captureSpan, captureR.Error);

            return captureR;
        }

        if (expr is Expr.AlgorithmExpr(var alg))
        {
            if (alg is Algorithm.Alias)
                return await EvalAliasSpreadOperandValueAsync(expr, alg, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);

            var wired = WireToCaller(ctx, alg);
            var blockSpan = PreferExpressionSpan(expr.Span, wired.Output);
            // See the synchronous twin: a spread operand is a zero-argument value demand.
            if (ZeroArgumentValueDemandRejection(ZeroArgumentDemandShape.Block, name: null, blockSpan, wired) is { } rejection)
                return rejection;

            var blockR = await EvalZeroArgumentDemandOutputAsync(wired, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            if (blockR.IsError)
                return SpreadOperandFailure(expr, blockSpan, blockR.Error);

            return blockR;
        }

        // The synchronous twin evaluates the operand with plain Eval; the counted
        // twin's value projection is the same value.
        var outputR = await EvalCountedAsync(expr, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (outputR.IsError)
            return SpreadOperandFailure(expr, expr.Span, outputR.Error);

        return EvalResult<Result>.Ok(outputR.Value.Value);
    }

    /// <summary>MIRROR OF <see cref="EvalSequenceSpreadCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalSequenceSpreadCountedAsync(
        Expr expr,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        var operand = PeelSpreadLayers(expr, out var layers);
        var operandR = await EvalSequenceSpreadOperandValueAsync(operand, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (operandR.IsError) return operandR.Error;
        var opened = await OpenSpreadLayers(operandR.Value, layers, expr, ctx, transportView: false, asynchronous: true).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        return opened.Items;
    }
}
