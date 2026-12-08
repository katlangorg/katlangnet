using System.Runtime.CompilerServices;
using System.Runtime.ExceptionServices;
using KatLang.Evaluation.Caching;

namespace KatLang.Evaluation;

/// <summary>
/// Run-scoped mutable evaluation state: the single place where one evaluation run's
/// dynamic depth, consumed steps, materialized item slots, materialized string units,
/// and random stream (<see cref="RandomSource"/>) live.
///
/// <para>Exactly one instance is created per top-level run and shared by reference
/// through every copied <c>EvalCtx</c>, so nested calls, callbacks, properties, loops,
/// and the engine's reads of the root's <c>MinDecimalPlaces</c> and <c>MaxDecimalPlaces</c>
/// source settings all charge the same budget, draw
/// from the same random stream, and none of them can reset either. It is never static,
/// never global, and never reused across independent runs, so two runs — including
/// concurrent runs that share one <see cref="RunOptions"/> or
/// <see cref="EvaluationLimits"/> instance — always start with fresh counters and a
/// fresh stream. Thread safety is by isolation: one budget belongs to one run, evaluator
/// access to it is sequential, and although an async continuation may resume the run on
/// a different thread, no two operations of one run ever mutate it concurrently.</para>
///
/// <para>The budget is also the run's cooperative HOST-CANCELLATION observation surface:
/// every chokepoint method observes the run's <see cref="CancellationToken"/> via
/// <see cref="ObserveCancellation"/> before touching any counter, so cancellation reaches
/// exactly the places every unbounded execution shape must already pass through — with no
/// parallel checkpoint system and no dependence on which opt-in limits are configured.
/// See <see cref="ObserveCancellation"/> for the contract.</para>
///
/// <para><b>LIMITS OBSERVE A RUN; THEY NEVER CHOOSE HOW IT RUNS (Q-09b).</b> The budget holds
/// only the EFFECTIVE thresholds — an unconfigured cumulative budget is the same
/// <see cref="long.MaxValue"/> threshold as one configured to <see cref="long.MaxValue"/>, and
/// a per-value ceiling configured to its default is the default — and exposes no "was this
/// limit configured" fact, so nothing can select an execution strategy from the
/// configuration. Every execution strategy charges every counter here at the SAME logical
/// points (the planned loops and the fused sequence pipeline charge exactly what the generic
/// evaluation they replace charges — <c>LoopOptimizer</c>, <c>SequencePipelineOptimizer</c>),
/// so a limit that is reached gives the same verdict, at the same point, on every strategy,
/// and a limit that is not reached changes nothing.</para>
/// </summary>
internal sealed class EvaluationBudget
{
    private readonly int _maxDepth;
    private readonly int _maxLoopNesting;
    private readonly long _maxSteps;
    private readonly int _maxCollectionItems;
    private readonly long _maxMaterializedItems;
    private readonly int _maxStringLength;
    private readonly long _maxMaterializedStringChars;
    private readonly CancellationToken _cancellationToken;
    private int _depth;
    private int _activeLoops;
    private long _steps;
    private long _materializedItems;
    private int _peakTransientExpansion;
    private long _materializedStringChars;

    private EvalError? _terminalFailure;
    private ExceptionDispatchInfo? _requiredSourceCancellation;

    // A reference may outlive the stack frame through internal caches/test seams, but its
    // computations may not outlive the owning run. Every run entry closes this lifetime on
    // success, failure and exception; cancellation and retained source failures keep precedence.
    private bool _runEnded;
    internal bool RunEnded => Volatile.Read(ref _runEnded);
    internal void EndRun() => Volatile.Write(ref _runEnded, true);

    // META-S3-0b: whether this run executes on the async twin family. A RUNTIME CALLABLE
    // projection observed synchronously in such a run, outside a non-initiating observation, is
    // a missing async resolution site (NeedCell fails loud).
    internal bool IsAsynchronousRun { get; private set; }
    internal void MarkAsynchronousRun() => IsAsynchronousRun = true;

    // META-S3-0b: whether any cell of this run has a RUNTIME CALLABLE projection. Until one
    // exists, no resolver can reach a pending runtime projection or VALUE (identity resolution
    // demands no VALUE), so asynchronous resolution and non-initiating observations run the
    // synchronous resolver directly, with no observation scope.
    private bool _hasRuntimeProjections;
    internal bool HasRuntimeProjections => Volatile.Read(ref _hasRuntimeProjections);
    internal void NoteRuntimeProjection() => Volatile.Write(ref _hasRuntimeProjections, true);

    // Test observation only: how many pending operations this run's asynchronous resolutions
    // awaited before retrying their resolver (Evaluator.ResolveAsync).
    private long _resolutionRetries;
    internal long ResolutionRetries => Interlocked.Read(ref _resolutionRetries);
    internal void NoteResolutionRetry() => Interlocked.Increment(ref _resolutionRetries);

    // Test observation only: the alias-chase WORK of this run (Evaluator.ChaseAlias) — every alias step a chase
    // visited, every `.Algorithm` route decision navigated (on a chase's stack or by IsAlgorithmIntrinsicRoute)
    // or reused from its settled decision, and every parked chase a ResolveAsync retry resumed — so a chain can
    // be pinned to work linear in its links.
    private long _aliasChaseVisits;
    internal long AliasChaseVisits => Interlocked.Read(ref _aliasChaseVisits);
    internal void NoteAliasChaseVisit() => Interlocked.Increment(ref _aliasChaseVisits);

    // Test observation only: how many parked alias chases a ResolveAsync retry resumed successfully
    // (Evaluator.AliasChaseMachine.TryResume returned true). ResolutionRetries counts every retry,
    // including the ones that walk the chase afresh.
    private int _parkedChaseResumes;
    internal int ParkedChaseResumes => Volatile.Read(ref _parkedChaseResumes);
    internal void NoteParkedChaseResume() => Interlocked.Increment(ref _parkedChaseResumes);

    /// <summary>Pending recorder for the engine's root output. The root's row loop claims and clears it
    /// on entry, before evaluating any row or nested body.</summary>
    internal RootOutputRowRecorder? RootOutputRows { get; set; }

    internal EvalError? CheckContinuation()
    {
        if (_carriesHostTermination) return CheckContinuationCarried();
        Volatile.Read(ref _requiredSourceCancellation)?.Throw();
        _cancellationToken.ThrowIfCancellationRequested();
        return _terminalFailure;
    }

    // ── Host termination carried by value (the asynchronous twin run boundary) ──────────────────────
    //
    // A run ended by its host ends with an EXCEPTION at the public entry point: the host operation's
    // own exception object, or OperationCanceledException carrying the token that was cancelled. That
    // contract is unchanged. What an asynchronous twin run changes is the TRANSPORT between the place
    // where the exception arises and the entry point. Thrown through the twins, the exception crosses
    // about twenty `async ValueTask` frames per KatLang call level, and each of them freezes the
    // exception's accumulated stack trace and restores it into the frame that awaits it: one host
    // failure or one cancellation cost time and memory QUADRATIC in the evaluation depth (727 MB at
    // depth 120, and a cancelled runaway loop recursion that never returned).
    //
    // Inside the boundary an asynchronous twin run opens (Evaluator.Run*Async, the twin path) the
    // exception is therefore retained here ONCE, where it arises, and the run's marker
    // (EvalError.HostTermination) travels upward as an ordinary failed result. The boundary rethrows
    // the retained exception with its dispatch information. Three rules keep the outcome the one a
    // thrown exception produced:
    //   - FIRST OUTCOME WINS. The first retained exception is the run's outcome; a later one never
    //     replaces it, and a retained resource limit never outranks it (as a thrown exception never
    //     lost to an error value).
    //   - TERMINAL. Every chokepoint answers with the marker from then on, so no expression, call,
    //     loop round, host operation, random draw or tick runs after it, and a consumer that inspects
    //     a failure and continues is stopped at its next chokepoint.
    //   - SAME STORED STATE. A need cell or an invocation plan whose computation ends with the marker
    //     records the retained ExceptionDispatchInfo exactly as it records a thrown exception
    //     (stored, never published, never restarted).
    // The synchronous route, a run prepared below the entry points (a hand-built budget), and
    // everything after the boundary has closed keep throwing: there the native unwind is linear and
    // nothing would rethrow a carried exception.
    private ExceptionDispatchInfo? _hostTermination;
    private volatile bool _carriesHostTermination;

    /// <summary>
    /// Whether this run currently carries host exceptions and host cancellation BY VALUE: true only
    /// between <see cref="OpenHostTerminationBoundary"/> and
    /// <see cref="CloseHostTerminationBoundary"/> of an asynchronous twin run's entry point.
    /// </summary>
    internal bool CarriesHostTermination => _carriesHostTermination;

    /// <summary>Opened by the asynchronous twin run's entry point, before any evaluation.</summary>
    internal void OpenHostTerminationBoundary() => _carriesHostTermination = true;

    /// <summary>
    /// Closed by that entry point on EVERY exit of its evaluation, before
    /// <see cref="RethrowHostTermination"/>: from here on the run throws again, as it did before the
    /// boundary existed, so nothing can receive a marker no boundary would rethrow.
    /// </summary>
    internal void CloseHostTerminationBoundary() => _carriesHostTermination = false;

    /// <summary>
    /// THE PUBLIC RETHROW BOUNDARY: rethrows the run's retained host exception or cancellation — the
    /// original object, with the stack trace it had where it was retained — and does nothing for a
    /// run its host never ended. Whatever result the evaluation returned is irrelevant once an
    /// exception is retained.
    /// </summary>
    internal void RethrowHostTermination() => Volatile.Read(ref _hostTermination)?.Throw();

    /// <summary>
    /// Retains <paramref name="error"/> as the run's host termination unless one is already
    /// retained, and returns the marker the caller propagates instead of throwing. Called only from a
    /// <c>catch</c> whose filter read <see cref="CarriesHostTermination"/>; outside the boundary the
    /// exception is rethrown unchanged, never swallowed.
    /// </summary>
    internal EvalError RetainHostTermination(Exception error)
    {
        if (!_carriesHostTermination)
            ExceptionDispatchInfo.Throw(error);
        if (Volatile.Read(ref _hostTermination) is null)
            Interlocked.CompareExchange(ref _hostTermination, ExceptionDispatchInfo.Capture(error), null);
        return EvalError.HostTermination.Marker;
    }

    /// <summary>
    /// The retained exception a need cell or an invocation plan STORES when its computation ended
    /// with the run's marker, or <c>null</c> for every other failure: the stored state is then the
    /// one a thrown exception leaves.
    /// </summary>
    internal ExceptionDispatchInfo? StoredHostTermination(EvalError error)
        => error.IsHostTermination ? Volatile.Read(ref _hostTermination) : null;

    /// <summary>
    /// The marker, when <paramref name="stored"/> is this run's own retained exception and the
    /// boundary is open; otherwise <c>null</c> and the caller rethrows what it stored. A different
    /// stored exception is never converted: it is an unexpected failure and stays loud.
    ///
    /// <para>One exception is ADOPTED here as the run's outcome when none is retained yet: a
    /// cancellation carrying this run's token, thrown while that token is cancelled. It comes from
    /// a caller that observes the token directly and has no failure to return (a clause family's
    /// preparation, a value walk's checkpoint). The run is cancelled either way — every chokepoint
    /// would report it next — and the thrown object is the first one, so it is the outcome a
    /// thrown exception delivers; from here it travels by value.</para>
    /// </summary>
    internal EvalError? CarriedHostTermination(ExceptionDispatchInfo stored)
    {
        if (!_carriesHostTermination) return null;
        var retained = Volatile.Read(ref _hostTermination);
        if (retained is null
            && stored.SourceException is OperationCanceledException cancelled
            && cancelled.CancellationToken == _cancellationToken
            && _cancellationToken.IsCancellationRequested)
        {
            retained = Interlocked.CompareExchange(ref _hostTermination, stored, null) ?? stored;
        }

        return retained is not null && ReferenceEquals(retained.SourceException, stored.SourceException)
            ? EvalError.HostTermination.Marker
            : null;
    }

    // A synchronous helper may observe the token while an async evaluator is calling it.
    // Its immediate caller can return a failure, before any recursive twin frame unwinds.
    internal bool CarriesCancellation(OperationCanceledException error)
        => _carriesHostTermination && error.CancellationToken == _cancellationToken
            && _cancellationToken.IsCancellationRequested;

    /// <summary>
    /// Observes <paramref name="token"/> — a need cell's own token at its observation entry, or the
    /// run's after an awaited host operation. Not cancelled: <c>null</c>. Cancelled: throws
    /// <see cref="OperationCanceledException"/> carrying that token, or, inside the boundary, retains
    /// that exception and returns the marker.
    /// </summary>
    internal EvalError? ObserveToken(CancellationToken token)
    {
        if (!token.IsCancellationRequested) return null;
        if (!_carriesHostTermination) token.ThrowIfCancellationRequested();
        return RetainCancellation(token);
    }

    private EvalError? CheckContinuationCarried()
    {
        // The chokepoints' order, with the run's first retained exception ahead of everything.
        if (Volatile.Read(ref _hostTermination) is not null) return EvalError.HostTermination.Marker;
        if (Volatile.Read(ref _requiredSourceCancellation) is { } source) return RetainHostTermination(source);
        if (_cancellationToken.IsCancellationRequested) return RetainCancellation(_cancellationToken);
        return _terminalFailure;
    }

    private EvalError RetainHostTermination(ExceptionDispatchInfo termination)
    {
        Interlocked.CompareExchange(ref _hostTermination, termination, null);
        return EvalError.HostTermination.Marker;
    }

    // The exception is created by the framework's own throw, caught in this frame: the object, its
    // message and its token are exactly those of a cancellation thrown at a chokepoint, and the
    // one throw is not repeated per evaluator frame.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private EvalError RetainCancellation(CancellationToken token)
    {
        if (Volatile.Read(ref _hostTermination) is null)
        {
            try
            {
                token.ThrowIfCancellationRequested();
            }
            catch (OperationCanceledException cancelled)
            {
                Interlocked.CompareExchange(ref _hostTermination, ExceptionDispatchInfo.Capture(cancelled), null);
            }
        }

        return EvalError.HostTermination.Marker;
    }

    // A caller that cannot return a failure (a value walk's cancellation checkpoint). Inside the
    // boundary it still throws, but only the run's FIRST exception: the one already retained, or
    // the cancellation it retains now.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void ObserveCancellationCarried()
    {
        if (Volatile.Read(ref _hostTermination) is null)
        {
            if (!_cancellationToken.IsCancellationRequested) return;
            RetainCancellation(_cancellationToken);
        }

        Volatile.Read(ref _hostTermination)!.Throw();
    }

    // A loader's source-processing token can differ from the evaluation token. Once required
    // source work observes its cancellation, a consumer cannot absorb it and continue the run.
    internal void RetainRequiredSourceCancellation(OperationCanceledException error)
        => Interlocked.CompareExchange(ref _requiredSourceCancellation, ExceptionDispatchInfo.Capture(error), null);

    internal EvalError RetainTerminal(EvalError error)
    {
        if (!error.IsResourceLimit) throw new ArgumentException("Expected a resource-limit failure.", nameof(error));
        return RetainTerminalCore(error);
    }

    // Required deferred compilation is source admission, not an ordinary recoverable VALUE
    // failure. Keep its diagnostic classification (IsResourceLimit remains false), but stop
    // further work even when an internal consumer inspects the failure and returns a value.
    internal EvalError RetainRequiredSourceFailure(EvalError error)
    {
        if (error is not EvalError.ModuleRegionMaterializationFailed)
            throw new ArgumentException("Expected a required source-materialization failure.", nameof(error));
        return RetainTerminalCore(error);
    }

    /// <summary>
    /// The terminal failure this run has retained, or <c>null</c>. Observation only, like
    /// <see cref="CurrentDepth"/>: unlike <see cref="CheckContinuation"/> it reads no token and no host
    /// termination, so a test can see what a limit retained in a run its host ended.
    /// </summary>
    internal EvalError? RetainedTerminalFailure => Volatile.Read(ref _terminalFailure);

    private EvalError RetainTerminalCore(EvalError error)
    {
        while (true)
        {
            var previous = Volatile.Read(ref _terminalFailure);
            if (previous is not null && (previous.Code != error.Code || previous.Span is not null || error.Span is null))
                return previous;
            if (ReferenceEquals(Interlocked.CompareExchange(ref _terminalFailure, error, previous), previous))
                return error;
        }
    }

    internal EvaluationBudget(
        EvaluationLimits limits,
        HostOperations? hostOperations = null,
        long? randomSeed = null,
        CancellationToken cancellationToken = default)
    {
        ArgumentNullException.ThrowIfNull(limits);
        _maxDepth = limits.EffectiveMaxDepth;
        _maxLoopNesting = limits.EffectiveMaxLoopNesting;
        _maxSteps = limits.EffectiveMaxSteps ?? long.MaxValue;
        _maxCollectionItems = limits.EffectiveMaxCollectionItems;
        _maxMaterializedItems = limits.EffectiveMaxMaterializedItems ?? long.MaxValue;
        _maxStringLength = limits.EffectiveMaxStringLength;
        _maxMaterializedStringChars = limits.EffectiveMaxMaterializedStringChars ?? long.MaxValue;
        _cancellationToken = cancellationToken;
        HostOperations = hostOperations;
        // The run's random stream is constructed EAGERLY here, seeded or not: an
        // unseeded run acquires its entropy once at construction, so the evaluator's
        // draw path never has a lazy-initialization branch and every run owns exactly
        // one fully initialized source, whether or not the program ever draws.
        RandomSource = RandomSourceFactory.Create(randomSeed, RandomSourceFactory.ProductionEntropy);
    }

    /// <summary>
    /// Creates a fresh budget for one run; <c>null</c> limits mean
    /// <see cref="EvaluationLimits.Default"/>, and a <c>null</c> seed means an unseeded
    /// (nondeterministic) random stream — see <see cref="RunOptions.RandomSeed"/>.
    /// </summary>
    internal static EvaluationBudget Create(
        EvaluationLimits? limits,
        HostOperations? hostOperations = null,
        long? randomSeed = null,
        CancellationToken cancellationToken = default)
        => new(limits ?? EvaluationLimits.Default, hostOperations, randomSeed, cancellationToken);

    /// <summary>
    /// The gate of the run's NEED-CELL WAIT-FOR GRAPH (<see cref="NeedCell"/>). Every suspended
    /// cell of the run carries this budget, so every dependency edge between two of them lives
    /// under this one gate, and a cycle the run's demands could close is checked against them
    /// all at once. No edge ever joins cells of two runs, so independent runs never contend for
    /// it. It guards only the graph: no counter, the random stream, or a cell's own outcome.
    /// </summary>
    internal Lock NeedDependencyGate { get; } = new();

    /// <summary>
    /// The run's random stream — run-scoped MUTABLE state exactly like the counters,
    /// consumed in evaluation order by every <c>Math.Random</c> / <c>Math.RandomInt</c>
    /// (and alias) call of the run through the budget reference every copied
    /// <c>EvalCtx</c> carries. Seeded from <see cref="RunOptions.RandomSeed"/> (or the
    /// direct evaluator overloads' <c>randomSeed</c>), otherwise from fresh entropy;
    /// either way it belongs to this run alone and is abandoned with it.
    /// </summary>
    internal RandomSource RandomSource { get; }

    /// <summary>
    /// The largest value the run's <c>tick()</c> counter can return:
    /// <see cref="long.MaxValue"/> (9223372036854775807), an exact Decimal128 integer. Lean:
    /// <c>tickCounterLimit</c>.
    /// </summary>
    internal const long MaxTickCount = long.MaxValue;

    // The run's `tick()` counter: zero when the run starts, never reset, never shared with another
    // run (a run started reentrantly by host code creates its own budget). It is independent of the
    // step, depth, item and string counters, of property-cache statistics and of the random stream.
    private long _tickCount = TickCounterTestSeam.StartingCountForNewRun();

    /// <summary>The number of <c>tick()</c> executions this run has performed (test observation).</summary>
    internal long TickCount => Interlocked.Read(ref _tickCount);

    // The run's ACTIVATION SERIAL (EXPORTED-DETACHED, November 2026): the number of lexical activations
    // this run has recorded. Runtime identity only: it is no budget, charges nothing and is never
    // reported. Lean: `EvalState.lexicalActivations.size`.
    private long _activationSerial;

    /// <summary>
    /// The serial of a newly recorded lexical activation (<c>ParameterActivation.Capture</c>, the one
    /// factory) or of a planned loop frame's context-binding head scope: 1, 2, 3 … in recording order,
    /// never reused within the run. Interlocked, because an asynchronous run can record activations of
    /// independent demands from more than one thread. Lean: the activation's index in
    /// <c>EvalState.lexicalActivations</c>.
    /// </summary>
    internal long NextActivationSerial() => Interlocked.Increment(ref _activationSerial);

    /// <summary>
    /// THE WATERMARK of an exported evaluation that starts now (<c>Evaluator.DetachedEvaluation</c>):
    /// one above every serial recorded so far, so every activation that exists at this moment is
    /// DETACHED under it (<c>Evaluator.IsDetached</c>: <c>serial &lt; watermark</c>) and every activation
    /// recorded later is not. Never zero, which is the mark of a context no exported evaluation
    /// entered. Lean: <c>EvalCtx.detach</c> at <c>lexicalActivations.size</c> (Lean's ids start at 0,
    /// these serials at 1).
    /// </summary>
    internal long ActivationWatermark => Interlocked.Read(ref _activationSerial) + 1;

    /// <summary>
    /// Whether this run evaluates exported zero-argument properties DETACHED
    /// (<c>Evaluator.DetachedEvaluation</c>): true for every production run. False only for a run
    /// created under the mutation-guard seam (<see cref="DetachedEvaluationTestSeam"/>), read once here.
    /// </summary>
    internal bool DetachesExportedEvaluations { get; } = DetachedEvaluationTestSeam.Current is not { DisablesDetachment: true };

    /// <summary>
    /// Whether this run JUDGES the reuse of a retained runtime-alias binding cell against its reader, and
    /// supplies a local-only alias's row at its declaring level's watermark
    /// (ledger R-1, <c>Evaluator.RetainedCellAdmission</c>): true for every production run. False only for a
    /// run created under the mutation-guard seam's
    /// <see cref="DetachedEvaluationTestSeam.DisableRetainedCellJudgment"/>, read once here.
    /// </summary>
    internal bool JudgesRetainedCellReuse { get; } = DetachedEvaluationTestSeam.Current is not { DisablesRetainedCellJudgment: true };

    /// <summary>
    /// The run's ONE gate over the input records of its retained runtime-alias cells (ledger R-1,
    /// <c>Evaluator.AliasCellInputs</c>): a note checks the admitted readers of every record it reaches and
    /// writes them as one step, and a judgment admits its reader in the same step, as Lean's operations do.
    /// Taken only inside a retained cell's computation or by an annotated reader.
    /// </summary>
    internal object RetainedCellGate { get; } = new();

    // The detached owners being served and the entry sets of the brackets in progress (innermost last).
    private Evaluator.DetachedOwnerSet? _servingDetached;
    private Evaluator.DetachedOwnerSet?[] _servingEntries = [];
    private int _servingDepth;

    /// <summary>
    /// THE DETACHED OWNERS THE RUN IS SERVING (ledger R-1; owner decision November 24
    /// 2026; Lean <c>CellRecords.serving</c>): the union of the owners detached by exported evaluations in
    /// progress (<c>Evaluator.EvaluateDetachedZeroArgPropertyResult</c> and the zero-supply invocation's
    /// publication) and the readers whose reuse is running a retained cell's channel
    /// (<c>Evaluator.RetainedCellValue</c>, the alias chase's runtime step); null while the run serves none.
    /// An input read a retained cell's computation makes — however deferred — is refused only while the
    /// evaluation that demands it detaches the activation it goes through
    /// (<c>Evaluator.AliasCellInputs.Note</c>): the same read demanded after that evaluation returned
    /// belongs to an attached reader, which may use its own inputs.
    /// </summary>
    internal Evaluator.DetachedOwnerSet? ServingDetached
    {
        get
        {
            var current = Volatile.Read(ref _servingDetached);
            return NeedCell.CurrentObservation is { } observation
                ? Evaluator.DetachedOwnerSet.Union(current, observation.ServingDetached(this))
                : current;
        }
    }

    /// <summary>
    /// Serves <paramref name="owners"/> until the matching <see cref="ExitServing"/> (Lean
    /// <c>servingDetached</c>): the additional owners join the served set, and the entry set is
    /// kept on the run for a computation or on its observation scope for a synchronous probe.
    /// A continuation may resume the computation on another thread.
    /// </summary>
    internal void EnterServing(Evaluator.DetachedOwnerSet? owners)
    {
        if (NeedCell.CurrentObservation is { } observation)
        {
            observation.EnterServing(this, owners);
            return;
        }
        var entered = _servingDetached;
        if (_servingDepth == _servingEntries.Length)
            Array.Resize(ref _servingEntries, Math.Max(4, _servingDepth * 2));
        _servingEntries[_servingDepth++] = entered;
        Volatile.Write(ref _servingDetached, Evaluator.DetachedOwnerSet.Union(entered, owners));
    }

    /// <summary>Ends the innermost <see cref="EnterServing"/>: the entry set is served again.</summary>
    internal void ExitServing()
    {
        if (NeedCell.CurrentObservation is { } observation)
            observation.ExitServing();
        else
        {
            Volatile.Write(ref _servingDetached, _servingEntries[--_servingDepth]);
            _servingEntries[_servingDepth] = null;
        }
    }

    /// <summary>
    /// ONE execution of the <c>tick()</c> primitive: increments the run's counter and returns the new
    /// value, or — when the counter already holds <see cref="MaxTickCount"/> — returns <c>false</c> and
    /// leaves it unchanged (the deterministic exhaustion failure; the counter never wraps, rounds or
    /// saturates into a duplicate value). Compare-and-set, so every successful execution returns a
    /// distinct value even if two demands of one run ever raced. Lean: <c>runTick</c>.
    /// </summary>
    internal bool TryAdvanceTick(out long value)
    {
        while (true)
        {
            var current = Interlocked.Read(ref _tickCount);
            if (current >= MaxTickCount)
            {
                value = current;
                return false;
            }

            if (Interlocked.CompareExchange(ref _tickCount, current + 1, current) == current)
            {
                value = current + 1;
                return true;
            }
        }
    }

    /// <summary>
    /// The run's host cancellation token, exposed so host-facing evaluation sites
    /// (host operations) can hand the exact token to host code. Identity matters:
    /// hosts correlate cancellation by comparing this token to the one they supplied.
    /// </summary>
    internal CancellationToken CancellationToken => _cancellationToken;

    /// <summary>
    /// The run's configured host operations, or <c>null</c> for the ordinary
    /// language-only configuration. Carried here rather than on <c>EvalCtx</c> for the
    /// same reason as the cancellation token: the budget is the one run-scoped object
    /// already shared by reference through every copied context, so run-scoped host
    /// execution configuration rides it without growing the hot by-value context
    /// struct, and it participates in the run-identity contract automatically (a run's
    /// operations can never bleed into another run any more than its counters can).
    /// Immutable configuration — the run's mutable state is the counters and the
    /// <see cref="RandomSource"/>.
    /// </summary>
    internal HostOperations? HostOperations { get; }

    /// <summary>
    /// The run's internal <see cref="InvocationPlanTestSeam"/>, captured from the ambient activation (or
    /// the test process default) when the budget is created; <c>null</c> for every production run. A seam
    /// forces plan retention (<see cref="RetainsInvocationPlans"/>) and may register internal META receivers.
    /// </summary>
    internal InvocationPlanTestSeam? PlanTestSeam => _invocationPlanState switch
    {
        InvocationPlanTestSeam seam => seam,
        PerSitePlanState state => state.TestSeam,
        _ => null,
    };

    // Reuse the original seam slot: production full-retention/META-free runs keep null, seam runs
    // keep their seam, and loop-only runs keep their analysis. No extra budget fields or allocation
    // in META-free runs. Direct internal fact queries may wrap a seam without enabling per-site mode.
    private object? _invocationPlanState = InvocationPlanTestSeam.Current;

    /// <summary>
    /// <b>J7: whether this run retains invocation plans.</b> In a fully retaining run every call-shaped
    /// supplied cell is an invocation plan whose formed supply survives VALUE completion, so a later <c>meta</c>
    /// capture can reuse it; a non-retaining run allocates ordinary cells only. The run decides ONCE,
    /// before any supplied cell exists (<see cref="DecideInvocationPlanRetention"/>, from the structural
    /// preflight's walk over the admitted program, <see cref="AstStructuralPreflight.MayCaptureCalls"/>),
    /// and the decision is immutable for the rest of the run: it is run state, never a process-wide
    /// production flag. A test seam (<see cref="PlanTestSeam"/>) always retains. A loop-only retaining run
    /// plans only the call-shaped cells that can reach a META binder (<see cref="UsesPerSiteInvocationPlans"/>);
    /// this property's meaning — and everything gated on it, the reference scans included — is unchanged.
    /// </summary>
    internal bool RetainsInvocationPlans => _retainsInvocationPlans;

    private bool _retainsInvocationPlans = InvocationPlanTestSeam.Current is not null;
    private bool _invocationPlanRetentionDecided;

    /// <summary>
    /// Records the run's ONE J7 decision before evaluation starts (see <see cref="RetainsInvocationPlans"/>);
    /// a test seam keeps retention on whatever the program gate says. Fail-loud on a second decision: a
    /// run never switches plans on or off midway. A per-site run's transport-name analysis observes this run's
    /// token (<see cref="TransportAnalysisWork"/>), recording into <paramref name="transportObservations"/>.
    /// </summary>
    internal void DecideInvocationPlanRetention(
        bool programMayCapture, bool loopOnly = false, object? admittedProgram = null, int admittedTreeNodeCount = 0,
        FrontEndTraversalObservations? transportObservations = null)
    {
        if (_invocationPlanRetentionDecided)
            throw new InvalidOperationException("A run decides invocation-plan retention exactly once, before evaluation.");
        _invocationPlanRetentionDecided = true;
        _retainsInvocationPlans |= programMayCapture;
        if (programMayCapture && loopOnly && PlanTestSeam is null)
            _invocationPlanState = new PerSitePlanState(usesPerSite: true, admittedProgram, testSeam: null, admittedTreeNodeCount,
                NewTransportAnalysisWork(transportObservations));
    }

    // Only a cancellable token (or a measuring observer) needs a countdown: otherwise the analysis allocates none.
    private Evaluator.TransportAnalysisWork? NewTransportAnalysisWork(FrontEndTraversalObservations? observations)
        => _cancellationToken.CanBeCanceled || observations is not null ? new(observations, _cancellationToken) : null;

    /// <summary>
    /// The cancellation countdown of this run's transport-name analysis (<see cref="Evaluator.TransportAnalysisWork"/>):
    /// every walk behind <c>Evaluator.IsUnobservedSupplySlot</c> counts its units here and observes the run's token once
    /// per block. Null without a cancellable token (and without an observer), and before any analysis state exists.
    /// </summary>
    internal Evaluator.TransportAnalysisWork? TransportAnalysisWork => (_invocationPlanState as PerSitePlanState)?.Work;

    /// <summary>
    /// The admitted program of a per-site run (the root its structural preflight walked), whose
    /// INHERITED-READ names (<c>Evaluator.InheritedTransportNames</c>) are computed lazily, once. Null in
    /// every other run, and in a per-site run decided without a program (then no slot is unobserved).
    /// </summary>
    internal object? AdmittedProgram => (_invocationPlanState as PerSitePlanState)?.AdmittedProgram;

    /// <summary>
    /// The distinct node count of <see cref="AdmittedProgram"/> when its admission walk proved it a TREE
    /// (<see cref="AstStructuralPreflight.AdmittedProgramFacts.TreeNodeCount"/>), else 0. A tree-shaped program's
    /// inherited-read walk needs no per-node memo; the count bounds that walk (<c>Evaluator.InheritedTransportNames</c>).
    /// </summary>
    internal int AdmittedTreeNodeCount => (_invocationPlanState as PerSitePlanState)?.AdmittedTreeNodeCount ?? 0;

    /// <summary>The run's once-computed inherited-read names (<c>Evaluator.InheritedTransportNames</c>).</summary>
    internal Evaluator.TransportNames? InheritedTransportNames
    {
        get => (_invocationPlanState as PerSitePlanState)?.InheritedNames;
        set => PlanAnalysis.InheritedNames = value;
    }

    /// <summary>
    /// <b>J7 per-site retention</b> (loop-only runs): whether this retaining run plans only the call-shaped
    /// supplied cells that can reach a META binder. Decided together with <see cref="RetainsInvocationPlans"/>
    /// (whose meaning is unchanged: such a run still retains plans and keeps every reference boundary), and
    /// only for a LOOP-ONLY program (<see cref="AstStructuralPreflight.AdmittedProgramFacts.IsLoopOnly"/>:
    /// the gate fired through <c>while</c>/<c>repeat</c> alone, with no <c>meta</c> capture or clause binder and
    /// no deferred module region), so the only META binders the run can reach are the builtin loops'
    /// <c>step</c> parameters. Supply formation for a RESOLVED callee then gives a call-shaped argument an
    /// ordinary cell when the callee's slot cannot pass the cell on (<c>Evaluator.IsUnobservedSupplySlot</c>);
    /// every other cell is still a plan. A test seam (and so <c>KATLANG_FORCE_INVOCATION_PLANS</c>) keeps full
    /// retention: it is the oracle. Immutable after the decision.
    /// </summary>
    internal bool UsesPerSiteInvocationPlans => _invocationPlanState is PerSitePlanState { UsesPerSite: true };

    /// <summary>
    /// The run's memo of per-node TRANSPORTED NAMES (<c>Evaluator.TransportedNamesOf</c>): for an admitted AST
    /// node, the parameter names that occur below it in a position that may pass their cell on. A pure function
    /// of the immutable node, keyed by reference identity, computed lazily and only in a per-site run.
    /// </summary>
    internal Dictionary<object, Evaluator.TransportNames> TransportedNames
        => PlanAnalysis.TransportedNames ??= new(ReferenceEqualityComparer.Instance);

    /// <summary>
    /// The run's callee-level transported names (<c>Evaluator.CalleeTransportedNames</c>), keyed by a callee's
    /// shared BODY lists so every per-call wiring of one body shares one entry. Guarded by <see cref="TransportedNames"/>.
    /// <para>STORAGE FOLLOWS LIFETIME (identity-store retention audit, 2026-11-16; C#-only, unobservable): an entry
    /// lives in the partition of its key's parameter-pattern list (<see cref="Evaluator.CalleeBodyKey.PartitionOf"/>),
    /// held weakly and reclaimed promptly, in ONE table shared with <see cref="CalleeBuiltinSlotSummaries"/>. A
    /// written callee's list belongs to the program, so its entry lives for the run; the user equivalent a
    /// flat-binder family dispatches through mints a fresh list per call, whose entry dies with it instead of
    /// accumulating one entry (and, through the view, one activation chain) per call.
    /// <see cref="PartitionedMap{TKey, TValue}.AddedCount"/> is the entry count the run-wide dictionary had.</para>
    /// </summary>
    internal PartitionedMap<Evaluator.CalleeBodyKey, Evaluator.TransportNames> CalleeTransportedNames
        => PlanAnalysis.CalleeNames ??= new(
            EqualityComparer<Evaluator.CalleeBodyKey>.Default, Evaluator.CalleeBodyKey.PartitionOf, PlanAnalysis.CalleePartitions, store: 0);

    /// <summary>
    /// The run's memo of per-node BUILTIN-AWARE transport summaries (<c>Evaluator.BuiltinSlotSummaryOf</c>, B9):
    /// context-free, keyed by reference identity, computed lazily only when a slot's plain classification
    /// fails. Guarded by <see cref="TransportedNames"/>.
    /// </summary>
    internal Dictionary<object, Evaluator.BuiltinSlotSummary> BuiltinSlotSummaries
        => PlanAnalysis.BuiltinSlotSummaries ??= new(ReferenceEqualityComparer.Instance);

    /// <summary>
    /// The run's callee-level builtin-aware summaries (<c>Evaluator.CalleeBuiltinSlotSummary</c>), keyed by a
    /// callee's shared BODY lists like <see cref="CalleeTransportedNames"/>, and partitioned like it, in slot 1 of
    /// the same table. Guarded by <see cref="TransportedNames"/>.
    /// </summary>
    internal PartitionedMap<Evaluator.CalleeBodyKey, Evaluator.BuiltinSlotSummary> CalleeBuiltinSlotSummaries
        => PlanAnalysis.CalleeBuiltinSlotSummaries ??= new(
            EqualityComparer<Evaluator.CalleeBodyKey>.Default, Evaluator.CalleeBodyKey.PartitionOf, PlanAnalysis.CalleePartitions, store: 1);

    private PerSitePlanState PlanAnalysis
    {
        get
        {
            if (_invocationPlanState is PerSitePlanState state)
                return state;
            var created = new PerSitePlanState(usesPerSite: false, admittedProgram: null, _invocationPlanState as InvocationPlanTestSeam,
                work: NewTransportAnalysisWork(observations: null));
            _invocationPlanState = created;
            return created;
        }
    }

    private sealed class PerSitePlanState(
        bool usesPerSite, object? admittedProgram, InvocationPlanTestSeam? testSeam, int admittedTreeNodeCount = 0,
        Evaluator.TransportAnalysisWork? work = null)
    {
        internal bool UsesPerSite { get; } = usesPerSite;
        internal object? AdmittedProgram { get; } = admittedProgram;
        internal int AdmittedTreeNodeCount { get; } = admittedTreeNodeCount;
        internal InvocationPlanTestSeam? TestSeam { get; } = testSeam;
        internal Evaluator.TransportAnalysisWork? Work { get; } = work;
        internal Evaluator.TransportNames? InheritedNames;
        internal Dictionary<object, Evaluator.TransportNames>? TransportedNames;
        internal PartitionedMap<Evaluator.CalleeBodyKey, Evaluator.TransportNames>? CalleeNames;
        internal Dictionary<object, Evaluator.BuiltinSlotSummary>? BuiltinSlotSummaries;
        internal PartitionedMap<Evaluator.CalleeBodyKey, Evaluator.BuiltinSlotSummary>? CalleeBuiltinSlotSummaries;
        // The one weak table of the two callee memos: slot 0 the transported names, slot 1 the builtin-aware summaries.
        private BindingContextPartitionTable? _calleePartitions;
        internal BindingContextPartitionTable CalleePartitions => _calleePartitions ??= new(storeCount: 2);
    }

    /// <summary>
    /// The run's memoized STATIC ENDS of alias chains (FWD-02 binding indirection; M4★) for alias bindings
    /// declared OUTSIDE every activation (<see cref="Evaluator.AliasTargetKey"/>: the binding, the
    /// resolving identity of its declaring scope chain, and whether the chase follows carriers), so a
    /// binding read again — a recursive call's lookup of a root-level alias, every iteration of a loop
    /// body, every callback — does not chase its alias chain again. A binding declared under an
    /// activation keeps its entry on that activation instead (<see cref="ParameterActivation.AliasTargets"/>),
    /// so the entry lives exactly as long as the activation. A pure function of the key (an alias's
    /// target is resolved in its own scope, never at the use site), holding resolved ALGORITHMS and the
    /// binding of the final static hop only — never a value, a property-cache entry or a failure — and
    /// run-scoped like every other mutable state here.
    /// </summary>
    internal Dictionary<Evaluator.AliasTargetKey, Evaluator.AliasStaticEnd> AliasTargets => _aliasTargets ??= [];

    private Dictionary<Evaluator.AliasTargetKey, Evaluator.AliasStaticEnd>? _aliasTargets;

    /// <summary>
    /// The run's runtime-alias BINDING CELLS (FWD-02, META-S3-2; ALIAS-CELL-LIFETIME, owner decision
    /// 2026-11-15: PROPERTY LIFETIME), every one of them, under the property-style key
    /// <see cref="ZeroArgPropertyCacheKey.ForAliasBindingCell"/>: ONE retained cell per key, whose VALUE
    /// is the alias's bare read and whose CALLABLE projection is the alias's runtime identity. STORAGE
    /// FOLLOWS LIFETIME, exactly as for the property cache's entries
    /// (<see cref="PartitionedMap{TKey, TValue}"/>): the cell of an EXPORTED alias — one per declaration
    /// and structural declaring scope per run — lives in the store's run-wide dictionary; the cell of a
    /// LOCAL-ONLY alias lives in the partition of its declaring BINDING-IDENTITY object, held weakly,
    /// so it is collected with that identity. No cell is keyed or stored by a
    /// <see cref="ParameterActivation"/>: several activations share one binding identity
    /// (CACHE-OWNER-D1, COLLECT-CACHE-1) and must share the cell. First-wins under a lock on the
    /// store object (the store itself is sequential), so racing establishments agree on one cell. The
    /// partitions are reclaimed PROMPTLY (<see cref="BindingContextPartitionTable"/>): a local-only
    /// alias declared per step of a long loop mints one identity per step, and its cells must not wait
    /// for a full collection.
    /// </summary>
    internal PartitionedMap<ZeroArgPropertyCacheKey, NeedCell> AliasBindingCells
        => Volatile.Read(ref _aliasBindingCells)
           ?? Interlocked.CompareExchange(
               ref _aliasBindingCells,
               new(ZeroArgPropertyCacheKeyComparer.Instance, BindingContextPartitions.OfPropertyKey),
               null)
           ?? _aliasBindingCells!;

    private PartitionedMap<ZeroArgPropertyCacheKey, NeedCell>? _aliasBindingCells;

    /// <summary>
    /// The run's settled <c>.Algorithm</c> ROUTE DECISIONS (C# implementation-only) of runtime-row aliases
    /// declared OUTSIDE every activation, keyed like <see cref="AliasTargets"/> by the alias's declaration
    /// and the resolving identity of its declaring scope chain; one declared under an activation keeps its
    /// decision on that activation (<see cref="ParameterActivation.AliasRouteDecisions"/>). Only a decision whose
    /// navigation met no cycle or static failure and only PUBLISHED projections (success or failure) is recorded,
    /// so it is the decision any later navigation computes (<c>Evaluator.AliasChaseMachine</c>). First-wins under
    /// the dictionary's own lock.
    /// </summary>
    internal Dictionary<Evaluator.AliasTargetKey, Evaluator.AliasRouteDecision> AliasRouteDecisions
        => Volatile.Read(ref _aliasRouteDecisions)
           ?? Interlocked.CompareExchange(ref _aliasRouteDecisions, [], null)
           ?? _aliasRouteDecisions!;

    private Dictionary<Evaluator.AliasTargetKey, Evaluator.AliasRouteDecision>? _aliasRouteDecisions;

    /// <summary>
    /// The run's remembered NAME-RUN ENDS of an <c>open</c> target's stratified structure (C# implementation-only,
    /// November 2026; <c>Evaluator.FollowOpenNameRun</c>) for references declared OUTSIDE every activation, keyed by
    /// the reference view and its callable identity; one declared under an
    /// activation keeps its end on that activation (<see cref="ParameterActivation.OpenStructureEnds"/>). A run of
    /// bare-name references is a pure function of that key (direct lookups only: no open, no access check, no
    /// in-context wiring), so each later open of the chain jumps to its end. Holds resolved ALGORITHMS only — never a
    /// value or a failure — and is run-scoped like every other mutable state here. First-wins under the dictionary's
    /// own lock.
    /// </summary>
    internal Dictionary<Evaluator.OpenStructureKey, Algorithm> OpenStructureEnds
        => Volatile.Read(ref _openStructureEnds)
           ?? Interlocked.CompareExchange(ref _openStructureEnds, [], null)
           ?? _openStructureEnds!;

    private Dictionary<Evaluator.OpenStructureKey, Algorithm>? _openStructureEnds;

    /// <summary>
    /// The spare plain head level for an unwired alias with <c>open</c>s declared OUTSIDE every
    /// activation (<c>Evaluator.AliasHeadLevel</c>), or null: ONE slot, naming its alias by its
    /// <see cref="ScopeCtx.Owner"/>, so repeated chases of one alias object share the level state its
    /// resolved open providers are memoized on, and the slot never grows. One declared under an activation
    /// keeps its slot on that activation (<see cref="ParameterActivation.AliasHeadLevel"/>). A racing
    /// publication may replace the slot. Each reader keeps the scope it selected for its alias.
    /// </summary>
    internal ScopeCtx? AliasHeadLevel
    {
        get => Volatile.Read(ref _aliasHeadLevel);
        set => Volatile.Write(ref _aliasHeadLevel, value);
    }

    private ScopeCtx? _aliasHeadLevel;

    /// <summary>
    /// <b>Whether this run may reach a runtime-target alias</b> (FWD-02, META-S3-2): decided ONCE before
    /// evaluation from the structural preflight's walk over the admitted program
    /// (<see cref="AstStructuralPreflight.MayReachRuntimeAlias"/>). Such a run is PRE-MARKED as one with
    /// runtime projections — so every asynchronous resolution and every non-initiating recognition
    /// observes before it could initiate — and a supplied REFERENCE cell (a name, an argumentless dot
    /// path, an inline alias block) whose static resolution reaches a runtime alias is a runtime
    /// projection from its formation (<see cref="Evaluator.SupplyCell"/>). A run that cannot reach one
    /// keeps every identity-only fast path.
    /// </summary>
    internal bool MayReachRuntimeAliases { get; private set; }

    /// <summary>
    /// Whether this run's admitted program holds a deferred module region: its modules are unknown until a
    /// branch selects it, so in a run that may reach a runtime alias every supplied reference cell is
    /// conservatively a runtime projection (its static resolution is never attempted at formation, which
    /// could require a deferred unit early).
    /// </summary>
    internal bool HasDeferredModuleRegions { get; private set; }

    // Whether this run has created a list evaluated on demand (lazy collections, issue #204): a
    // list literal with a deferred element or a `map` / `filter` / `take` stage. While it has
    // not, every value of the run is concrete, so the consumers that need a whole value
    // (evaluator equality, `atoms`, the run result, a host-operation argument) skip the scan
    // that looks for one. Set once and never cleared; a stale read can only miss a list created
    // by another flow that this flow could not hold yet.
    private volatile bool _hasLazyLists;

    /// <summary>Whether this run has created a list evaluated on demand (issue #204).</summary>
    internal bool HasLazyLists => _hasLazyLists;

    /// <summary>Records that this run created a list evaluated on demand (issue #204).</summary>
    internal void NoteLazyList() => _hasLazyLists = true;

    // The whole-value read in force (see TryEnterNestedRead): the generation of the list whose
    // position is being read, and the step count when that read began. Outside every such read
    // the generation is -1, so a list created there is generation 0 whatever the step count.
    private int _readListGeneration = -1;
    private long _readEntrySteps;

    /// <summary>
    /// The generation a list created NOW belongs to (<see cref="TryEnterNestedRead"/>): <c>0</c>
    /// for a list the program builds outside every whole-value read; inside the read of a
    /// position of a generation-<c>g</c> list, <c>g</c> while that read has charged no step (a
    /// literal written inside the element is part of the same written structure) and
    /// <c>g + 1</c> once it has — the list was built by a call or a loop round the read started.
    /// </summary>
    internal int ReadGeneration
        => _readListGeneration < 0 ? 0 : _steps != _readEntrySteps ? _readListGeneration + 1 : _readListGeneration;

    /// <summary>
    /// LISTS BUILT WHILE A VALUE IS READ WHOLE ARE BOUNDED LIKE RECURSION (lazy collections, issue
    /// #204; C#-only resource policy, no Lean counterpart). Reading a value whole — the run's
    /// result, an equality operand, <c>atoms</c>, a host argument — reads each position of each
    /// list it holds, and a position's computation may build a list that is read the same way.
    /// That reader is a loop, not a recursion: a result that nests itself forever
    /// (<c>F(x) = [x].map(F)</c>, the infinite recursion the eager evaluator refused at
    /// <see cref="EvaluationLimits.MaxDepth"/>) would be read forever, each level a fresh
    /// invocation that returns at once. So a list built by a call or a loop round that the read
    /// of a generation-<c>g</c> list's position started is generation <c>g + 1</c>, and a list of
    /// generation <see cref="EvaluationLimits.MaxDepth"/> is not read: the run ends with
    /// <see cref="EvalError.EvaluationDepthExceeded"/>, the failure the same program had as an
    /// eager recursion. Two kinds of structure are never refused here, however deep: one that was
    /// BUILT before it is read — by calls, by a loop — is generation 0 throughout; and one that is
    /// WRITTEN nested (<c>[[[1]]]</c>) stays in its list's generation, because reading a nested
    /// literal's position charges no step (the structural depth limit of the source bounds it).
    ///
    /// <para>Charges nothing. On <c>null</c>, balance with <see cref="ExitNestedRead"/> from a
    /// <c>finally</c>; on an error nothing changed.</para>
    /// </summary>
    internal EvalError? TryEnterNestedRead(int listGeneration, out (int Generation, long Steps) suspended)
    {
        suspended = (_readListGeneration, _readEntrySteps);
        if (listGeneration >= _maxDepth)
            return RetainTerminal(new EvalError.EvaluationDepthExceeded(_maxDepth));
        _readListGeneration = listGeneration;
        _readEntrySteps = _steps;
        return null;
    }

    /// <summary>Leaves the read <see cref="TryEnterNestedRead"/> entered.</summary>
    internal void ExitNestedRead((int Generation, long Steps) suspended)
        => (_readListGeneration, _readEntrySteps) = suspended;

    /// <summary>
    /// [HOST] B2c: the run's structural admission of materialized deferred bodies
    /// (<see cref="DeferredBodyAdmission"/>), recorded by run preparation only for a program whose
    /// admitted graph holds a deferred region, so no other run carries any of its state.
    /// </summary>
    private DeferredBodyAdmission? _deferredBodyAdmission;

    internal void RecordDeferredBodyAdmission(
        object admittedRoot, int effectiveMaxAstDepth, FrontEndTraversalObservations? observations = null)
        => _deferredBodyAdmission = new DeferredBodyAdmission(admittedRoot, effectiveMaxAstDepth, observations, _cancellationToken);

    /// <summary>
    /// Admits <paramref name="body"/>, the materialization of <paramref name="region"/>, for evaluation
    /// in this run (see <see cref="DeferredBodyAdmission"/>). A rejection is the evaluator's structured
    /// structural error and is TERMINAL for the run, like the run's own admission: nothing the evaluator
    /// does afterwards may absorb it and continue.
    /// <para>The admission's walks observe the run's token in bounded blocks. A cancellation they observe is the
    /// run's ordinary cancellation: it throws <see cref="OperationCanceledException"/> carrying the token, and inside an
    /// asynchronous twin run's boundary (<see cref="CarriesHostTermination"/>) it is retained once and the run's marker
    /// is returned instead, as at any chokepoint. A cancelled admission admits nothing and is never reused.</para>
    /// </summary>
    internal EvalError? AdmitDeferredBody(DeferredModuleRegion region, Algorithm body)
    {
        if (_deferredBodyAdmission is not { } admission)
        {
            throw new InvalidOperationException(
                "Internal error: a materialized deferred module region was consumed by an evaluation that was not " +
                "prepared through a run entry point, so no structural admission covers it.");
        }

        EvalError? rejection;
        try
        {
            rejection = admission.Admit(region, body);
        }
        catch (OperationCanceledException cancelled) when (CarriesCancellation(cancelled))
        {
            return RetainHostTermination(cancelled);
        }

        return rejection is { } structural ? RetainTerminalCore(structural) : null;
    }

    internal void DecideRuntimeAliasReach(bool programMayReach, bool hasDeferredModuleRegions)
    {
        if (!programMayReach)
            return;
        MayReachRuntimeAliases = true;
        HasDeferredModuleRegions = hasDeferredModuleRegions;
        NoteRuntimeProjection();
    }

    /// <summary>
    /// First-declaration property selection for this run, shared across wired views by
    /// property-list reference. Kept here so neither AST records nor the hot by-value
    /// EvalCtx acquire cache state. Independent runs observe host-list edits afresh.
    /// </summary>
    internal PropertyBindingIndexCache PropertyBindings => _propertyBindings ??= new();

    private PropertyBindingIndexCache? _propertyBindings;

    /// <summary>
    /// The member indexes of this run's WIDE open levels (<c>Evaluator.OpenLevelMemberIndexCache</c>): one per
    /// distinct sequence of provider member lists, shared by every level state whose providers have those lists,
    /// so repeated calls through one level index its members once per run, not once per call. Like
    /// <see cref="PropertyBindings"/>, held here so neither AST records nor the hot by-value EvalCtx acquire cache
    /// state, and independent runs observe host-list edits afresh.
    /// </summary>
    internal Evaluator.OpenLevelMemberIndexCache OpenLevelMemberIndexes
        => Volatile.Read(ref _openLevelMemberIndexes)
            ?? Interlocked.CompareExchange(ref _openLevelMemberIndexes, new(), null)
            ?? _openLevelMemberIndexes;

    private Evaluator.OpenLevelMemberIndexCache? _openLevelMemberIndexes;

    /// <summary>
    /// Clause-family preparation for this run (duplicate-head verdict and translated heads), shared
    /// across wired views by branch-list reference. Like <see cref="PropertyBindings"/>, it is held
    /// here so neither AST records nor EvalCtx acquire cache state, and independent runs observe
    /// host-list edits afresh.
    /// </summary>
    internal Evaluator.NeedFamilyPreparationCache FamilyPreparations
        => Volatile.Read(ref _familyPreparations)
            ?? Interlocked.CompareExchange(ref _familyPreparations, new(), null)
            ?? _familyPreparations;

    private Evaluator.NeedFamilyPreparationCache? _familyPreparations;

    /// <summary>
    /// The translations of the WIDE stored heads this run's ordinary calls bind (more than
    /// <see cref="Evaluator.FlatUniqueNameBindingWidth"/> capture patterns), keyed by pattern-list reference and
    /// validated against the list before each use (<see cref="Evaluator.NeedHeadPreparationCache"/>). Like
    /// <see cref="FamilyPreparations"/>, held here so neither AST records nor EvalCtx acquire cache state, and
    /// independent runs prepare afresh.
    /// </summary>
    internal Evaluator.NeedHeadPreparationCache HeadPreparations
        => Volatile.Read(ref _headPreparations)
            ?? Interlocked.CompareExchange(ref _headPreparations, new(), null)
            ?? _headPreparations;

    private Evaluator.NeedHeadPreparationCache? _headPreparations;

    /// <summary>
    /// Observes the run's host cancellation token, throwing
    /// <see cref="OperationCanceledException"/> (carrying that token) when cancellation
    /// has been requested, and doing nothing otherwise. The default token follows the
    /// framework's fast non-cancellable path.
    ///
    /// <para>Cancellation is HOST DEMAND, not a language outcome. It deliberately throws
    /// instead of returning an <see cref="EvalError"/>: an error is a language outcome — a
    /// demanded failure propagates through evaluation, and a supplied computation's cell
    /// memoizes it as its completed outcome (Model C, NEED-02) — so a cancellation modeled as
    /// an error could be memoized like an ordinary failure, or classified into the run's
    /// verdict, instead of ending the run as host demand. The throw happens BEFORE any counter
    /// mutation at every chokepoint, so a cancelled checkpoint is non-mutating exactly
    /// like a rejected enter — the scoped depth protocol stays conserved, admitted
    /// levels unwind through their ordinary <c>finally</c> releases, and an uncancelled
    /// token changes no counter, verdict, or result. For the same reason it runs FIRST,
    /// ahead of every structured limit check: host cancellation preempts limit
    /// verdicts, and a cancelled token must never instead surface as a step or depth
    /// error.</para>
    ///
    /// <para>Called at the head of every budget chokepoint. Every unbounded execution shape
    /// passes one: the optimized loop executor charges its one step per iteration through
    /// <see cref="TryChargeStep"/> exactly where the generic loop does, and its planned
    /// expressions charge the generic evaluator's expression-work checkpoints
    /// (<see cref="TryChargeExpressionNodeWork"/>). A long structural value walk inside one
    /// <c>contains</c> or <c>distinct</c> passes one per small block of child inspections or frame completions
    /// (<see cref="TryChargeStructuralWork"/>, SEC-02). Two uncharged value walks call it
    /// directly once per <see cref="Result.ValueSemanticComparer.UnitsPerCharge"/> units: the
    /// <c>atoms</c> collection inside its one builtin step (<c>Result.TryLanguageAtoms</c>, slot
    /// reads plus replayed atoms) and the once-per-run result export scan (inspected slots). A
    /// requested host-atom projection runs after evaluation and observes a token itself, at the
    /// same cadence and once more after the walk: the flat entry points and the engine's
    /// source-to-atoms conveniences pass the evaluation token, and
    /// <c>RunResult.Success.TryGetHostAtoms</c> its caller's own.</para>
    ///
    /// <para>INSIDE AN ASYNCHRONOUS TWIN RUN'S BOUNDARY (<see cref="CarriesHostTermination"/>) the
    /// same cancellation is the same host demand and the same public outcome, but it is carried: a
    /// chokepoint retains the <see cref="OperationCanceledException"/> once and returns the run's
    /// marker (<see cref="EvalError.HostTermination"/>, terminal for the run) instead of throwing
    /// it through every twin frame, and the run's entry point rethrows it. The marker is not a
    /// language outcome either: a cell records the retained exception, never the marker, as its
    /// completion, and no verdict is built from it. This parameterless form serves the callers
    /// that cannot return a failure and so still throws there — the run's first exception.</para>
    /// </summary>
    internal void ObserveCancellation()
    {
        if (_carriesHostTermination) ObserveCancellationCarried();
        else _cancellationToken.ThrowIfCancellationRequested();
    }

    /// <summary>The enforced depth limit (the internal ceiling, or a lower configured value).</summary>
    internal int MaxDepth => _maxDepth;

    /// <summary>Steps consumed so far by this run. Diagnostics and tests only.</summary>
    internal long ConsumedSteps => _steps;

    /// <summary>
    /// Expression-evaluation work checkpoints recorded so far by this run
    /// (<see cref="TryChargeExpressionNodeWork"/>). Diagnostics and tests only: it is what
    /// lets a test prove that an optimized strategy recorded EXACTLY the checkpoints of the
    /// generic evaluation it replaces, not merely the same number of whole bulk steps.
    /// </summary>
    internal long ConsumedExpressionCheckpoints => _expressionEvaluationCheckpoints;

    /// <summary>
    /// Charges one dynamic algorithm invocation: one step of work, one level of depth.
    /// Returns <c>null</c> when the invocation may proceed, in which case — and only
    /// then — the caller MUST balance it with <see cref="ExitInvocation"/> from a
    /// <c>finally</c> block. Returns the structured limit error otherwise, with NEITHER
    /// counter moved so the failing invocation is never counted as entered. A requested
    /// host cancellation instead throws from <see cref="ObserveCancellation"/> before
    /// any check or mutation — equally non-mutating, and never a structured error.
    /// </summary>
    internal EvalError? TryEnterInvocation()
    {
        if (CheckContinuation() is { } terminal) return terminal;

        // Every ceiling is CHECKED before either counter moves, so a rejected enter is
        // non-mutating in the cumulative step counter exactly as it is in depth — the
        // invocation did not happen, and steps count dynamic invocations and loop
        // iterations only. Charging the step first instead would count an invocation the
        // depth (or stack) ceiling refused. (That was once observable as a flipped
        // MaxSteps verdict, because a resource-limit failure of a parameter's eager value
        // evaluation used to be retained and the run continued; every resource-limit
        // failure is now terminal for the run (Q-02: RetainTerminal and CheckContinuation),
        // and since Model C an argument is evaluated only when demanded, so the refusal ends
        // the run, and the counters it leaves stay an exact record of
        // the work actually performed.)
        //
        // The step ceiling is still tested FIRST, so when both are exhausted the reported
        // limit is unchanged.
        if (_steps >= _maxSteps)
            return RetainTerminal(new EvalError.EvaluationStepLimitExceeded(_maxSteps));

        if (_depth >= _maxDepth)
            return RetainTerminal(new EvalError.EvaluationDepthExceeded(_maxDepth));

        // Deterministic depth alone cannot be calibrated to be simultaneously useful for
        // real programs and safe for the most stack-expensive evaluation shape on the
        // smallest supported stack (see EvaluationLimits.MaxSupportedDepth). This probe
        // is the machine-dependent backstop that keeps the failure structured: it can
        // only stop evaluation EARLIER than the deterministic limit, never later, so it
        // cannot change the result of any run that stays within host stack headroom. Like
        // every resource limit it is terminal for the run where it fires, so a run the
        // backstop stops FAILS; where it fires is machine- and route-dependent, but it
        // can never turn one successful value into another.
        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack())
            return RetainTerminal(new EvalError.EvaluationStackExhausted());

        _steps++;
        _depth++;
        if (_depth > PeakDepth) PeakDepth = _depth;
        return null;
    }

    /// <summary>
    /// Deepest dynamic invocation nesting this run reached. Observation only: reading it
    /// cannot change what was evaluated, and it is run-scoped like every other counter.
    /// </summary>
    internal int PeakDepth { get; private set; }

    /// <summary>
    /// Charges one level of depth — and NO step — for a value demand that re-enters an
    /// algorithm body outside the dynamic-invocation protocol. Two kinds of site use it
    /// (through <c>Evaluator.TryEnterArgumentEvaluationLevel</c>). The first is the
    /// name-resolved <c>.string</c> receiver reads: a lexical property, an alias and a
    /// navigated structural member, and their async twins. Each holds this level around the
    /// receiver's own read, so a round of <c>A = A.string</c> holds two levels: this one and
    /// A's property access. The second is a builtin argument WITHOUT a supplied cell
    /// (<c>Evaluator.EvalArgumentAlgOutputCounted</c>, the direct-invocation seam of hand-built
    /// plans): it re-enters the argument's body with no invocation of its own, so this level is
    /// the only depth that re-entry is charged. These boundaries are not units of
    /// semantic work (steps count dynamic invocations and loop iterations only, and the frozen
    /// plain/dot work parity depends on that), but each IS a level of host recursion. A
    /// written builtin argument holds no such level: since Model C, <c>A = count(A)</c>
    /// demands A through count's supplied cell, and each round is bounded by A's own property
    /// access (<see cref="TryEnterInvocation"/>: one level, one step). A parameter's supplied
    /// cell holds none either. Same contract as <see cref="TryEnterInvocation"/>: on
    /// <c>null</c>, balance with <see cref="ExitInvocation"/> from a <c>finally</c> block; on
    /// an error the depth is left unchanged.
    /// </summary>
    internal EvalError? TryEnterArgumentEvaluation()
    {
        if (CheckContinuation() is { } terminal) return terminal;

        if (_depth >= _maxDepth)
            return RetainTerminal(new EvalError.EvaluationDepthExceeded(_maxDepth));

        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack())
            return RetainTerminal(new EvalError.EvaluationStackExhausted());

        _depth++;
        if (_depth > PeakDepth) PeakDepth = _depth;
        return null;
    }

    /// <summary>
    /// THE LOOP-ENTRY HOST-STACK BACKSTOP (November 2026; C#-only host policy under Q-09a): the one
    /// probe every <c>while</c>/<c>repeat</c> that will run a round passes before its step is
    /// projected, planned or invoked (<c>Evaluator.EvalNeedLoop</c>, the entry of the generic and
    /// planned strategies on both routes). A loop-step invocation is deliberately outside the depth
    /// protocol (a round charges a step and never depth), so a step whose body starts a loop over
    /// itself (<c>W = while(W())</c>, <c>F(c) = repeat(F(c), c)</c>) nests host frames through no
    /// invocation chokepoint, row-loop funnel or fresh need cell: without this probe such a recursion
    /// overflowed the process stack, where <see cref="EvaluationLimits"/> documents the structured
    /// <see cref="EvalError.EvaluationStackExhausted"/>.
    ///
    /// <para>It is an ADMISSION, not a level: it charges NOTHING (no step, no depth, and
    /// <see cref="PeakDepth"/> is untouched), there is nothing to release, and a run with host-stack
    /// headroom passes it without observing anything, so its value, effects, counters and
    /// cancellation chokepoints are those it always had (Q-09b). Only the refusal reads the run's
    /// state, in the chokepoints' order: host cancellation throws first, a failure the run already
    /// retained keeps its place, and otherwise the stack refusal is retained as the run's terminal
    /// failure. No step verdict is reported here: the round's own charge decides it, and a low
    /// stack must not move the point at which a semantic limit fires.</para>
    /// </summary>
    internal EvalError? TryAdmitLoopEntry()
        => RuntimeHelpers.TryEnsureSufficientExecutionStack() ? null : RefuseLoopEntry();

    [MethodImpl(MethodImplOptions.NoInlining)]
    private EvalError RefuseLoopEntry()
        => CheckContinuation() ?? RetainTerminal(new EvalError.EvaluationStackExhausted());

    /// <summary>The enforced loop-nesting limit (the default, or the configured value up to the ceiling).</summary>
    internal int MaxLoopNesting => _maxLoopNesting;

    /// <summary>
    /// THE LOOP-NESTING LIMIT (Q-39, owner decision November 28, 2026; C#-only host resource policy, no
    /// Lean counterpart — Lean models the unlimited evaluation): admits ONE <c>while</c>/<c>repeat</c>
    /// that will run a round as a loop running at once, or refuses it when
    /// <see cref="EvaluationLimits.MaxLoopNesting"/> loops already are. Called once per loop by
    /// <c>Evaluator.EvalNeedLoop</c>, after the loop-entry host-stack backstop
    /// (<see cref="TryAdmitLoopEntry"/>) and before the step is projected, planned or invoked; the
    /// loop holds its admission through every round, the calculation of its final state, a suspension
    /// and a planned loop's handover to the generic rounds, and releases it exactly once
    /// (<see cref="ExitLoop"/>, from the <c>using</c> of <c>Evaluator.ActiveLoop</c>).
    ///
    /// <para><b>A count of its own.</b> A running loop is not a level of call nesting: it charges no
    /// depth, so <see cref="CurrentDepth"/> and <see cref="PeakDepth"/> are untouched and a round's
    /// step charge stays the round kernel's. For the same reason a fold continuation does not suspend
    /// it (<see cref="EnterFoldContinuation"/> resets the depth a <c>reduce</c> step's accumulator runs
    /// at, never this count): a loop whose step waits for a lazy accumulator is still running, and
    /// that is the state the limit bounds.</para>
    ///
    /// <para><b>The admission observes nothing.</b> Below the limit it only counts, so a run that
    /// stays within the limit keeps the value, effects, counters and cancellation chokepoints it
    /// always had, whatever the limit is (Q-09b). Only the refusal reads the run's state, in the
    /// chokepoints' order (<see cref="CheckContinuation"/>): host cancellation or a host exception
    /// the run already carries ends the run first, a failure the run already retained keeps its
    /// place, and otherwise <see cref="EvalError.EvaluationLoopNestingExceeded"/> — carrying the
    /// enforced limit — is retained as the run's terminal failure. A refused loop was never
    /// admitted: no counter or peak moves and there is nothing to release.</para>
    /// </summary>
    internal EvalError? TryEnterLoop()
    {
        if (_activeLoops >= _maxLoopNesting) return RefuseLoopNesting();

        _activeLoops++;
        if (_activeLoops > PeakLoopNesting) PeakLoopNesting = _activeLoops;
        return null;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private EvalError RefuseLoopNesting()
        => CheckContinuation() ?? RetainTerminal(new EvalError.EvaluationLoopNestingExceeded(_maxLoopNesting));

    /// <summary>
    /// Ends the loop a successful <see cref="TryEnterLoop"/> admitted. Fail-loud on underflow, like
    /// <see cref="ExitInvocation"/>: a double release would let a later nest outrun the limit, and
    /// only an evaluator ownership bug can reach it.
    /// </summary>
    internal void ExitLoop()
    {
        if (_activeLoops <= 0)
            throw new InvalidOperationException("Cannot end a running loop that was not admitted.");

        _activeLoops--;
    }

    /// <summary>
    /// Loops this run has admitted and not yet ended. Observation only, like <see cref="CurrentDepth"/>:
    /// it lets a test assert that every admitted loop is released exactly once, on every exit path.
    /// </summary>
    internal int CurrentLoopNesting => _activeLoops;

    /// <summary>The most loops this run had running at once. Observation only, like <see cref="PeakDepth"/>.</summary>
    internal int PeakLoopNesting { get; private set; }

    /// <summary>
    /// Dynamic invocation levels currently held open by this run. Observation only, like
    /// <see cref="PeakDepth"/>: reading it cannot change what is evaluated. It exists so a
    /// test can assert the scoped protocol's conservation invariant DIRECTLY — every
    /// admitted level is released exactly once, on every exit path — instead of inferring
    /// it from remaining capacity. <see cref="SourceProcessingBudget.CurrentDepth"/> is
    /// the same observation for the front-end module-depth protocol.
    /// </summary>
    internal int CurrentDepth => _depth;

    /// <summary>
    /// Leaves a level entered by a successful <see cref="TryEnterInvocation"/> or
    /// <see cref="TryEnterArgumentEvaluation"/>.
    ///
    /// <para>Fail-loud on underflow, like <see cref="SourceProcessingBudget.ExitModule"/>.
    /// A double release is as damaging as a leak and much harder to see: it silently makes
    /// every later nested region look shallower than it is, so a program can outrun the
    /// depth ceiling it was supposed to hit, and <see cref="PeakDepth"/> stops meaning
    /// anything. One comparison per released level is free next to the invocation it
    /// balances, and it can only fire on an evaluator ownership bug — no input can reach
    /// it, because a level is released only by the <c>finally</c> that paired with a
    /// successful enter.</para>
    /// </summary>
    internal void ExitInvocation()
    {
        if (_depth <= 0)
            throw new InvalidOperationException("Cannot exit an evaluation depth level that was not entered.");

        _depth--;
    }

    /// <summary>
    /// Opens the depth level of an invocation whose step and limits <see cref="TryEnterInvocation"/>
    /// already charged and checked, and whose level was released again before its body ran: the
    /// streamed <c>reduce</c> fold charges every step first, in the order the nested demands of the
    /// general fold would make them, and runs each body afterwards (<c>Evaluator.ReduceFold</c>).
    /// It charges nothing and checks nothing; balance it with <see cref="ExitInvocation"/>.
    /// </summary>
    internal void EnterChargedInvocation()
    {
        _depth++;
        if (_depth > PeakDepth) PeakDepth = _depth;
    }

    /// <summary>
    /// FOLD CONTINUATIONS ARE ACCOUNTED SEPARATELY FROM NESTED CALLS (lazy <c>reduce</c>
    /// accumulators, November 2026; C#-only budget policy, no Lean counterpart). A <c>reduce</c>
    /// step that demands its accumulator suspends until the preceding step, or the start, has run:
    /// that suspended step is a fold CONTINUATION. It is one level of the FOLD, never a level of
    /// call nesting: the reducer did not call the preceding step, the fold demanded it. So the
    /// demanded accumulator is evaluated at the depth its fold runs every step at
    /// (<paramref name="foldDepth"/>, the depth open when the fold began), and the suspended
    /// step's own levels are restored when it resumes.
    ///
    /// <para>The dynamic depth of a fold is therefore that of ONE step however long its chain
    /// of accumulators: a fold over any admitted collection stays within
    /// <see cref="EvaluationLimits.MaxDepth"/> exactly when one step does, as it did while every
    /// step ran in a loop. Genuine nesting still counts from that depth: a reducer that calls
    /// itself, or starts another fold, opens its own levels through
    /// <see cref="TryEnterInvocation"/> and <see cref="TryEnterArgumentEvaluation"/>, and reaches
    /// the same ceiling. Nothing is charged: steps, items and string units are untouched, and
    /// every executed step still charges its own invocation. Only the DEPTH is the fold's: a loop
    /// the suspended step started is still running while it waits for the accumulator, so it stays
    /// counted towards the loop-nesting limit (<see cref="TryEnterLoop"/>), and a fold whose every
    /// step keeps a loop waiting holds one running loop per element.</para>
    ///
    /// <para>Returns the suspended depth for <see cref="ExitFoldContinuation"/>, which the caller
    /// invokes from a <c>finally</c>. <see cref="ActiveFoldContinuations"/> and
    /// <see cref="PeakFoldContinuations"/> count the continuations suspended at once.</para>
    /// </summary>
    internal int EnterFoldContinuation(int foldDepth)
    {
        var suspendedDepth = _depth;
        _depth = foldDepth;
        if (++ActiveFoldContinuations > PeakFoldContinuations) PeakFoldContinuations = ActiveFoldContinuations;
        return suspendedDepth;
    }

    /// <summary>
    /// Resumes the step <see cref="EnterFoldContinuation"/> suspended. The demanded accumulator's
    /// own levels are balanced by then (every enter is released by its <c>finally</c>), so the
    /// depth is the fold's again; a difference is an evaluator ownership bug, reported like a
    /// depth underflow.
    /// </summary>
    internal void ExitFoldContinuation(int foldDepth, int suspendedDepth)
    {
        if (_depth != foldDepth || ActiveFoldContinuations <= 0)
            throw new InvalidOperationException("A fold continuation was resumed at a depth its accumulator did not leave balanced.");

        ActiveFoldContinuations--;
        _depth = suspendedDepth;
    }

    /// <summary>
    /// Fold continuations currently suspended by this run: <c>reduce</c> steps waiting for an
    /// accumulator they demanded. Observation only, like <see cref="CurrentDepth"/>.
    /// </summary>
    internal int ActiveFoldContinuations { get; private set; }

    /// <summary>The most fold continuations this run had suspended at once. Observation only.</summary>
    internal int PeakFoldContinuations { get; private set; }

    /// <summary>
    /// The most fold continuations the synchronous evaluator kept nested on its thread's host stack while
    /// this run demanded an accumulator in place: at most <c>FoldTrampoline.HostStackAllowance</c> once
    /// the run's folds continue on the heap, however long they are. Observation only, like
    /// <see cref="PeakFoldContinuations"/>, which counts every suspended step wherever it waits.
    /// </summary>
    internal int PeakHostStackFoldContinuations { get; private set; }

    /// <summary>Records a synchronous in-place accumulator demand with <paramref name="nested"/> continuations on the host stack.</summary>
    internal void NoteHostStackFoldContinuations(int nested)
    {
        if (nested > PeakHostStackFoldContinuations) PeakHostStackFoldContinuations = nested;
    }

    /// <summary>
    /// Accumulator computations this run started as segments of a fold's trampoline: on the heap, at the
    /// trampoline's own frame (<c>FoldTrampoline</c>). Observation only.
    /// </summary>
    internal long HeapFoldSegments => Interlocked.Read(ref _heapFoldSegments);

    private long _heapFoldSegments;

    /// <summary>Counts one accumulator computation started on a fold's trampoline.</summary>
    internal void NoteHeapFoldSegment() => Interlocked.Increment(ref _heapFoldSegments);

    /// <summary>
    /// Steps of this run that a synchronous fold pump suspended with INLINE resumptions: their suspending frames
    /// registered their continuations directly, to be resumed by the runtime in the pump's completion cascade
    /// (<c>FoldTrampoline.TryRunSynchronously</c>). Observation only.
    /// </summary>
    internal long InlineFoldUnwindings => Interlocked.Read(ref _inlineFoldUnwindings);

    private long _inlineFoldUnwindings;

    /// <summary>Counts one step suspended with inline resumptions.</summary>
    internal void NoteInlineFoldUnwinding() => Interlocked.Increment(ref _inlineFoldUnwindings);

    /// <summary>
    /// Of <see cref="InlineFoldUnwindings"/>, the steps whose suspending frames reached beyond the inline
    /// allowances, so that the frames above posted their resumptions through the pump's queue instead.
    /// Observation only.
    /// </summary>
    internal long InlineFoldUnwindingCuts => Interlocked.Read(ref _inlineFoldUnwindingCuts);

    private long _inlineFoldUnwindingCuts;

    /// <summary>Counts one inline unwinding cut by the inline allowances.</summary>
    internal void NoteInlineFoldUnwindingCut() => Interlocked.Increment(ref _inlineFoldUnwindingCuts);

    /// <summary>
    /// Suspensions inside an inline pump's work that began posting their frames' resumptions through the pump's
    /// queue instead (a stack hop, a joined flight, any demand other than the pump's own segment start):
    /// <c>FoldTrampoline.BeginPostingUnwinding</c>. Observation only.
    /// </summary>
    internal long PostedFoldUnwindings => Interlocked.Read(ref _postedFoldUnwindings);

    private long _postedFoldUnwindings;

    /// <summary>Counts one posting unwinding inside an inline pump's work.</summary>
    internal void NotePostedFoldUnwinding() => Interlocked.Increment(ref _postedFoldUnwindings);

    /// <summary>
    /// Frame resumptions this run's fold trampolines received through their scheduling context's queue: a
    /// captured continuation the runtime posted instead of running it inline (<c>FoldTrampoline</c>). Observation
    /// only.
    /// </summary>
    internal long PostedFoldResumptions => Interlocked.Read(ref _postedFoldResumptions);

    private long _postedFoldResumptions;

    /// <summary>Counts one frame resumption posted to a fold trampoline's queue.</summary>
    internal void NotePostedFoldResumption() => Interlocked.Increment(ref _postedFoldResumptions);

    /// <summary>The enforced single-collection item limit.</summary>
    internal int MaxCollectionItems => _maxCollectionItems;

    /// <summary>Item slots materialized so far by this run. Diagnostics and tests only.</summary>
    internal long MaterializedItems => _materializedItems;

    /// <summary>
    /// RESERVES <paramref name="requestedCount"/> item slots for a collection that is
    /// about to be created. Callers MUST call this before allocating — the whole point
    /// is that a rejected request never allocates — and must abandon construction when
    /// it returns an error.
    ///
    /// <para>Both limits are checked before either counter moves, so a rejected
    /// reservation leaves the cumulative total exactly as it was: a failed operation can
    /// never corrupt the budget or make a later legal collection fail. The cumulative
    /// check is written as a subtraction against the remaining headroom so it cannot
    /// overflow for any <see cref="long"/> request.</para>
    ///
    /// <para>The reservation is LOGICAL: an optimized strategy that elides a collection
    /// the generic evaluation would build (the fused pipeline's range source and filtered
    /// list) reserves the same slots at the same point without allocating them, so the
    /// per-collection ceiling and the cumulative budget mean the same thing on every
    /// strategy (Q-09b).</para>
    /// </summary>
    internal EvalError? TryReserveCollection(long requestedCount)
    {
        if (CheckContinuation() is { } terminal) return terminal;

        if (requestedCount < 0)
            throw new ArgumentOutOfRangeException(nameof(requestedCount), requestedCount, "Item count cannot be negative.");

        if (requestedCount > _maxCollectionItems)
            return RetainTerminal(new EvalError.CollectionSizeLimitExceeded(_maxCollectionItems, requestedCount));

        if (requestedCount > _maxMaterializedItems - _materializedItems)
            return RetainTerminal(new EvalError.MaterializationLimitExceeded(_maxMaterializedItems));

        _materializedItems = checked(_materializedItems + requestedCount);
        return null;
    }

    /// <summary>
    /// The largest admitted total count of an expanded supply (including an internal join)
    /// (<see cref="AdmitsTransientExpansion"/>). Diagnostics and tests only (SEC-01 allocation
    /// evidence): never above <see cref="MaxCollectionItems"/>. Kept on the budget deliberately
    /// (SEC-01-FU measurement): the field fills existing object padding, so moving it to test-only
    /// observations would save no production allocation.
    /// </summary>
    internal int PeakTransientExpansion => _peakTransientExpansion;

    /// <summary>
    /// Whether an expanded TRANSIENT item supply may retain <paramref name="expanded"/>
    /// total items (SEC-01): a call's effective argument supply, a postfix selection's
    /// selector supply, a loop step's row supply, and the slot accumulators of list literals,
    /// output captures, written groups and sequence joins. Callers ask BEFORE appending, copying,
    /// or creating the items. The whole destination counts, including written prefix and suffix
    /// slots, so expansion cannot retain a supply larger than one collection may hold.
    ///
    /// <para>The bound is the SAME always-active per-collection ceiling
    /// (<see cref="MaxCollectionItems"/>, configurable downward only). Without it, spreading
    /// individually legal values (<c>F(A*, A*)</c>, recursive collector forwarding
    /// <c>F(xs*, xs*)</c>) built supplies far beyond any collection a run could materialize.
    /// A purely written supply with no spread stays bounded by the admitted source instead.
    /// Internal joins stream AST occurrences and bound every leaf, since a shared DAG can unfold
    /// to many more occurrences than its source nodes.
    /// This is a pure bound, NOT a reservation: the cumulative materialization counter never moves
    /// here (a forwarded cell is not a newly materialized value, and a persistent collection
    /// still reserves its own slots once).</para>
    /// </summary>
    internal bool AdmitsTransientExpansion(long expanded)
    {
        if (expanded > _maxCollectionItems)
            return false;
        if (expanded > _peakTransientExpansion)
            _peakTransientExpansion = (int)expanded;
        return true;
    }

    /// <summary>
    /// The refusal of a transient item supply whose spread expansions passed
    /// <see cref="AdmitsTransientExpansion"/>: <see cref="EvalError.CollectionSizeLimitExceeded"/>
    /// with the supply's full size as <c>Requested</c>, retained as terminal like every resource
    /// limit.
    /// </summary>
    [MethodImpl(MethodImplOptions.NoInlining)]
    internal EvalError RefuseTransientSupply(long requested)
        => RetainTerminal(new EvalError.CollectionSizeLimitExceeded(_maxCollectionItems, requested));

    /// <summary>
    /// HOST-VALUE ADMISSION of one sequence or list node a host operation returned
    /// (<c>Result.AdmitHostOperationValue</c>, SEC-01-FU): its IMMEDIATE item count must fit the
    /// same effective per-collection limit evaluation-built collections obey, or the run ends with
    /// <see cref="EvalError.CollectionSizeLimitExceeded"/>, retained as terminal. A size check, NOT a
    /// reservation: the host constructed the value, so <see cref="MaterializedItems"/> never moves.
    /// </summary>
    internal EvalError? TryAdmitHostCollection(int count)
        => count > _maxCollectionItems
            ? RefuseHostValue(new EvalError.CollectionSizeLimitExceeded(_maxCollectionItems, count))
            : null;

    /// <summary>
    /// HOST-VALUE ADMISSION of one string a host operation returned, at any depth: the per-string
    /// counterpart of <see cref="TryAdmitHostCollection"/>, refused with
    /// <see cref="EvalError.StringSizeLimitExceeded"/>; <see cref="MaterializedStringChars"/> never moves.
    /// </summary>
    internal EvalError? TryAdmitHostString(int length)
        => length > _maxStringLength
            ? RefuseHostValue(new EvalError.StringSizeLimitExceeded(_maxStringLength, length))
            : null;

    [MethodImpl(MethodImplOptions.NoInlining)]
    private EvalError RefuseHostValue(EvalError limit) => CheckContinuation() ?? RetainTerminal(limit);

    /// <summary>The enforced single-string length limit, in UTF-16 code units.</summary>
    internal int MaxStringLength => _maxStringLength;

    /// <summary>String code units materialized so far by this run. Diagnostics and tests only.</summary>
    internal long MaterializedStringChars => _materializedStringChars;

    /// <summary>
    /// RESERVES <paramref name="requestedLength"/> UTF-16 code units for a language string
    /// value that is about to be created. Callers reserve before building the string, and
    /// abandon construction when this returns an error.
    ///
    /// <para>Both limits are checked before either counter moves, so a rejected reservation
    /// leaves the cumulative total untouched. The cumulative check subtracts against
    /// remaining headroom, so it cannot overflow for any <see cref="long"/> request.</para>
    /// </summary>
    internal EvalError? TryReserveString(long requestedLength)
    {
        if (CheckContinuation() is { } terminal) return terminal;

        if (requestedLength < 0)
            throw new ArgumentOutOfRangeException(nameof(requestedLength), requestedLength, "Length cannot be negative.");

        if (requestedLength > _maxStringLength)
            return RetainTerminal(new EvalError.StringSizeLimitExceeded(_maxStringLength, requestedLength));

        if (requestedLength > _maxMaterializedStringChars - _materializedStringChars)
            return RetainTerminal(new EvalError.StringMaterializationLimitExceeded(_maxMaterializedStringChars));

        _materializedStringChars = checked(_materializedStringChars + requestedLength);
        return null;
    }

    /// <summary>
    /// The number of expression-evaluation work checkpoints that make up ONE bulk step
    /// (<see cref="TryChargeExpressionNodeWork"/>): the step is charged by the checkpoint
    /// that completes each block of this many.
    /// </summary>
    internal const int ExpressionCheckpointsPerStep = 4096;

    /// <summary>
    /// Bulk pathological-work bound for expression evaluation: every
    /// <see cref="ExpressionCheckpointsPerStep"/> evaluator work checkpoints charge ONE
    /// step. A checkpoint is the LOGICAL unit the generic evaluator records at the
    /// <c>Eval</c>/<c>EvalCounted</c> dispatch heads and at each expression-spine machine
    /// transition; it is deliberately a cheap operational proxy, not an exact
    /// distinct-AST-node counter. Small ordinary programs stay below the first bulk
    /// block and keep their prior exact step accounting. What this bounds is
    /// re-evaluation blowup that otherwise charges nothing — a reference-shared
    /// (DAG-shaped) host expression evaluates every occurrence, so 25 shared
    /// Binary nodes can demand 2^24 evaluations while every per-invocation budget
    /// stays at zero. With a configured <see cref="EvaluationLimits.MaxSteps"/>
    /// that work is charged in bulk and stops with the ordinary step-limit
    /// error; without one, steps remain unlimited and the run stays in the
    /// documented unbudgeted-compute class.
    ///
    /// <para><b>The unit is strategy-neutral (Q-09b).</b> An optimized strategy that
    /// evaluates a source expression without entering the generic dispatch heads records
    /// the SAME checkpoints, in the same order relative to every other charge, that the
    /// generic evaluation of that expression records: a planned loop expression charges one
    /// per dispatch head and spine transition the generic machine would perform
    /// (<c>LoopOptimizer.EvalLoopExprPlan</c>), and the fused <c>filter</c>→<c>count</c>
    /// pipeline charges the dispatch heads of the stage expressions it elides
    /// (<c>SequencePipelineOptimizer</c>). Step counts are therefore identical on every
    /// strategy, so a configured step budget never has to select one.</para>
    /// </summary>
    internal EvalError? TryChargeExpressionNodeWork()
    {
        // Observed on EVERY checkpoint, not only at batch boundaries: this is the
        // densest chokepoint, so it is what bounds cancellation latency for pure
        // expression work to well under one bulk block.
        if (CheckContinuation() is { } terminal) return terminal;

        if (_expressionEvaluationCheckpointsInBatch < ExpressionCheckpointsPerStep - 1)
        {
            _expressionEvaluationCheckpointsInBatch++;
            _expressionEvaluationCheckpoints++;
            return null;
        }

        // The boundary checkpoint belongs to the step it completes. Commit the batch
        // marker only when that step is admitted: if the error is retained and evaluation
        // continues elsewhere, advancing the marker on rejection would incorrectly admit
        // another block of checkpoints despite an already exhausted step budget.
        if (TryChargeStep() is { } stepError)
            return stepError;

        _expressionEvaluationCheckpointsInBatch = 0;
        _expressionEvaluationCheckpoints++;
        return null;
    }

    private int _expressionEvaluationCheckpointsInBatch;
    private long _expressionEvaluationCheckpoints;

    /// <summary>
    /// The number of structural value-traversal work units that make up ONE bulk step
    /// (<see cref="TryChargeStructuralWork"/>).
    /// </summary>
    internal const int StructuralWorkUnitsPerStep = 4096;

    /// <summary>
    /// Structural value-traversal work units charged so far by this run
    /// (<see cref="TryChargeStructuralWork"/>). Diagnostics and tests only.
    /// </summary>
    internal long ConsumedStructuralWorkUnits => _structuralWorkUnits;

    /// <summary>
    /// Bulk work bound for the structural VALUE walks an evaluator operation performs (SEC-02):
    /// the equality and hash walks of <c>contains</c> and <c>distinct</c>, run through an
    /// operation comparer (<see cref="Result.CreateOperationComparer"/>); since SEC-02-FU every
    /// other evaluator-owned comparison too — <c>==</c>/<c>!=</c>, repeated-name agreement and literal-string matching
    /// (<see cref="Result.EvaluatorValueEquals"/>); and, since SEC-01-FU, the
    /// host-value admission walk (<c>Result.AdmitHostOperationValue</c>, same unit). One unit is one child
    /// slot inspected, one expanded structure completed (equal, unequal, or hashed), or
    /// <see cref="Result.ValueSemanticComparer.StringCharsPerUnit"/> code units of string payload an
    /// equality or hash reads (SEC-02-FU, charged before the read); charging
    /// completions also bounds a deep chain's otherwise inspection-free unwind. A memo hit is the one inspection that
    /// found it, never its subtree again. Top-level fixed-size leaf processing costs nothing;
    /// long string payloads still charge their length. Every <see cref="StructuralWorkUnitsPerStep"/> units
    /// charge ONE step, from a batch of their own: the expression-work checkpoint batch and its
    /// counter (<see cref="ConsumedExpressionCheckpoints"/>) are untouched, and a step stays
    /// one dynamic invocation, one loop iteration, or one bulk block of either kind.
    ///
    /// <para>The walks flush their units here in small blocks, so this is also their
    /// host-cancellation checkpoint (observed first, like every chokepoint). The units are a
    /// deterministic function of the operands' reference graphs and the operation's own memo, never
    /// of timing or configuration; every strategy reaches these builtins through the same
    /// evaluator implementation. As with <see cref="TryChargeExpressionNodeWork"/>, the batch
    /// position advances only past an admitted step, so a refused block cannot admit later work
    /// against an exhausted budget.</para>
    /// </summary>
    internal EvalError? TryChargeStructuralWork(int units)
    {
        if (CheckContinuation() is { } terminal) return terminal;

        if (units <= 0)
            throw new ArgumentOutOfRangeException(nameof(units), units, "Structural work must be positive.");

        var inBatch = _structuralWorkUnitsInBatch + units;
        while (inBatch >= StructuralWorkUnitsPerStep)
        {
            if (TryChargeStep() is { } stepError)
                return stepError;
            inBatch -= StructuralWorkUnitsPerStep;
            _structuralWorkUnits += StructuralWorkUnitsPerStep - _structuralWorkUnitsInBatch;
            _structuralWorkUnitsInBatch = 0;
            units = inBatch;
        }

        _structuralWorkUnitsInBatch = inBatch;
        _structuralWorkUnits += units;
        return null;
    }

    private int _structuralWorkUnitsInBatch;
    private long _structuralWorkUnits;

    /// <summary>
    /// Charges one unit of semantic work (currently: one dynamic invocation, one
    /// loop iteration, one bulk block of 4096 expression-evaluation checkpoints via
    /// <see cref="TryChargeExpressionNodeWork"/>, or one bulk block of 4096 structural
    /// value-traversal units via <see cref="TryChargeStructuralWork"/>). Returns <c>null</c>
    /// when the work may proceed.
    /// </summary>
    internal EvalError? TryChargeStep()
    {
        if (CheckContinuation() is { } terminal) return terminal;

        if (_steps >= _maxSteps)
            return RetainTerminal(new EvalError.EvaluationStepLimitExceeded(_maxSteps));

        _steps++;
        return null;
    }
}
