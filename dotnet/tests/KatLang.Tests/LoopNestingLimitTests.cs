using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using KatLang.Optimizations.Loops;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

/// <summary>
/// THE LOOP-NESTING LIMIT (Constitution Q-39, owner decision of November 28, 2026; C#-only host resource
/// policy — Lean models the unlimited evaluation): <see cref="EvaluationLimits.MaxLoopNesting"/> bounds how
/// many <c>while</c>/<c>repeat</c> loops may be running at once.
///
/// <para><b>The rule.</b> Each executed round counts toward the work limit
/// (<see cref="EvaluationLimits.MaxSteps"/>). Each loop that has started running and has yet to finish
/// counts once toward the nesting limit, including while it waits for another calculation. A loop is
/// admitted once, when its first round is about to run (<see cref="EvaluationBudget.TryEnterLoop"/>, at the
/// head of <c>Evaluator.EvalNeedLoop</c>'s setup, after the stack hop and the host-stack backstop and before
/// the step is projected, planned or invoked); it stays counted through every round, the calculation of its
/// final state, a suspension and a planned loop's handover; and it is released exactly once. With <c>N</c>
/// loops running, loop <c>N + 1</c> is refused with the terminal
/// <see cref="EvalError.EvaluationLoopNestingExceeded"/> carrying the EFFECTIVE limit. A refused loop
/// charges and runs nothing.</para>
///
/// <para><b>Routes.</b> Every program runs on the generic synchronous evaluator, the plan-enabled
/// synchronous evaluator and the asynchronous twin, and the three must agree on the value or the
/// structured failure, on every counter and on the order of the host effects
/// (<see cref="Describe"/>). The synchronous routes run on a thread with stack to spare, because a loop
/// nested through its own step nests host frames; the twin runs on a 1 MiB thread, where it continues a
/// deep recursion on fresh stacks. Q-09a still lets the host-stack backstop stop a synchronous run first:
/// that boundary is pinned on a controlled stack by <see cref="LoopEntryBackstopTests"/> and
/// <see cref="EvaluationLimitsProcessTests"/>.</para>
/// </summary>
public class LoopNestingLimitTests
{
    private const int OneMiB = 1024 * 1024;

    /// <summary>Stack headroom for the synchronous boundary tests, including 1,024 active loops.</summary>
    private const int RoomyStack = 256 * OneMiB;

    private const int DefaultLimit = EvaluationLimits.DefaultMaxLoopNesting;
    private const int Ceiling = EvaluationLimits.MaxSupportedLoopNesting;

    private static readonly string[] AllRoutes = ["generic", "planned", "twin"];

    public static TheoryData<string> Routes()
    {
        var data = new TheoryData<string>();
        foreach (var route in AllRoutes)
            data.Add(route);
        return data;
    }

    private static EvaluationLimits Nesting(int limit) => new() { MaxLoopNesting = limit };

    // ── The host of one run ──────────────────────────────────────────────────────────────────

    private sealed class HostFailure(string message) : Exception(message);

    /// <summary>
    /// One run's host. <c>mark(x)</c> records its argument, in call order: the run's observable effects.
    /// <c>probe(n)</c> records the deepest level reached and can cancel the run's token or throw at a chosen
    /// level. <c>ayield(x)</c> genuinely suspends on the twin route and returns at once on the synchronous
    /// ones, which cannot suspend.
    /// </summary>
    private sealed class Host : IDisposable
    {
        private readonly List<string> _marks = [];
        private long _deepestLevel = -1;
        private int _suspensions;

        public CancellationTokenSource Cancellation { get; } = new();

        public HostFailure Failure { get; } = new("host operation failed");

        public long CancelAtLevel { get; init; } = long.MaxValue;

        public long FailAtLevel { get; init; } = long.MaxValue;

        public long DeepestLevel => Interlocked.Read(ref _deepestLevel);

        public int Suspensions => Volatile.Read(ref _suspensions);

        public string Marks
        {
            get
            {
                lock (_marks)
                    return string.Join(",", _marks);
            }
        }

        public void Dispose() => Cancellation.Dispose();

        public HostOperations Operations(bool twinRoute)
        {
            var mark = HostOperation.Create("mark", (arguments, _) =>
            {
                lock (_marks)
                    _marks.Add(SemanticExplorerHarness.Neutral(arguments[0]));
                return arguments[0];
            }, "x");
            var probe = HostOperation.Create("probe", (arguments, _) => Probe(arguments[0]), "x");
            return twinRoute
                ? HostOperations.Create(mark, probe, HostOperation.CreateAsync("ayield", async (arguments, _) =>
                {
                    await Task.Yield();
                    Interlocked.Increment(ref _suspensions);
                    return arguments[0];
                }, "x"))
                : HostOperations.Create(mark, probe, HostOperation.Create("ayield", (arguments, _) => arguments[0], "x"));
        }

        private Result Probe(Result value)
        {
            var level = (long)((Result.Atom)value).Value;
            if (level > Interlocked.Read(ref _deepestLevel))
                Interlocked.Exchange(ref _deepestLevel, level);
            if (level == CancelAtLevel)
                Cancellation.Cancel();
            if (level == FailAtLevel)
                throw Failure;
            return value;
        }
    }

    /// <summary>
    /// Records the run's budget at a zero-argument property read (the cache key's run identity IS the budget),
    /// so a synchronous run that ends with an exception still leaves its budget observable. The twin route
    /// uses <see cref="PassThroughAsyncZeroArgPropertyResultCache"/> for the same purpose.
    /// </summary>
    private sealed class BudgetRecordingCache : IZeroArgPropertyResultCache
    {
        private readonly RunScopedZeroArgPropertyResultCache _inner = new();

        public EvaluationBudget? ObservedBudget { get; private set; }

        public bool ReadObtainsPublishedValue(ZeroArgPropertyCacheKey key) => _inner.ReadObtainsPublishedValue(key);

        public EvalResult<ZeroArgPropertyResult> GetOrEvaluate(
            ZeroArgPropertyExecution execution, Func<EvalResult<ZeroArgPropertyResult>> evaluate)
        {
            ObservedBudget = (EvaluationBudget)execution.RunIdentity;
            return _inner.GetOrEvaluate(execution, evaluate);
        }

        public EvalResult<ZeroArgPropertyResult> Invoke(
            ZeroArgPropertyExecution execution, Func<EvalResult<ZeroArgPropertyResult>> evaluate)
        {
            ObservedBudget = (EvaluationBudget)execution.RunIdentity;
            return _inner.Invoke(execution, evaluate);
        }
    }

    // ── One observed run ─────────────────────────────────────────────────────────────────────

    private sealed record Outcome(
        bool Completed,
        EvalResult<Evaluator.CountedResult> Result,
        Exception? Thrown,
        EvaluationBudget? Budget,
        Host Host,
        LoopOptimizationDiagnosticsSnapshot Loops,
        EvaluationObservations Observations)
    {
        public EvaluationBudget RequiredBudget
            => Budget ?? throw new Xunit.Sdk.XunitException("the run's budget was not observed");

        public EvalError Terminal
        {
            get
            {
                Assert.True(Completed && Result.IsError, "expected a returned evaluation failure, got " + Describe(this));
                return Result.Error.UnwrapContext();
            }
        }
    }

    /// <summary>
    /// Runs <paramref name="source"/> on one route with its own host, and hands back the outcome with the
    /// run's budget. The synchronous routes run on a <see cref="RoomyStack"/> thread and the twin on a 1 MiB
    /// thread (no synchronization context on either). <paramref name="recordBudget"/> routes the synchronous
    /// run through <see cref="BudgetRecordingCache"/>, for a run expected to end with an exception; the
    /// program must then read a zero-argument property before it can throw.
    /// </summary>
    private static Outcome Evaluate(
        string source, string route, EvaluationLimits? limits = null, Host? host = null, bool recordBudget = false)
    {
        var owner = host ?? new Host();
        var twinRoute = route == "twin";
        var operations = owner.Operations(twinRoute);
        var parsed = Parser.Parse(source, new RunOptions { HostOperations = operations });
        Assert.False(parsed.HasErrors, string.Join(Environment.NewLine, parsed.Diagnostics.Select(static d => d.Message)));
        var program = new Expr.AlgorithmExpr(parsed.Root);
        var loops = new LoopOptimizationDiagnostics();
        var observations = new EvaluationObservations();

        Outcome Run()
        {
            if (twinRoute)
            {
                var cache = new PassThroughAsyncZeroArgPropertyResultCache();
                try
                {
                    var (result, budget) = Evaluator.RunCountedObservedAsync(
                        program, limits, cache, loops, observations: observations, hostOperations: operations,
                        cancellationToken: owner.Cancellation.Token).AsTask().GetAwaiter().GetResult();
                    Assert.True(budget.IsAsynchronousRun, "the twin route was requested but the run stayed synchronous");
                    return new(true, result, null, budget, owner, loops.GetSnapshot(), observations);
                }
                catch (Exception thrown)
                {
                    return new(false, default, thrown, cache.ObservedBudget, owner, loops.GetSnapshot(), observations);
                }
            }

            var recording = recordBudget ? new BudgetRecordingCache() : null;
            try
            {
                var (result, budget) = Evaluator.RunCountedObserved(
                    program, limits, enableOptimizations: route == "planned", recording, loops, observations: observations,
                    hostOperations: operations, cancellationToken: owner.Cancellation.Token);
                return new(true, result, null, budget, owner, loops.GetSnapshot(), observations);
            }
            catch (Exception thrown)
            {
                return new(false, default, thrown, recording?.ObservedBudget, owner, loops.GetSnapshot(), observations);
            }
        }

        return AstStructuralDepthProcessTests.RunOnThreadWithStack(twinRoute ? OneMiB : RoomyStack, Run);
    }

    /// <summary>
    /// Everything the three routes must agree on: the value with its emitted count or the whole structured
    /// failure (kind, payload, span and every context frame), every counter of the budget, the running and
    /// peak loop counts, and the host effects in order.
    /// </summary>
    private static string Describe(Outcome outcome)
    {
        var verdict = outcome.Thrown is { } thrown
            ? "threw " + thrown.GetType().Name
            : outcome.Result.IsError
                ? LoopDiagnosticParityAssertions.DescribeErrorTree(outcome.Result.Error).TrimEnd()
                : $"ok {SemanticExplorerHarness.Neutral(outcome.Result.Value.Value)} #{outcome.Result.Value.EmittedCount}";
        return outcome.Budget is { } budget
            ? $"{verdict} | {Counters(budget)} marks=[{outcome.Host.Marks}]"
            : $"{verdict} | <no budget> marks=[{outcome.Host.Marks}]";
    }

    private static string Counters(EvaluationBudget budget)
        => $"steps={budget.ConsumedSteps} checkpoints={budget.ConsumedExpressionCheckpoints} depth={budget.CurrentDepth}"
            + $" peakDepth={budget.PeakDepth} loops={budget.CurrentLoopNesting} peakLoops={budget.PeakLoopNesting}"
            + $" items={budget.MaterializedItems} strings={budget.MaterializedStringChars}";

    /// <summary>The same program on the three routes: one description, returned with the generic run.</summary>
    private static Outcome OnEveryRoute(string source, EvaluationLimits? limits = null)
    {
        var generic = Evaluate(source, "generic", limits);
        var expected = Describe(generic);
        foreach (var route in AllRoutes.Skip(1))
        {
            var actual = Describe(Evaluate(source, route, limits));
            Assert.True(expected == actual, $"{route} differs from generic under {limits}:\n  generic: {expected}\n  {route}: {actual}\n{source}");
        }

        return generic;
    }

    private static void AssertValue(Outcome outcome, string neutral, int peakLoops)
    {
        Assert.True(outcome.Completed && !outcome.Result.IsError, "expected a value, got " + Describe(outcome));
        Assert.Equal(neutral, SemanticExplorerHarness.Neutral(outcome.Result.Value.Value));
        Assert.Equal(1, outcome.Result.Value.EmittedCount);
        Assert.Equal(peakLoops, outcome.RequiredBudget.PeakLoopNesting);
        AssertReleased(outcome);
    }

    /// <summary>
    /// The refusal: the new terminal resource limit with the effective limit, unframed (a resource limit takes
    /// no context frame on the way out) and positioned at the refused loop's own call, with exactly
    /// <paramref name="limit"/> loops having run at once.
    /// </summary>
    private static EvalError.EvaluationLoopNestingExceeded AssertRefused(Outcome outcome, int limit)
    {
        var refusal = Assert.IsType<EvalError.EvaluationLoopNestingExceeded>(outcome.Terminal);
        Assert.Equal(limit, refusal.Limit);
        Assert.Same(refusal, outcome.Result.Error);
        Assert.True(outcome.Result.Error.IsResourceLimit);
        Assert.Equal(KatLangErrorCode.EvaluationLoopNestingExceeded, outcome.Result.Error.Code);
        // The ordinary resource-error span: the admission returns the refusal unspanned, and the refused
        // loop's call boundary attaches its own span.
        Assert.NotNull(refusal.Span);
        Assert.Equal(limit, outcome.RequiredBudget.PeakLoopNesting);
        // Terminal for the run: the budget retained it, so every later chokepoint reports it. What it holds
        // is the refusal as the admission built it, or the same refusal with the span a boundary attached
        // on the way out (the budget prefers a positioned copy of the failure it already holds).
        var retained = Assert.IsType<EvalError.EvaluationLoopNestingExceeded>(outcome.RequiredBudget.RetainedTerminalFailure);
        Assert.Equal(retained with { Span = null }, refusal with { Span = null });
        Assert.True(retained.Span is null || retained.Span == refusal.Span, $"retained at {SpanOf(retained)}, returned at {SpanOf(refusal)}");
        Assert.Same(retained, outcome.RequiredBudget.CheckContinuation());
        AssertReleased(outcome);
        return refusal;
    }

    /// <summary>
    /// The steps a run charges for its expression work: one per completed block of
    /// <see cref="EvaluationBudget.ExpressionCheckpointsPerStep"/> checkpoints, on top of one per invocation
    /// and per loop round.
    /// </summary>
    private static long BulkSteps(EvaluationBudget budget)
        => budget.ConsumedExpressionCheckpoints / EvaluationBudget.ExpressionCheckpointsPerStep;

    private static string SpanOf(EvalError error)
        => error.Span is { } span ? $"{span.Start.Line}:{span.Start.Column}-{span.End.Line}:{span.End.Column}" : "none";

    /// <summary>Every admitted loop and every admitted depth level was released, and the run has ended.</summary>
    private static void AssertReleased(Outcome outcome)
    {
        var budget = outcome.RequiredBudget;
        Assert.True(budget.CurrentLoopNesting == 0, $"{budget.CurrentLoopNesting} loop(s) still counted: {Describe(outcome)}");
        Assert.True(budget.CurrentDepth == 0, $"{budget.CurrentDepth} depth level(s) still open: {Describe(outcome)}");
        Assert.Equal(0, budget.ActiveFoldContinuations);
        Assert.InRange(budget.PeakLoopNesting, 0, budget.MaxLoopNesting);
        Assert.False(budget.CarriesHostTermination);
        // Balanced, not merely non-positive: one more release is the fail-loud underflow, which mutates
        // nothing (a double release during the run would have thrown there and then).
        Assert.Throws<InvalidOperationException>(budget.ExitLoop);
        Assert.Equal(0, budget.CurrentLoopNesting);
    }

    // ── 1. The host option ───────────────────────────────────────────────────────────────────

    [Fact]
    public void TheOption_DefaultsTo1024_ClampsAbove4096_AndRejectsZeroAndNegativeValues()
    {
        Assert.Equal(1024, EvaluationLimits.DefaultMaxLoopNesting);
        Assert.Equal(4096, EvaluationLimits.MaxSupportedLoopNesting);

        Assert.Null(new EvaluationLimits().MaxLoopNesting);
        Assert.Null(EvaluationLimits.Default.MaxLoopNesting);
        Assert.Equal(1024, new EvaluationLimits().EffectiveMaxLoopNesting);
        Assert.Equal(1024, EvaluationBudget.Create(null).MaxLoopNesting);

        foreach (var (configured, effective) in new[]
                 {
                     (1, 1), (2, 2), (128, 128), (1023, 1023), (1024, 1024), (1025, 1025), (4095, 4095), (4096, 4096),
                     (4097, 4096), (65_536, 4096), (int.MaxValue, 4096),
                 })
        {
            var limits = Nesting(configured);
            // The option keeps what the host wrote; the run enforces the clamped value.
            Assert.Equal(configured, limits.MaxLoopNesting);
            Assert.Equal(effective, limits.EffectiveMaxLoopNesting);
            Assert.Equal(effective, EvaluationBudget.Create(limits).MaxLoopNesting);
        }

        foreach (var rejected in new[] { 0, -1, -1024, int.MinValue })
        {
            var refused = Assert.Throws<ArgumentOutOfRangeException>(() => Nesting(rejected));
            Assert.Equal(nameof(EvaluationLimits.MaxLoopNesting), refused.ParamName);
            Assert.Equal(rejected, refused.ActualValue);
            // The existing host-option convention: MaxDepth and MaxSteps reject the same values the same way.
            Assert.Equal(
                Assert.Throws<ArgumentOutOfRangeException>(() => new EvaluationLimits { MaxDepth = rejected }).GetType(),
                refused.GetType());
        }

        // `with` re-validates, and an unset option stays unset.
        Assert.Throws<ArgumentOutOfRangeException>(() => EvaluationLimits.Default with { MaxLoopNesting = 0 });
        Assert.Null((Nesting(7) with { MaxLoopNesting = null }).MaxLoopNesting);
    }

    [Fact]
    public void TheOption_IsIndependentOfMaxDepthAndMaxSteps()
    {
        // Lowering one leaves the others' allowances as they were.
        var shallowCalls = new EvaluationLimits { MaxDepth = 1, MaxSteps = 1 };
        Assert.Equal(DefaultLimit, shallowCalls.EffectiveMaxLoopNesting);
        Assert.Equal(DefaultLimit, EvaluationBudget.Create(shallowCalls).MaxLoopNesting);

        var oneLoop = Nesting(1);
        Assert.Null(oneLoop.MaxDepth);
        Assert.Null(oneLoop.MaxSteps);
        Assert.Equal(EvaluationLimits.MaxSupportedDepth, oneLoop.EffectiveMaxDepth);
        Assert.Null(oneLoop.EffectiveMaxSteps);
        Assert.Equal(EvaluationLimits.MaxSupportedDepth, EvaluationBudget.Create(oneLoop).MaxDepth);

        // Record equality distinguishes the option like every other one.
        Assert.Equal(Nesting(5), Nesting(5));
        Assert.NotEqual(Nesting(5), Nesting(6));
        Assert.NotEqual(new EvaluationLimits(), Nesting(DefaultLimit));
    }

    // ── 2. The budget protocol ───────────────────────────────────────────────────────────────

    private static (long Steps, long Checkpoints, int Depth, int PeakDepth, long Items, long Strings) OtherCounters(EvaluationBudget budget)
        => (budget.ConsumedSteps, budget.ConsumedExpressionCheckpoints, budget.CurrentDepth, budget.PeakDepth,
            budget.MaterializedItems, budget.MaterializedStringChars);

    [Fact]
    public void BelowTheLimit_TheAdmissionOnlyCounts_AndObservesNothing()
    {
        // An exhausted step budget, a retained terminal failure and a cancelled token: every chokepoint that
        // observes the run would report one of them. An admission below the limit observes none (Q-09b).
        using var cancellation = new CancellationTokenSource();
        var budget = EvaluationBudget.Create(new EvaluationLimits { MaxSteps = 1, MaxLoopNesting = 3 }, cancellationToken: cancellation.Token);
        Assert.Null(budget.TryChargeStep());
        var stepLimit = Assert.IsType<EvalError.EvaluationStepLimitExceeded>(budget.TryChargeStep());
        var before = OtherCounters(budget);
        cancellation.Cancel();

        Assert.Null(budget.TryEnterLoop());
        Assert.Equal((1, 1), (budget.CurrentLoopNesting, budget.PeakLoopNesting));
        Assert.Null(budget.TryEnterLoop());
        Assert.Null(budget.TryEnterLoop());
        Assert.Equal((3, 3), (budget.CurrentLoopNesting, budget.PeakLoopNesting));
        Assert.Equal(before, OtherCounters(budget));

        // A sibling reuses the released slot, and the peak is a high-water mark.
        budget.ExitLoop();
        Assert.Equal((2, 3), (budget.CurrentLoopNesting, budget.PeakLoopNesting));
        Assert.Null(budget.TryEnterLoop());
        budget.ExitLoop();
        budget.ExitLoop();
        budget.ExitLoop();
        Assert.Equal((0, 3), (budget.CurrentLoopNesting, budget.PeakLoopNesting));
        Assert.Equal(before, OtherCounters(budget));
        Assert.Throws<InvalidOperationException>(budget.ExitLoop);
        Assert.Equal(0, budget.CurrentLoopNesting);

        // The run's own chokepoints still own the verdict: the cancellation, ahead of the retained step limit.
        Assert.Equal(cancellation.Token, Assert.Throws<OperationCanceledException>(() => budget.CheckContinuation()).CancellationToken);
        Assert.Equal(cancellation.Token, Assert.Throws<OperationCanceledException>(() => budget.TryChargeStep()).CancellationToken);
        Assert.Equal(before, OtherCounters(budget));
        Assert.Equal(1, stepLimit.Limit);
    }

    [Fact]
    public void AtTheLimit_TheRefusalIsTheRunsTerminalFailure_AndMutatesNothing()
    {
        var budget = EvaluationBudget.Create(new EvaluationLimits { MaxLoopNesting = 2, MaxSteps = 100 });
        Assert.Null(budget.TryChargeStep());
        Assert.Null(budget.TryEnterLoop());
        Assert.Null(budget.TryEnterLoop());
        var before = OtherCounters(budget);

        var refusal = Assert.IsType<EvalError.EvaluationLoopNestingExceeded>(budget.TryEnterLoop());

        Assert.Equal(2, refusal.Limit);
        Assert.True(refusal.IsResourceLimit);
        Assert.True(refusal.IsTerminalForRun);
        Assert.Null(refusal.Span);
        Assert.Equal(KatLangErrorCode.EvaluationLoopNestingExceeded, refusal.Code);
        // A refused loop was never admitted: no step, no depth, no peak, no loop — and no release is owed.
        Assert.Equal(before, OtherCounters(budget));
        Assert.Equal((2, 2), (budget.CurrentLoopNesting, budget.PeakLoopNesting));
        // Terminal for the run: every later chokepoint returns it and admits nothing.
        Assert.Same(refusal, budget.CheckContinuation());
        Assert.Same(refusal, budget.TryChargeStep());
        Assert.Same(refusal, budget.TryEnterInvocation());
        Assert.Same(refusal, budget.TryEnterArgumentEvaluation());
        Assert.Same(refusal, budget.TryChargeExpressionNodeWork());
        Assert.Same(refusal, budget.TryEnterLoop());
        Assert.Equal(before, OtherCounters(budget));
        Assert.Equal((2, 2), (budget.CurrentLoopNesting, budget.PeakLoopNesting));

        // The two admitted loops still release exactly once each.
        budget.ExitLoop();
        budget.ExitLoop();
        Assert.Equal((0, 2), (budget.CurrentLoopNesting, budget.PeakLoopNesting));
        Assert.Throws<InvalidOperationException>(budget.ExitLoop);
    }

    [Fact]
    public void AtTheLimit_AnUnreportedStepExhaustionIsNotReportedByTheRefusal()
    {
        // The last permitted step is used but nothing has asked for another: the refusal reads no semantic
        // limit of its own accord, so the nesting error is the verdict (the 258-step collision, in miniature).
        var budget = EvaluationBudget.Create(new EvaluationLimits { MaxLoopNesting = 1, MaxSteps = 1 });
        Assert.Null(budget.TryChargeStep());
        Assert.Null(budget.CheckContinuation());
        Assert.Null(budget.TryEnterLoop());

        var refusal = Assert.IsType<EvalError.EvaluationLoopNestingExceeded>(budget.TryEnterLoop());

        Assert.Equal(1, refusal.Limit);
        Assert.Equal(1, budget.ConsumedSteps);
    }

    [Fact]
    public void AtTheLimit_AFailureTheRunAlreadyRetainedKeepsItsPlace()
    {
        var budget = EvaluationBudget.Create(new EvaluationLimits { MaxLoopNesting = 1, MaxSteps = 1 });
        Assert.Null(budget.TryEnterLoop());
        Assert.Null(budget.TryChargeStep());
        var stepLimit = Assert.IsType<EvalError.EvaluationStepLimitExceeded>(budget.TryChargeStep());
        var before = OtherCounters(budget);

        Assert.Same(stepLimit, budget.TryEnterLoop());
        Assert.Same(stepLimit, budget.CheckContinuation());
        Assert.Same(stepLimit, budget.RetainedTerminalFailure);
        Assert.Equal(before, OtherCounters(budget));
        Assert.Equal((1, 1), (budget.CurrentLoopNesting, budget.PeakLoopNesting));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void AtTheLimit_HostCancellationPreemptsTheRefusal_WithTheRunsToken(bool insideTheTwinBoundary)
    {
        using var cancellation = new CancellationTokenSource();
        var budget = EvaluationBudget.Create(Nesting(1), cancellationToken: cancellation.Token);
        if (insideTheTwinBoundary)
        {
            budget.MarkAsynchronousRun();
            budget.OpenHostTerminationBoundary();
        }

        Assert.Null(budget.TryEnterLoop());
        var before = OtherCounters(budget);
        cancellation.Cancel();

        if (insideTheTwinBoundary)
        {
            // Carried by value: the marker, never the nesting error; the entry point rethrows the cancellation.
            var marker = budget.TryEnterLoop();
            Assert.True(marker!.IsHostTermination);
            Assert.Same(EvalError.HostTermination.Marker, marker);
            budget.CloseHostTerminationBoundary();
            Assert.Equal(cancellation.Token, Assert.Throws<OperationCanceledException>(budget.RethrowHostTermination).CancellationToken);
        }
        else
        {
            Assert.Equal(cancellation.Token, Assert.Throws<OperationCanceledException>(() => budget.TryEnterLoop()).CancellationToken);
            budget.RethrowHostTermination();
        }

        // Cancellation is host demand: nothing moved, and no limit verdict was retained behind it.
        Assert.Null(budget.RetainedTerminalFailure);
        Assert.Equal(before, OtherCounters(budget));
        Assert.Equal((1, 1), (budget.CurrentLoopNesting, budget.PeakLoopNesting));
        budget.ExitLoop();
        Assert.Equal(0, budget.CurrentLoopNesting);
    }

    [Fact]
    public void AtTheLimit_ARetainedHostExceptionPreemptsTheRefusal_AndIsRethrownAsTheSameObject()
    {
        var budget = EvaluationBudget.Create(Nesting(1));
        budget.MarkAsynchronousRun();
        budget.OpenHostTerminationBoundary();
        Assert.Null(budget.TryEnterLoop());
        var failure = new HostFailure("host operation failed");
        Assert.True(budget.RetainHostTermination(failure).IsHostTermination);
        var before = OtherCounters(budget);

        // The refused descent cannot absorb the host failure: the marker comes back, and it is not a resource
        // limit, so it is never handed to RetainTerminal.
        var marker = budget.TryEnterLoop();
        Assert.Same(EvalError.HostTermination.Marker, marker);
        Assert.Equal(before, OtherCounters(budget));
        Assert.Equal((1, 1), (budget.CurrentLoopNesting, budget.PeakLoopNesting));

        budget.CloseHostTerminationBoundary();
        Assert.Same(failure, Assert.Throws<HostFailure>(budget.RethrowHostTermination));
        // No nesting error was retained behind the host failure.
        Assert.Null(budget.RetainedTerminalFailure);
        Assert.Null(budget.CheckContinuation());
        budget.ExitLoop();
        Assert.Equal(0, budget.CurrentLoopNesting);
    }

    [Fact]
    public void IndependentRuns_HaveIndependentCounts()
    {
        var limits = Nesting(1);
        var first = EvaluationBudget.Create(limits);
        var second = EvaluationBudget.Create(limits);
        Assert.Null(first.TryEnterLoop());
        Assert.IsType<EvalError.EvaluationLoopNestingExceeded>(first.TryEnterLoop());

        // The shared limits object carries no counter: the second run starts at zero and has its own verdict.
        Assert.Equal((0, 0), (second.CurrentLoopNesting, second.PeakLoopNesting));
        Assert.Null(second.CheckContinuation());
        Assert.Null(second.TryEnterLoop());
        second.ExitLoop();
        Assert.Equal((0, 1), (second.CurrentLoopNesting, second.PeakLoopNesting));
        Assert.Equal((1, 1), (first.CurrentLoopNesting, first.PeakLoopNesting));
    }

    [Fact]
    public void TheScope_ReleasesAnAdmittedLoopOnce_AndARefusedOneNever()
    {
        var budget = EvaluationBudget.Create(Nesting(1));
        var ctx = Evaluator.EvalCtx.Empty with { Budget = budget };

        using (Evaluator.EnterActiveLoop(ctx, out var admittedRefusal))
        {
            Assert.Null(admittedRefusal);
            Assert.Equal(1, budget.CurrentLoopNesting);

            using (Evaluator.EnterActiveLoop(ctx, out var refusal))
            {
                Assert.IsType<EvalError.EvaluationLoopNestingExceeded>(refusal);
                Assert.Equal(1, budget.CurrentLoopNesting);
            }

            // Disposing the refused scope released nothing.
            Assert.Equal(1, budget.CurrentLoopNesting);
        }

        Assert.Equal((0, 1), (budget.CurrentLoopNesting, budget.PeakLoopNesting));
        default(Evaluator.ActiveLoop).Dispose();
        Assert.Equal(0, budget.CurrentLoopNesting);
    }

    /// <summary>
    /// The counter and the scope allocate nothing per loop: a struct over the run's budget and three
    /// integers on it. Coarse and in-process (the strict form needs the GC-isolated child): thousands of
    /// successful admissions and releases stay far below one object per operation.
    /// </summary>
    [Fact]
    public void SuccessfulAdmissionAndRelease_AllocateNothingPerLoop()
    {
        var budget = EvaluationBudget.Create(Nesting(4));
        var ctx = Evaluator.EvalCtx.Empty with { Budget = budget };
        const int rounds = 20_000;

        static void Cycle(Evaluator.EvalCtx ctx, int rounds)
        {
            for (var round = 0; round < rounds; round++)
            {
                using var outer = Evaluator.EnterActiveLoop(ctx, out var outerRefusal);
                using var inner = Evaluator.EnterActiveLoop(ctx, out var innerRefusal);
                if (outerRefusal is not null || innerRefusal is not null)
                    throw new InvalidOperationException("an admission below the limit was refused");
            }
        }

        Cycle(ctx, 64);
        var before = GC.GetAllocatedBytesForCurrentThread();
        Cycle(ctx, rounds);
        var allocated = GC.GetAllocatedBytesForCurrentThread() - before;

        // 40,000 admissions and releases: one 24-byte object each would be 960,000 bytes. The bound allows
        // for the counter's ~8 KB quantum and an unrelated background allocation.
        Assert.True(allocated < 32 * 1024, $"{allocated:N0} bytes for {2 * rounds:N0} admitted loops");
        Assert.Equal((0, 2), (budget.CurrentLoopNesting, budget.PeakLoopNesting));
    }

    // ── 3. The acceptance programs ───────────────────────────────────────────────────────────

    private const string SequentialRounds = "Advance(x) = x + 1\nAdvance(0).repeat(1000)";

    [Fact]
    public void AThousandSequentialRounds_NeedOneSlot()
    {
        var unlimited = OnEveryRoute(SequentialRounds);
        var limited = OnEveryRoute(SequentialRounds, Nesting(1));

        AssertValue(limited, "1000", peakLoops: 1);
        // One step per executed round (and the bulk steps of the rounds' expression work), nothing for the
        // loop itself: the limit observes the run, it never changes it.
        Assert.Equal(1000 + BulkSteps(limited.RequiredBudget), limited.RequiredBudget.ConsumedSteps);
        Assert.Equal(1, BulkSteps(limited.RequiredBudget));
        Assert.Equal(Describe(unlimited), Describe(limited));
        // The plan-enabled route really planned the loop, and its rounds are the generic ones.
        var planned = Evaluate(SequentialRounds, "planned", Nesting(1));
        Assert.Equal(1, planned.Loops.OptimizedLoopHits);
        Assert.Equal(1000, planned.Loops.LoopIterations);
    }

    private const string NestedRepeats = "AddOne(x) = mark(x) + 1\nAddThree(x) = AddOne(x).repeat(3)\nAddThree(0).repeat(4)";

    [Fact]
    public void ALoopInsideALoopStep_NeedsTwoSlots_AndIsRefusedAtOneBeforeItsStepRuns()
    {
        var unlimited = OnEveryRoute(NestedRepeats);
        var atTwo = OnEveryRoute(NestedRepeats, Nesting(2));

        AssertValue(atTwo, "12", peakLoops: 2);
        Assert.Equal("0,1,2,3,4,5,6,7,8,9,10,11", atTwo.Host.Marks);
        // Four outer rounds, twelve inner rounds, twelve host calls.
        Assert.Equal(28, atTwo.RequiredBudget.ConsumedSteps);
        Assert.Equal(Describe(unlimited), Describe(atTwo));

        var atOne = OnEveryRoute(NestedRepeats, Nesting(1));
        AssertRefused(atOne, limit: 1);
        // The first inner loop was refused before AddOne ran: one outer round charged, and no effect.
        Assert.Equal(1, atOne.RequiredBudget.ConsumedSteps);
        Assert.Equal("", atOne.Host.Marks);
        AssertOnTheUnlimitedTrajectory(NestedRepeats, atOne);
    }

    [Fact]
    public void AZeroRoundRepeat_TakesNoSlot_AtTheLimit()
    {
        // The inner repeat runs no round: it is never admitted, so a limit of one holds the outer loop alone.
        const string source = "Idle(x) = mark(x) + 100\nOuter(x) = Idle(x).repeat(0) + 1\nOuter(0).repeat(3)";
        var unlimited = OnEveryRoute(source);
        var atOne = OnEveryRoute(source, Nesting(1));

        AssertValue(atOne, "3", peakLoops: 1);
        Assert.Equal("", atOne.Host.Marks);
        Assert.Equal(3, atOne.RequiredBudget.ConsumedSteps);
        Assert.Equal(Describe(unlimited), Describe(atOne));

        // A zero-round repeat alone holds no slot at all.
        var alone = OnEveryRoute("Idle(x) = x + 100\nIdle(7).repeat(0)", Nesting(1));
        AssertValue(alone, "7", peakLoops: 0);
        Assert.Equal(0, alone.RequiredBudget.ConsumedSteps);
    }

    [Fact]
    public void AWhileWhoseFirstStepReturnsAFalseFlag_StillTakesItsSlot()
    {
        // The flag read IS a round: it charges a step and invokes the step's condition, so the loop is running.
        const string alone = "Never(x) = mark(x) + 100, false\nNever(5).while";
        var single = OnEveryRoute(alone, Nesting(1));
        AssertValue(single, "5", peakLoops: 1);
        Assert.Equal(1, single.RequiredBudget.ConsumedSteps);
        // `false` returned the incoming state without forming the earlier row.
        Assert.Equal("", single.Host.Marks);

        const string nested = "Never(x) = mark(x) + 100, false\nOuter(x) = Never(x).while + 1\nOuter(0).repeat(3)";
        var unlimited = OnEveryRoute(nested);
        var atTwo = OnEveryRoute(nested, Nesting(2));
        AssertValue(atTwo, "3", peakLoops: 2);
        Assert.Equal(6, atTwo.RequiredBudget.ConsumedSteps);
        Assert.Equal(Describe(unlimited), Describe(atTwo));

        var atOne = OnEveryRoute(nested, Nesting(1));
        AssertRefused(atOne, limit: 1);
        Assert.Equal(1, atOne.RequiredBudget.ConsumedSteps);
        Assert.Equal("", atOne.Host.Marks);
        AssertOnTheUnlimitedTrajectory(nested, atOne);
    }

    [Fact]
    public void AWhileKeepsItsSlotWhileDemandingItsFinalState()
    {
        // The false flag is independent of x. Returning the incoming state is the first
        // demand on x, which starts another loop before the while can finish.
        const string source = "Inc(x) = mark(x) + 1\nStop(x) = x, false\nStop(Inc(9).repeat(1)).while";
        var success = OnEveryRoute(source, Nesting(2));
        AssertValue(success, "10", peakLoops: 2);
        Assert.Equal("9", success.Host.Marks);

        var refused = OnEveryRoute(source, Nesting(1));
        AssertRefused(refused, limit: 1);
        Assert.Equal(1, refused.RequiredBudget.ConsumedSteps);
        Assert.Empty(refused.Host.Marks);
    }

    [Fact]
    public void SiblingLoops_ReuseTheSlot()
    {
        const string source = "Up(x) = x + 1\nDown(x) = x - 1, x > -3\nUp(0).repeat(5) + Down(0).while[0] + Up(10).repeat(2)";
        var atOne = OnEveryRoute(source, Nesting(1));

        Assert.True(atOne.Completed && !atOne.Result.IsError, Describe(atOne));
        Assert.Equal(1, atOne.RequiredBudget.PeakLoopNesting);
        AssertReleased(atOne);
        Assert.Equal(Describe(OnEveryRoute(source)), Describe(atOne));
    }

    private static string Descend(int levels) => $"Descend(0) = 0\nDescend(n) = Descend(n - 1).repeat(1)\nDescend({levels})";

    [Fact]
    public void ARecursionThroughLoopSteps_KeepsOneLoopRunningPerLevel()
    {
        var atFour = OnEveryRoute(Descend(4), Nesting(4));
        AssertValue(atFour, "0", peakLoops: 4);
        // The root call and one round per loop.
        Assert.Equal(5, atFour.RequiredBudget.ConsumedSteps);
        Assert.Equal(Describe(OnEveryRoute(Descend(4))), Describe(atFour));

        var atThree = OnEveryRoute(Descend(4), Nesting(3));
        AssertRefused(atThree, limit: 3);
        // The root call and the rounds of the three admitted loops; the fourth loop charged nothing.
        Assert.Equal(4, atThree.RequiredBudget.ConsumedSteps);
        AssertOnTheUnlimitedTrajectory(Descend(4), atThree);
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(128)]
    public void TheEffectiveLimit_AdmitsExactlyThatManyRunningLoops_OnEveryRoute(int limit)
    {
        var limits = Nesting(limit);
        var below = OnEveryRoute(Descend(limit - 1), limits);
        AssertValue(below, "0", peakLoops: limit - 1);

        var exact = OnEveryRoute(Descend(limit), limits);
        AssertValue(exact, "0", peakLoops: limit);
        Assert.Equal(limit + 1 + BulkSteps(exact.RequiredBudget), exact.RequiredBudget.ConsumedSteps);

        var above = OnEveryRoute(Descend(limit + 1), limits);
        var refusal = AssertRefused(above, limit);
        // The refused loop's own call, `Descend(n - 1).repeat(1)` on line 2.
        Assert.Equal("2:14-2:38", SpanOf(refusal));
        // The refused loop charged no round: the root call and one round per admitted loop.
        Assert.Equal(limit + 1 + BulkSteps(above.RequiredBudget), above.RequiredBudget.ConsumedSteps);

        // Far above: still the same refusal at the same point, whatever the program would have gone on to do.
        var farAbove = OnEveryRoute(Descend(limit + 40), limits);
        Assert.Equal(Describe(above), Describe(farAbove));
    }

    /// <summary>
    /// The DEFAULT limit and the CEILING on the twin route, which needs no host stack for the nesting and
    /// continues on fresh stacks from its 1 MiB thread: 1,024 running loops when the option is unset, and
    /// 4,096 however much more a host asks for. The failure carries the limit that was enforced.
    /// </summary>
    [Theory]
    [InlineData(null, 1024)]
    [InlineData(1024, 1024)]
    [InlineData(4096, 4096)]
    [InlineData(4097, 4096)]
    [InlineData(1_000_000, 4096)]
    public void TheDefaultAndTheCeiling_AreTheEffectiveLimits_OnTheTwinRoute(int? configured, int effective)
    {
        var limits = configured is { } value ? Nesting(value) : null;

        var below = Evaluate(Descend(effective - 1), "twin", limits);
        AssertValue(below, "0", peakLoops: effective - 1);

        var exact = Evaluate(Descend(effective), "twin", limits);
        AssertValue(exact, "0", peakLoops: effective);
        Assert.Equal(effective + 1 + BulkSteps(exact.RequiredBudget), exact.RequiredBudget.ConsumedSteps);

        var above = Evaluate(Descend(effective + 1), "twin", limits);
        var refusal = AssertRefused(above, effective);
        Assert.Equal("2:14-2:38", SpanOf(refusal));
        Assert.Equal(effective + 1 + BulkSteps(above.RequiredBudget), above.RequiredBudget.ConsumedSteps);
    }

    /// <summary>
    /// The default refusal on the synchronous routes, with adequate stack: the same verdict, counters and
    /// effects as the twin's. (On an ordinary stack the host-stack backstop stops such a recursion long before
    /// 1,024 loops; Q-09a.)
    /// </summary>
    [Fact]
    public void TheDefaultLimit_RefusesLoop1025_OnEveryRoute_WithAdequateStack()
    {
        AssertValue(OnEveryRoute(Descend(DefaultLimit - 1)), "0", peakLoops: DefaultLimit - 1);
        var exact = OnEveryRoute(Descend(DefaultLimit));
        AssertValue(exact, "0", peakLoops: DefaultLimit);

        var above = OnEveryRoute(Descend(DefaultLimit + 1));
        AssertRefused(above, DefaultLimit);
        Assert.Equal(DefaultLimit + 1 + BulkSteps(above.RequiredBudget), above.RequiredBudget.ConsumedSteps);
    }

    // ── 4. Planned loops: nesting through planned rounds, and the handover ─────────────────────

    [Fact]
    public void LoopsNestedThroughPlannedRounds_AreCountedLikeTheGenericOnes()
    {
        // Each level's loop is planned, with its recursive row evaluated by the generic evaluator inside the
        // planned round (PlannedLoopFrameNestingTests): the admission precedes the planner, so the count is the same.
        static string Source(int levels) => $"F(n) = if(n > 0, repeat(F(n - 1), 1), 0)\nF({levels})";

        var exact = OnEveryRoute(Source(6), Nesting(6));
        AssertValue(exact, "0", peakLoops: 6);
        var planned = Evaluate(Source(6), "planned", Nesting(6));
        Assert.Equal(6, planned.Loops.OptimizedLoopHits);
        Assert.Equal(0, planned.Loops.OptimizedLoopFallbacks);

        var above = OnEveryRoute(Source(7), Nesting(6));
        AssertRefused(above, limit: 6);
        var refusedPlanned = Evaluate(Source(7), "planned", Nesting(6));
        // Six planned loops were running when the seventh was refused, before its planner was tried: the
        // diagnostics count seven loop entries and six plans.
        Assert.Equal(6, refusedPlanned.Loops.OptimizedLoopHits);
        Assert.Equal(6, refusedPlanned.Loops.LoopPlanBuilds);
        Assert.Equal(7, refusedPlanned.Loops.LoopExecutions);
        Assert.Equal(0, refusedPlanned.Loops.OptimizedLoopFallbacks);
    }

    [Fact]
    public void APlannedLoopsHandover_KeepsItsOneSlot()
    {
        // The outer loop is planned and runs three planned rounds; in the third its spread rows emit two
        // values and none, so the planned loop hands its state over to the generic rounds
        // (LoopFallbackAccountingTests). Only AFTER the handover does the step start a nested loop (n >= 3).
        // The generic continuation is the SAME running loop: with the nested loop that is two slots — a
        // handover that released the loop would let a limit of one pass, and one that admitted it again
        // would refuse a limit of two.
        const string source =
            "Inc(v) = mark(v) + 1\n"
            + "Step(n, a, b) = {if(n < 3, n + 1, Inc(n).repeat(1)), if(n < 2, a + 1, (1, 2))*, if(n < 2, b + 1, ())*}\n"
            + "Step(0, 9, 0).repeat(5)";
        var unlimited = OnEveryRoute(source);
        var atTwo = OnEveryRoute(source, Nesting(2));

        Assert.True(atTwo.Completed && !atTwo.Result.IsError, Describe(atTwo));
        Assert.Equal("S[5, 1, 2]", SemanticExplorerHarness.Neutral(atTwo.Result.Value.Value));
        Assert.Equal(2, atTwo.RequiredBudget.PeakLoopNesting);
        Assert.Equal("3,4", atTwo.Host.Marks);
        AssertReleased(atTwo);
        Assert.Equal(Describe(unlimited), Describe(atTwo));

        var planned = Evaluate(source, "planned", Nesting(2));
        // The outer loop was planned and handed over once, after its third round; the two nested loops of
        // the generic continuation were planned on their own.
        Assert.Equal(3, planned.Loops.OptimizedLoopHits);
        Assert.Equal(1, planned.Loops.OptimizedLoopFallbacks);
        Assert.Equal(1, planned.Observations.OptimizedLoopHandoverMaterializationCount);
        Assert.Equal(0, Evaluate(source, "generic", Nesting(2)).Observations.OptimizedLoopHandoverMaterializationCount);

        var atOne = OnEveryRoute(source, Nesting(1));
        AssertRefused(atOne, limit: 1);
        // Three planned rounds, the handover, and the fourth round's nested loop refused before Inc ran.
        Assert.Equal(4, atOne.RequiredBudget.ConsumedSteps);
        Assert.Equal("", atOne.Host.Marks);
        var refusedPlanned = Evaluate(source, "planned", Nesting(1));
        Assert.Equal(1, refusedPlanned.Observations.OptimizedLoopHandoverMaterializationCount);
        Assert.Equal(1, refusedPlanned.Loops.OptimizedLoopHits);
    }

    // ── 5. Suspension and stack hops on the twin route ─────────────────────────────────────────

    [Fact]
    public void AGenuinelySuspendedLoop_StaysCounted()
    {
        // Every level awaits a real asynchronous host operation while its loops are running, so the run
        // leaves its thread and resumes with the loops still counted.
        static string Source(int levels) => $"R(n) = if(n == 0, 0, R(ayield(n) - 1).repeat(1))\nR({levels})";
        const int limit = 40;

        var exact = Evaluate(Source(limit), "twin", Nesting(limit));
        AssertValue(exact, "0", peakLoops: limit);
        Assert.Equal(limit, exact.Host.Suspensions);
        // The synchronous routes cannot suspend; they are the oracle for the value and every counter.
        Assert.Equal(Describe(Evaluate(Source(limit), "generic", Nesting(limit))), Describe(exact));
        Assert.Equal(Describe(Evaluate(Source(limit), "planned", Nesting(limit))), Describe(exact));

        var above = Evaluate(Source(limit + 1), "twin", Nesting(limit));
        AssertRefused(above, limit);
        // Each admitted loop's round suspended once; the refused loop ran nothing.
        Assert.Equal(limit, above.Host.Suspensions);
        Assert.Equal(Describe(Evaluate(Source(limit + 1), "generic", Nesting(limit))), Describe(above));
    }

    [Fact]
    public void AStackHop_AddsNoSlot_AndTheRefusalIsTheSameOnAFreshStack()
    {
        // 600 running loops on a 1 MiB thread: far more than one stack holds, so the twin hops to fresh
        // stacks on the way down (its host operation then runs on the thread pool).
        static string Source(int levels) => $"R(n) = if(probe(n) == {levels}, 7, R(n + 1).repeat(1))\nR(0)";
        const int limit = 600;
        var onThePool = 0;

        Outcome Twin(int levels)
        {
            var host = new Host();
            var here = HostOperation.Create("probe", (arguments, _) =>
            {
                if (Thread.CurrentThread.IsThreadPoolThread)
                    Volatile.Write(ref onThePool, 1);
                return arguments[0];
            }, "x");
            var parsed = Parser.Parse(Source(levels), new RunOptions { HostOperations = HostOperations.Create(here) });
            Assert.False(parsed.HasErrors, string.Join(Environment.NewLine, parsed.Diagnostics.Select(static d => d.Message)));
            var program = new Expr.AlgorithmExpr(parsed.Root);
            return AstStructuralDepthProcessTests.RunOnThreadWithStack(OneMiB, () =>
            {
                var (result, budget) = Evaluator.RunCountedObservedAsync(
                    program, Nesting(limit), new PassThroughAsyncZeroArgPropertyResultCache(),
                    hostOperations: HostOperations.Create(here)).AsTask().GetAwaiter().GetResult();
                return new Outcome(true, result, null, budget, host, new LoopOptimizationDiagnostics().GetSnapshot(), new EvaluationObservations());
            });
        }

        var exact = Twin(limit);
        AssertValue(exact, "7", peakLoops: limit);
        Assert.True(Volatile.Read(ref onThePool) == 1, "the twin never left its 1 MiB thread, so no hop was exercised");

        var above = Twin(limit + 1);
        AssertRefused(above, limit);
    }

    // ── 6. Lazy reduce: a loop waiting for its accumulator is still running ─────────────────────

    private const string OverlappingFold = "Inc(v) = v + 1\nAdd(item, acc) = item + Inc(acc).repeat(1)\nrange(1, 300).reduce(Add, 0)";
    private const string FinishedBeforeTheAccumulator = "Inc(v) = v + 1\nAdd(item, acc) = Inc(item).repeat(1) + acc\nrange(1, 300).reduce(Add, 0)";
    private const string CountedByTheAccumulator = "Inc(v) = v + 1\nAdd(item, acc) = Inc(item).repeat(acc)\nrange(1, 300).reduce(Add, 0)";

    [Fact]
    public void AFoldWhoseEveryStepKeepsALoopWaiting_HoldsOneRunningLoopPerElement()
    {
        // Every loop's step needs the previous accumulator while its own loop remains open: 300 loops run
        // at once. The fold resets the DEPTH its steps run at; it never releases a waiting loop.
        var atDefault = OnEveryRoute(OverlappingFold);
        AssertValue(atDefault, "45450", peakLoops: 300);
        var budget = atDefault.RequiredBudget;
        // 300 reducer invocations and 300 rounds, at one level of call depth however long the fold.
        Assert.Equal(600, budget.ConsumedSteps);
        Assert.Equal(1, budget.PeakDepth);
        Assert.Equal(300, budget.PeakFoldContinuations);

        // The exact boundary of this program is 300.
        AssertValue(OnEveryRoute(OverlappingFold, Nesting(300)), "45450", peakLoops: 300);
        AssertRefused(OnEveryRoute(OverlappingFold, Nesting(299)), limit: 299);
    }

    [Fact]
    public void TheSameFold_IsRefusedAt128_WithTheNestingError()
    {
        var refused = OnEveryRoute(OverlappingFold, Nesting(128));

        AssertRefused(refused, limit: 128);
        var budget = refused.RequiredBudget;
        // 129 reducer invocations and the rounds of the 128 admitted loops: the 129th loop charged no round.
        Assert.Equal(257, budget.ConsumedSteps);
        Assert.Equal(1, budget.PeakDepth);
        Assert.Equal(0, budget.ActiveFoldContinuations);
    }

    [Fact]
    public void AFoldWhoseLoopFinishesBeforeTheAccumulatorIsDemanded_NeedsOneSlot()
    {
        var atDefault = OnEveryRoute(FinishedBeforeTheAccumulator);
        AssertValue(atDefault, "45450", peakLoops: 1);
        Assert.Equal(600, atDefault.RequiredBudget.ConsumedSteps);
        Assert.Equal(300, atDefault.RequiredBudget.PeakFoldContinuations);

        // The same run at 128 and at the tightest limit: the limit observes it and changes nothing.
        Assert.Equal(Describe(atDefault), Describe(OnEveryRoute(FinishedBeforeTheAccumulator, Nesting(128))));
        Assert.Equal(Describe(atDefault), Describe(OnEveryRoute(FinishedBeforeTheAccumulator, Nesting(1))));
    }

    private static string CountedByTheAccumulatorOver(int elements)
        => $"Inc(v) = v + 1\nAdd(item, acc) = Inc(item).repeat(acc)\nrange(1, {elements}).reduce(Add, 0)";

    [Fact]
    public void AFoldWhoseRepeatCountIsTheAccumulator_NeedsOneSlot()
    {
        // The count is demanded before the loop starts running, so the preceding step's loop has finished by
        // then; the first element's count is zero and takes no slot at all. The accumulator after k elements
        // is k(k + 1) / 2, so 60 elements run 35,990 rounds on each route.
        var atOne = OnEveryRoute(CountedByTheAccumulatorOver(60), Nesting(1));
        AssertValue(atOne, "1830", peakLoops: 1);
        Assert.Equal(1, atOne.RequiredBudget.PeakDepth);
        Assert.Equal(60, atOne.RequiredBudget.PeakFoldContinuations);
        Assert.Equal(60 + 35_990 + BulkSteps(atOne.RequiredBudget), atOne.RequiredBudget.ConsumedSteps);
        Assert.Equal(Describe(atOne), Describe(OnEveryRoute(CountedByTheAccumulatorOver(60))));
    }

    /// <summary>
    /// The decision brief's second control at its full size, where the fold is longer than the limit: 300
    /// elements and 4,499,950 rounds on each route, with one active loop.
    /// </summary>
    [Fact]
    [Trait("Tier", "Slow")]
    public void TheBriefsLongFoldControl_CompletesAt128_WithOneLoopRunning()
    {
        Assert.Equal(CountedByTheAccumulator, CountedByTheAccumulatorOver(300));
        var at128 = OnEveryRoute(CountedByTheAccumulator, Nesting(128));

        AssertValue(at128, "45150", peakLoops: 1);
        Assert.Equal(1, at128.RequiredBudget.PeakDepth);
        Assert.Equal(300, at128.RequiredBudget.PeakFoldContinuations);
        Assert.Equal(300 + 4_499_950 + BulkSteps(at128.RequiredBudget), at128.RequiredBudget.ConsumedSteps);
    }

    [Fact]
    public void MaxDepthAndMaxLoopNesting_VaryIndependently()
    {
        // One step of the fold needs one level of call depth; a depth limit of one leaves the loop
        // allowance at its default, and the loop limit leaves the depth allowance alone.
        var shallowCalls = OnEveryRoute(OverlappingFold, new EvaluationLimits { MaxDepth = 1 });
        AssertValue(shallowCalls, "45450", peakLoops: 300);
        AssertRefused(OnEveryRoute(OverlappingFold, new EvaluationLimits { MaxDepth = 1, MaxLoopNesting = 128 }), limit: 128);

        // A call recursion with no loop: a loop limit of one neither admits nor refuses anything.
        const string recursion = "F(n) = if(n == 0, 0, F(n - 1) + 1)\nF(40)";
        var calls = OnEveryRoute(recursion, Nesting(1));
        AssertValue(calls, "40", peakLoops: 0);
        Assert.Equal(Describe(OnEveryRoute(recursion)), Describe(calls));

        // A depth refusal stays a depth refusal (code 23) under any loop limit.
        const string tooDeep = "F(n) = if(n == 0, 0, F(n - 1) + 1)\nF(40)";
        var depthRefused = OnEveryRoute(tooDeep, new EvaluationLimits { MaxDepth = 16, MaxLoopNesting = 1 });
        Assert.Equal(16, Assert.IsType<EvalError.EvaluationDepthExceeded>(depthRefused.Terminal).Limit);
        Assert.Equal(Describe(OnEveryRoute(tooDeep, new EvaluationLimits { MaxDepth = 16 })), Describe(depthRefused));

        // Loops inside a deep call recursion: each limit binds on its own resource.
        const string both = "Tick(x) = x + 1\nF(n) = if(n == 0, Tick(0).repeat(2), F(n - 1) + 1)\nF(20)";
        AssertValue(OnEveryRoute(both, Nesting(1)), "22", peakLoops: 1);
    }

    // ── 7. The step budget and the nesting limit ───────────────────────────────────────────────

    /// <summary>
    /// The decision brief's repeat chain: every level calls the host (one step) and starts a loop whose one
    /// round (one step) runs the next level. Two steps for the root, two per loop.
    /// </summary>
    private const string RepeatChain = "R(n) = if(probe(n) < 0, 0, R(n + 1).repeat(1))\nR(0)";

    [Theory]
    [MemberData(nameof(Routes))]
    public void TheStepBudgetAndTheNestingLimit_EachWinsWhereItIsReachedFirst(string route)
    {
        Outcome At(long? maxSteps)
        {
            using var host = new Host { FailAtLevel = 129 };
            return Evaluate(RepeatChain, route, new EvaluationLimits { MaxLoopNesting = 128, MaxSteps = maxSteps }, host);
        }

        // 256 steps: loop 128 is admitted, and its round is the 257th charge. The step refusal comes first.
        var at256 = At(256);
        Assert.Equal(256, Assert.IsType<EvalError.EvaluationStepLimitExceeded>(at256.Terminal).Limit);
        Assert.Equal(256, at256.RequiredBudget.ConsumedSteps);
        Assert.Equal(127, at256.Host.DeepestLevel);
        Assert.Equal(128, at256.RequiredBudget.PeakLoopNesting);
        AssertReleased(at256);

        // 257 steps: that round is charged, and the host call of level 128 is refused.
        var at257 = At(257);
        Assert.Equal(257, Assert.IsType<EvalError.EvaluationStepLimitExceeded>(at257.Terminal).Limit);
        Assert.Equal(257, at257.RequiredBudget.ConsumedSteps);
        Assert.Equal(127, at257.Host.DeepestLevel);
        Assert.Equal(128, at257.RequiredBudget.PeakLoopNesting);

        // 258 steps: level 128 runs with the last permitted step, and loop 129 is refused by the NESTING
        // limit before another round is charged. Merely having used the last step reports nothing.
        var at258 = At(258);
        AssertRefused(at258, limit: 128);
        Assert.Equal(258, at258.RequiredBudget.ConsumedSteps);
        Assert.Equal(128, at258.Host.DeepestLevel);

        // The same refusal with any larger allowance and with none.
        Assert.Equal(Describe(at258), Describe(At(259)));
        Assert.Equal(Describe(at258), Describe(At(1_000_000)));
        Assert.Equal(Describe(at258), Describe(At(null)));
        Assert.Equal(2, at258.RequiredBudget.PeakDepth);
    }

    [Fact]
    public void TheStepBudgetCollision_IsTheSameOnEveryRoute()
    {
        foreach (var steps in new long[] { 256, 257, 258 })
        {
            var limits = new EvaluationLimits { MaxLoopNesting = 128, MaxSteps = steps };
            var expected = Describe(Evaluate(RepeatChain, "generic", limits));
            foreach (var route in AllRoutes.Skip(1))
                Assert.Equal(expected, Describe(Evaluate(RepeatChain, route, limits)));
        }
    }

    /// <summary>
    /// The refused run lies on the unlimited run's trajectory: its effects are a prefix of the unlimited
    /// run's, and its counters are those of the generic run stopped at the same step — with <c>s</c> steps
    /// consumed, its expression checkpoints fall between those of the generic run whose step budget refuses
    /// charge <c>s</c> and the one whose budget refuses charge <c>s + 1</c> (the bracket
    /// <see cref="EvaluationLimitsProcessTests"/> uses for a host-stack stop).
    /// </summary>
    private static void AssertOnTheUnlimitedTrajectory(string source, Outcome refused)
    {
        var unlimited = Evaluate(source, "generic");
        Assert.True(unlimited.Completed, Describe(unlimited));
        Assert.StartsWith(refused.Host.Marks, unlimited.Host.Marks, StringComparison.Ordinal);

        var budget = refused.RequiredBudget;
        var steps = budget.ConsumedSteps;
        Assert.True(steps <= unlimited.RequiredBudget.ConsumedSteps);

        long CheckpointsRefusedAtCharge(long charge)
        {
            var stopped = Evaluate(source, "generic", new EvaluationLimits { MaxSteps = charge - 1 });
            Assert.IsType<EvalError.EvaluationStepLimitExceeded>(stopped.Terminal);
            Assert.Equal(charge - 1, stopped.RequiredBudget.ConsumedSteps);
            // Its effects are a prefix of the unlimited run's too, and never ahead of what the charge allows.
            Assert.StartsWith(stopped.Host.Marks, unlimited.Host.Marks, StringComparison.Ordinal);
            return stopped.RequiredBudget.ConsumedExpressionCheckpoints;
        }

        var high = CheckpointsRefusedAtCharge(steps + 1);
        Assert.True(
            budget.ConsumedExpressionCheckpoints <= high,
            $"refused after {steps} steps with {budget.ConsumedExpressionCheckpoints} checkpoints, beyond the generic run stopped at charge {steps + 1} ({high})");
        // A step budget is at least one, so the lower bound exists from the second charge on.
        if (steps > 1)
        {
            var low = CheckpointsRefusedAtCharge(steps);
            Assert.True(
                low <= budget.ConsumedExpressionCheckpoints,
                $"refused after {steps} steps with {budget.ConsumedExpressionCheckpoints} checkpoints, before the generic run stopped at charge {steps} ({low})");
        }
    }

    // ── 8. Cleanup on every exit path ──────────────────────────────────────────────────────────

    /// <summary><c>Base</c> is read first, so the recording cache sees the run's budget before anything can throw.</summary>
    private static string Chain(string bottom, int levels)
        => $"Base = 0\nR(n) = if(probe(n) == {levels}, {bottom}, R(n + 1).repeat(1))\nBase + R(0) + mark(99)";

    [Theory]
    [MemberData(nameof(Routes))]
    public void EveryExitPath_ReleasesEveryAdmittedLoop(string route)
    {
        const int levels = 12;

        // Success.
        var success = Evaluate(Chain("7", levels), route, recordBudget: true);
        Assert.True(success.Completed && !success.Result.IsError, Describe(success));
        Assert.Equal("99", success.Host.Marks);
        Assert.Equal(levels, success.RequiredBudget.PeakLoopNesting);
        AssertReleased(success);

        // An ordinary failure at the bottom, leaving through every running loop with its context frames.
        var failure = Evaluate(Chain("1 / 0", levels), route, recordBudget: true);
        Assert.IsType<EvalError.DivByZero>(failure.Terminal);
        Assert.IsType<EvalError.WithContext>(failure.Result.Error);
        Assert.Equal("", failure.Host.Marks);
        Assert.Equal(levels, failure.RequiredBudget.PeakLoopNesting);
        AssertReleased(failure);

        // A resource refusal inside the loops: the step budget, with every loop still running.
        var stepRefused = Evaluate(Chain("7", levels), route, new EvaluationLimits { MaxSteps = 15 }, recordBudget: true);
        Assert.IsType<EvalError.EvaluationStepLimitExceeded>(stepRefused.Terminal);
        Assert.InRange(stepRefused.RequiredBudget.PeakLoopNesting, 1, levels);
        AssertReleased(stepRefused);

        // The nesting refusal itself.
        var nestingRefused = Evaluate(Chain("7", levels), route, Nesting(5), recordBudget: true);
        AssertRefused(nestingRefused, limit: 5);
        Assert.Equal(5, nestingRefused.Host.DeepestLevel);
        Assert.Equal("", nestingRefused.Host.Marks);

        // A host fault with every loop running: the same exception object, and nothing runs after it.
        using (var faulting = new Host { FailAtLevel = levels })
        {
            var faulted = Evaluate(Chain("7", levels), route, host: faulting, recordBudget: true);
            Assert.Same(faulting.Failure, faulted.Thrown);
            Assert.Equal("", faulting.Marks);
            Assert.Equal(levels, faulted.RequiredBudget.PeakLoopNesting);
            AssertEndedByItsHost(faulted);
        }

        // A cancellation with every loop running: the run's token, and nothing runs after it.
        using (var cancelling = new Host { CancelAtLevel = levels })
        {
            var cancelled = Evaluate(Chain("7", levels), route, host: cancelling, recordBudget: true);
            Assert.Equal(cancelling.Cancellation.Token, Assert.IsAssignableFrom<OperationCanceledException>(cancelled.Thrown).CancellationToken);
            Assert.Equal("", cancelling.Marks);
            Assert.Equal(levels, cancelled.RequiredBudget.PeakLoopNesting);
            AssertEndedByItsHost(cancelled);
        }

        // A fresh run starts from zero, whatever the runs before it left behind.
        var fresh = Evaluate(Chain("7", 2), route, recordBudget: true);
        Assert.Equal(2, fresh.RequiredBudget.PeakLoopNesting);
        AssertReleased(fresh);
        Assert.NotSame(success.RequiredBudget, fresh.RequiredBudget);
    }

    private static void AssertEndedByItsHost(Outcome outcome)
    {
        var budget = outcome.RequiredBudget;
        Assert.True(budget.CurrentLoopNesting == 0, $"{budget.CurrentLoopNesting} loop(s) still counted after the host ended the run");
        Assert.Equal(0, budget.CurrentDepth);
        Assert.False(budget.CarriesHostTermination);
        Assert.True(budget.RunEnded);
        // The host's exception is the outcome: no limit verdict was retained behind it (read without the
        // run's token, which would throw before a retained failure is reported).
        Assert.Null(budget.RetainedTerminalFailure);
    }

    /// <summary>
    /// A host that ends the run exactly where the next loop would be refused: the run ends with the host's
    /// exception or the cancellation, never with the nesting error, on the synchronous routes (thrown) and on
    /// the twin (carried by value and rethrown by the entry point), and nothing runs after it.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public void AHostFaultOrCancellationAtAFullCounter_IsTheRunsOutcome_NotTheNestingError(string route)
    {
        const int limit = 8;
        // The chain would start loop 9 right after level 8's host call: the control is the nesting refusal.
        var control = Evaluate(Chain("7", 20), route, Nesting(limit), recordBudget: true);
        AssertRefused(control, limit);
        Assert.Equal(limit, control.Host.DeepestLevel);

        using (var faulting = new Host { FailAtLevel = limit })
        {
            var faulted = Evaluate(Chain("7", 20), route, Nesting(limit), faulting, recordBudget: true);
            Assert.Same(faulting.Failure, faulted.Thrown);
            Assert.Equal("", faulting.Marks);
            Assert.Equal(limit, faulted.RequiredBudget.PeakLoopNesting);
            AssertEndedByItsHost(faulted);
        }

        using (var cancelling = new Host { CancelAtLevel = limit })
        {
            var cancelled = Evaluate(Chain("7", 20), route, Nesting(limit), cancelling, recordBudget: true);
            Assert.Equal(cancelling.Cancellation.Token, Assert.IsAssignableFrom<OperationCanceledException>(cancelled.Thrown).CancellationToken);
            Assert.Equal("", cancelling.Marks);
            Assert.Equal(limit, cancelled.RequiredBudget.PeakLoopNesting);
            AssertEndedByItsHost(cancelled);
        }
    }

    // ── 9. The public failure contract ─────────────────────────────────────────────────────────

    private const string PublicNested = "AddOne(x) = x + 1\nAddThree(x) = AddOne(x).repeat(3)\nAddThree(0).repeat(4)";

    private static readonly HostOperations AsynchronousConfiguration = HostOperations.Create(
        HostOperation.CreateAsync("never", async (arguments, _) =>
        {
            await Task.Yield();
            return arguments[0];
        }, "x"));

    public static TheoryData<string> PublicEntries() => new() { "KatLangEngine.Run", "KatLangEngine.RunAsync", "KatLangEngine.RunAsync(twin)" };

    private static RunResult RunPublic(string entry, string source, EvaluationLimits? limits)
        => AstStructuralDepthProcessTests.RunOnThreadWithStack(RoomyStack, () => entry switch
        {
            "KatLangEngine.Run" => KatLangEngine.Run(source, new RunOptions { EvaluationLimits = limits }),
            "KatLangEngine.RunAsync" => KatLangEngine.RunAsync(source, new RunOptions { EvaluationLimits = limits }).GetAwaiter().GetResult(),
            // An asynchronous operation that is configured and never called routes the engine through the twins.
            "KatLangEngine.RunAsync(twin)" => KatLangEngine.RunAsync(
                source, new RunOptions { EvaluationLimits = limits, HostOperations = AsynchronousConfiguration }).GetAwaiter().GetResult(),
            _ => throw new ArgumentOutOfRangeException(nameof(entry), entry, null),
        });

    [Theory]
    [MemberData(nameof(PublicEntries))]
    public void ThePublicEntries_ReportCode95_TheEffectiveLimit_AndTheLoopsSpan(string entry)
    {
        var success = Assert.IsType<RunResult.Success>(RunPublic(entry, PublicNested, Nesting(2)));
        Assert.Equal("12", success.ToDisplayString());

        var failure = Assert.IsType<RunResult.EvalFailure>(RunPublic(entry, PublicNested, Nesting(1)));
        var error = Assert.Single(failure.Errors);
        Assert.Equal(KatLangErrorCode.EvaluationLoopNestingExceeded, error.Code);
        Assert.Equal(95, (int)error.Code);
        Assert.True(error.IsResourceLimit);
        Assert.Equal(1, Assert.IsType<EvalError.EvaluationLoopNestingExceeded>(error.Source).Limit);
        Assert.Equal("Evaluation loop nesting limit of 1 was exceeded: too many while/repeat loops are running at once", error.Message);
        Assert.DoesNotContain("while evaluating", error.Message, StringComparison.OrdinalIgnoreCase);
        // The ordinary resource-error span: the refused loop's own call, `AddOne(x).repeat(3)` on line 2 —
        // the span the step budget's refusal of that loop's first round carries.
        var span = Assert.NotNull(error.Span);
        Assert.Equal((2, 15, 2, 34), (span.Start.Line, span.Start.Column, span.End.Line, span.End.Column));
        var stepRefusal = Assert.Single(Assert.IsType<RunResult.EvalFailure>(
            RunPublic(entry, PublicNested, new EvaluationLimits { MaxSteps = 1 })).Errors);
        Assert.Equal(KatLangErrorCode.EvaluationStepLimitExceeded, stepRefusal.Code);
        Assert.Equal(stepRefusal.Span, error.Span);

        // The payload is the EFFECTIVE limit: a request above the ceiling is enforced, and reported, as 4,096.
        if (entry == "KatLangEngine.RunAsync(twin)")
        {
            var clamped = Assert.Single(Assert.IsType<RunResult.EvalFailure>(RunPublic(entry, Descend(Ceiling + 1), Nesting(1_000_000))).Errors);
            Assert.Equal(KatLangErrorCode.EvaluationLoopNestingExceeded, clamped.Code);
            Assert.Equal(Ceiling, Assert.IsType<EvalError.EvaluationLoopNestingExceeded>(clamped.Source).Limit);
            Assert.Contains("limit of 4096 ", clamped.Message, StringComparison.Ordinal);

            var defaulted = Assert.Single(Assert.IsType<RunResult.EvalFailure>(RunPublic(entry, Descend(DefaultLimit + 1), null)).Errors);
            Assert.Equal(DefaultLimit, Assert.IsType<EvalError.EvaluationLoopNestingExceeded>(defaulted.Source).Limit);
            Assert.Equal("0", Assert.IsType<RunResult.Success>(RunPublic(entry, Descend(DefaultLimit), null)).ToDisplayString());
        }
    }

    [Fact]
    public async Task TheLowLevelEvaluatorEntries_ReportTheSameStructuredFailure()
    {
        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(PublicNested).Root);
        var limits = Nesting(1);

        void AssertRefusal(EvalError error)
        {
            Assert.Equal(KatLangErrorCode.EvaluationLoopNestingExceeded, error.Code);
            Assert.True(error.IsResourceLimit);
            Assert.Equal(1, Assert.IsType<EvalError.EvaluationLoopNestingExceeded>(error).Limit);
            Assert.NotNull(error.Span);
        }

        AssertRefusal(Evaluator.Run(program, limits).Error);
        AssertRefusal(Evaluator.RunFlat(program, limits).Error);
        AssertRefusal((await Evaluator.RunAsync(program, limits)).Error);
        AssertRefusal((await Evaluator.RunFlatAsync(program, limits)).Error);
        AssertRefusal((await Evaluator.RunAsync(program, AsynchronousConfiguration, limits, null, CancellationToken.None)).Error);

        Assert.Equal("12", SemanticExplorerHarness.Neutral(Evaluator.Run(program, Nesting(2)).Value));
        Assert.Equal("12", SemanticExplorerHarness.Neutral(Evaluator.Run(program).Value));
    }

    /// <summary>
    /// The public entries preserve the identity of a host exception and of the cancellation when the host
    /// ends the run where the next loop would have been refused.
    /// </summary>
    [Theory]
    [InlineData(false, false)]
    [InlineData(false, true)]
    [InlineData(true, false)]
    [InlineData(true, true)]
    public async Task ThePublicEntries_PreserveHostExceptionAndCancellationIdentity_AtAFullCounter(bool twinRoute, bool cancel)
    {
        const int limit = 6;
        await Task.Yield();
        using var host = cancel ? new Host { CancelAtLevel = limit } : new Host { FailAtLevel = limit };
        var options = new RunOptions
        {
            HostOperations = host.Operations(twinRoute),
            EvaluationCancellationToken = host.Cancellation.Token,
            EvaluationLimits = Nesting(limit),
        };

        var thrown = twinRoute
            ? await Record.ExceptionAsync(() => KatLangEngine.RunAsync(Chain("7", 20), options))
            : Record.Exception(() => AstStructuralDepthProcessTests.RunOnThreadWithStack(RoomyStack, () => KatLangEngine.Run(Chain("7", 20), options)));

        if (cancel)
            Assert.Equal(host.Cancellation.Token, Assert.IsAssignableFrom<OperationCanceledException>(thrown).CancellationToken);
        else
            Assert.Same(host.Failure, thrown);
        Assert.Equal(limit, host.DeepestLevel);
        Assert.Equal("", host.Marks);
    }

    // ── 10. An unbounded recursion through loop steps now ends ─────────────────────────────────

    [Theory]
    [InlineData("W = while(W())\nmark(1), W(), mark(2)")]
    [InlineData("F(n) = while(F(n))\nmark(1), F(0), mark(2)")]
    [InlineData("F(c) = repeat(F(c), c)\nmark(1), F(1), mark(2)")]
    [InlineData("F(n) = repeat(F(n), 1)\nmark(1), F(0), mark(2)")]
    public void AnUnboundedLoopStepRecursion_EndsAtTheDefaultLimit_OnTheTwinRoute(string source)
    {
        // The step budget bounds this regression test even if an entry stops counting loops.
        // The terminating Descend fixture separately checks entirely unconfigured runs.
        var workAllowance = new EvaluationLimits { MaxSteps = 8_192 };
        var refused = Evaluate(source, "twin", workAllowance);

        var refusal = AssertRefused(refused, DefaultLimit);
        Assert.Same(refusal, refused.Result.Error);
        // Terminal: the row after the recursion never ran.
        Assert.Equal("1", refused.Host.Marks);
        Assert.InRange(refused.RequiredBudget.PeakDepth, 1, 4);

        // A lower limit ends it sooner, with the same shape of outcome.
        var sooner = Evaluate(source, "twin", workAllowance with { MaxLoopNesting = 16 });
        AssertRefused(sooner, limit: 16);
        Assert.Equal("1", sooner.Host.Marks);
        Assert.True(sooner.RequiredBudget.ConsumedSteps < refused.RequiredBudget.ConsumedSteps);
    }

    // ── 11. The source pin ─────────────────────────────────────────────────────────────────────

    /// <summary>
    /// The loop's setup admits the loop right after the hop and the host-stack backstop and before the step is
    /// projected, holds the scope with a <c>using</c> declaration, and runs the rounds inside that block. Moving
    /// the rounds out of the block releases the loop before it runs — which no value test can see.
    /// </summary>
    [Fact]
    public void TheLoopSetup_AdmitsTheLoopOnce_AndRunsItsRoundsInsideTheScope()
    {
        var source = File.ReadAllText(Path.Combine(RepoRoot.Find(), "dotnet", "src", "KatLang", "Evaluator.Needs.cs")).ReplaceLineEndings("\n");
        var declaration = source.IndexOf("ValueTask<EvalResult<CountedResult>> EvalNeedLoop(", StringComparison.Ordinal);
        Assert.True(declaration >= 0, "EvalNeedLoop not found");
        var end = source.IndexOf("\n    }\n", declaration, StringComparison.Ordinal);
        var body = source[declaration..end];

        const string admission = "using var activeLoop = EnterActiveLoop(ctx, out var nestingRefusal);";
        const string refusal = "if (nestingRefusal is not null) return nestingRefusal;";
        const string rounds = "return await RunGenericLoopRounds(";
        var setup = body.IndexOf("if (!repeat || remaining > 0)", StringComparison.Ordinal);
        var admitted = body.IndexOf(admission, StringComparison.Ordinal);
        var refused = body.IndexOf(refusal, StringComparison.Ordinal);
        var firstRounds = body.IndexOf(rounds, StringComparison.Ordinal);
        var lastRounds = body.LastIndexOf(rounds, StringComparison.Ordinal);
        Assert.True(setup >= 0 && admitted > setup && refused > admitted, "the admission is not inside the loop's setup");
        // One admission in the evaluator, here.
        Assert.Equal(admitted, body.LastIndexOf(admission, StringComparison.Ordinal));
        Assert.Equal(1, CountOccurrences(source, "EnterActiveLoop(ctx"));
        // The rounds of a loop that runs are started inside the setup block (deeper indentation than the
        // zero-round call after it), and the zero-round call follows the block.
        Assert.True(firstRounds > refused && lastRounds > firstRounds, "expected the admitted rounds and the zero-round call");
        Assert.Equal(2, CountOccurrences(body, rounds));
        Assert.Equal("            " + rounds, LineOf(body, firstRounds)[..(12 + rounds.Length)]);
        Assert.Equal("        " + rounds, LineOf(body, lastRounds)[..(8 + rounds.Length)]);
        // Nothing projects, plans or runs the step before the admission.
        Assert.True(body.IndexOf("ProjectLoopStep", setup, StringComparison.Ordinal) > refused);
        Assert.True(body.IndexOf("LoopOptimizer.TryEvaluate", setup, StringComparison.Ordinal) > refused);

        static string LineOf(string text, int index)
        {
            var start = text.LastIndexOf('\n', index) + 1;
            var stop = text.IndexOf('\n', index);
            return text[start..(stop < 0 ? text.Length : stop)];
        }
    }

    private static int CountOccurrences(string text, string value)
    {
        var count = 0;
        for (var at = text.IndexOf(value, StringComparison.Ordinal); at >= 0; at = text.IndexOf(value, at + value.Length, StringComparison.Ordinal))
            count++;
        return count;
    }
}
