using KatLang.Evaluation;
using KatLang.Optimizations.Sequences;
using static KatLang.Tests.LoopDiagnosticParityAssertions;

namespace KatLang.Tests;

/// <summary>
/// The fused <c>filter</c>→<c>count</c> route over a receiver EVALUATED ON DEMAND (lazy collections, issue #204),
/// <c>SequencePipelineOptimizer.ExecuteLazyFilterCount</c>, kept after the measurement in
/// <c>dotnet/benchmarks/README.md</c> § Lazy-receiver filter→count fusion (2026-12-02). The optimizer is C#-only
/// (<c>dotnet/src/KatLang/SEMANTIC-ALIGNMENT.md</c>), so its contract is the generic composition's: the
/// <c>filter</c> stage, then <c>count</c>, with the same value, callback calls, budget, errors and cancellation.
/// This class pins what only a lazy receiver shows:
/// <list type="number">
/// <item>the ROUTE: the written forms <c>R.filter(P).count</c> and <c>count(R.filter(P))</c> run the lazy branch
/// (source execution "lazy source positions"), the same program with fusion off builds the stage, and the plain call
/// <c>count(filter(R, P))</c> — which fuses only a written <c>range</c> — falls back with fusion on and is the
/// control; every one of them makes the same callback calls and charges the same budget;</item>
/// <item>CANCELLATION requested by a host callback in the predicate, a mapper, an inner scan, a stack of scans built
/// by a loop and a deferred literal cell: the run throws the caller's token after exactly the callback calls the
/// uncancelled run makes up to and including the cancelling one, and no further callback runs;</item>
/// <item>BUDGET BOUNDARIES: the work a run charges, success at the exact limit, and the first refusal below it with
/// its position, on both strategies.</item>
/// </list>
/// <para>The shared suites hold the rest. <see cref="StrategyNeutralBudgetParityTests"/> runs the written lazy forms
/// below (<see cref="WrittenLazyForms"/>) through its step, item and string budget sweeps, and
/// <see cref="FilterCountFusionSpanParityTests"/> pins the filter's frame and span on lazy receivers.
/// <see cref="Q09IndependentHostileReviewTests"/> cancels at every callback of a lazy pipeline on three routes,
/// comparing the counters at that point. <see cref="BudgetConservationTests"/> throws an exception or a cancellation
/// through the property cache while the branch judges, reads or discovers a position — in both fusing forms, below a
/// <c>take</c> prefix and in a stack of scans a loop built too — and checks the released depth and the work charged
/// against the unfaulted and the generic run.
/// <see cref="FilterCountReceiverEmptyElementParityTests"/> covers empty
/// elements, and <see cref="LazyCollectionTests"/> covers the shared-prefix consumers.</para>
/// </summary>
public class LazyReceiverFilterCountFusionTests
{
    internal const string LazySourceExecution = "lazy source positions";
    private const string EagerSourceExecution = "eager source collection";

    /// <summary>
    /// Host callbacks: <c>trace(x)</c> logs its argument and returns it; <c>stop()</c> logs its call number, returns 1,
    /// and cancels the run at its <c>cancelAt</c>-th call. Both callbacks check the run token.
    /// </summary>
    private sealed class Host
    {
        private readonly CancellationTokenSource? _cancellation;
        private readonly int _cancelAt;

        public Host(CancellationTokenSource? cancellation = null, int cancelAt = 0)
        {
            _cancellation = cancellation;
            _cancelAt = cancelAt;
            Operations = HostOperations.Create(
                HostOperation.Create("stop", (_, token) => Stop(token)),
                HostOperation.Create("trace", (args, token) =>
                {
                    Record($"trace({SixRouteAgreement.Neutral(args[0])})", token);
                    return args[0];
                }, "x"));
        }

        public HostOperations Operations { get; }

        public List<string> Calls { get; } = [];

        public int Stops { get; private set; }

        public bool EveryCallbackSawTheRunToken { get; private set; } = true;

        private void Record(string call, CancellationToken token)
        {
            Calls.Add(call);
            if (_cancellation is not null && token != _cancellation.Token)
                EveryCallbackSawTheRunToken = false;
        }

        private Result Stop(CancellationToken token)
        {
            Stops++;
            Record($"stop#{Stops}", token);
            if (Stops == _cancelAt)
                _cancellation!.Cancel();
            return new Result.Atom(1);
        }
    }

    /// <summary>One run: its outcome, error tree, the work it charged, every callback call and the optimizer's record.</summary>
    private sealed record Observed(
        string Outcome,
        string? ErrorTree,
        string Work,
        string Calls,
        SequencePipelineDiagnosticsSnapshot Stats);

    /// <summary>
    /// Runs <paramref name="source"/> with filter→count fusion on or off; the loop strategy stays on, so only fusion
    /// differs. The outcome renders a value, or an error's code and position (the span <c>KatLangError</c> reports).
    /// </summary>
    private static Observed Run(string source, bool fusion, EvaluationLimits? limits = null)
    {
        var host = new Host();
        var diagnostics = new SequencePipelineDiagnostics();
        var (result, budget) = Evaluator.RunCountedObserved(
            StrategyNeutralBudgetParityTests.Program(source, host.Operations),
            limits,
            enableOptimizations: fusion,
            sequenceDiagnostics: diagnostics,
            hostOperations: host.Operations,
            enableLoopOptimization: true);
        string outcome;
        if (result.IsOk)
            outcome = $"ok {SixRouteAgreement.Neutral(result.Value.Value)}";
        else
        {
            var error = KatLangError.FromEvalError(result.Error);
            outcome = $"err {error.Code} at {error.Span}";
        }

        return new Observed(
            outcome,
            result.IsError ? DescribeErrorTree(result.Error) : null,
            $"{budget.ConsumedSteps}/{budget.ConsumedExpressionCheckpoints}/{budget.PeakDepth}/{budget.MaterializedItems}",
            string.Join(",", host.Calls),
            diagnostics.GetSnapshot());
    }

    // ── 1. The route: the written forms fuse through the lazy branch; the plain call is the control ───────────

    /// <summary>
    /// One receiver of the counted <c>filter</c>: the definitions it needs, its text, the predicate, the count, every
    /// callback call in order, the source execution of the fused forms, and the predicate calls they make (one per
    /// candidate).
    /// </summary>
    private sealed record Receiver(
        string Id,
        string Definitions,
        string Text,
        string Predicate,
        int Count,
        string Calls,
        string Execution,
        long PredicateCalls);

    private static readonly Receiver[] Receivers =
    [
        // A map stage: each position is mapped just before its predicate runs.
        new("map-stage", "", "range(1, 6).map({ trace(x) + 1 })", "{ trace(x) > 3 }", 4,
            "trace(1),trace(2),trace(2),trace(3),trace(3),trace(4),trace(4),trace(5),trace(5),trace(6),trace(6),trace(7)",
            LazySourceExecution, 6),
        // A filter scan: the scan accepts a position (its verdict runs) before the counted filter judges it.
        new("filter-scan", "", "range(1, 6).filter({ trace(x) > 1 })", "{ trace(x) mod 2 == 0 }", 3,
            "trace(1),trace(2),trace(2),trace(3),trace(3),trace(4),trace(4),trace(5),trace(5),trace(6),trace(6)",
            LazySourceExecution, 5),
        // A prefix asks its source for no position past its limit: the mapper never runs for the inputs 5 to 9.
        new("take-prefix", "", "range(1, 9).map({ trace(x) + 1 }).take(4)", "{ trace(x) > 3 }", 2,
            "trace(1),trace(2),trace(2),trace(3),trace(3),trace(4),trace(4),trace(5)",
            LazySourceExecution, 4),
        // A literal with deferred elements: each element is evaluated when its position is read.
        new("deferred-literal", "S(k) = trace(k)\n", "[S(1), S(2), S(3)]", "{ trace(x) > 1 }", 2,
            "trace(1),trace(1),trace(2),trace(2),trace(3),trace(3)",
            LazySourceExecution, 3),
        // A loop's result is three scans stacked at run time: each candidate climbs the whole stack and is judged by the
        // counted filter before the next candidate is inspected.
        new("loop-scan-stack", "Step(xs) = xs.filter{trace(x) >= 0}\n", "repeat(Step([0, 1, 2]), 3)", "{ trace(x) > 0 }", 2,
            "trace(0),trace(0),trace(0),trace(0),trace(1),trace(1),trace(1),trace(1),trace(2),trace(2),trace(2),trace(2)",
            LazySourceExecution, 3),
        // Contrast: a constant literal is a concrete list, so the same written form reads it as a collection.
        new("constant-literal", "", "[1, 2, 3]", "{ trace(x) > 1 }", 2,
            "trace(1),trace(2),trace(3)",
            EagerSourceExecution, 3),
    ];

    private static string Written(Receiver receiver) => $"{receiver.Definitions}{receiver.Text}.filter({receiver.Predicate}).count";

    private static string PlainCount(Receiver receiver) => $"{receiver.Definitions}count({receiver.Text}.filter({receiver.Predicate}))";

    private static string PlainCall(Receiver receiver) => $"{receiver.Definitions}count(filter({receiver.Text}, {receiver.Predicate}))";

    /// <summary>
    /// The written form of every lazy receiver as a row of the shared strategy-parity corpus
    /// (<see cref="StrategyNeutralBudgetParityTests.Corpus"/>), which sweeps step, item and string budgets.
    /// </summary>
    internal static IEnumerable<(string Id, string Source)> WrittenLazyForms()
        => Receivers.Where(static receiver => receiver.Execution == LazySourceExecution)
            .Select(static receiver => ($"lazy-{receiver.Id}", Written(receiver)));

    public static TheoryData<string> ReceiverIds()
    {
        var data = new TheoryData<string>();
        foreach (var receiver in Receivers)
            data.Add(receiver.Id);
        return data;
    }

    [Theory]
    [MemberData(nameof(ReceiverIds))]
    public void TheWrittenFormsFuseThroughTheirSourceBranch_AndThePlainCallFallsBack_WithTheSameCallsAndBudget(string id)
    {
        var receiver = Receivers.Single(candidate => candidate.Id == id);
        var written = Run(Written(receiver), fusion: true);
        var plainCount = Run(PlainCount(receiver), fusion: true);
        var generic = Run(Written(receiver), fusion: false);
        var control = Run(PlainCall(receiver), fusion: true);

        AssertFused(written, receiver, "dot-filter-dot-count");
        AssertFused(plainCount, receiver, "plain-count-dot-filter");

        // With fusion off, the written form builds the filter stage and counts it.
        Assert.Equal(0, generic.Stats.FilterCountFusionHits);
        Assert.Equal("sequence pipeline optimization disabled", Assert.Single(generic.Stats.FallbackReasons).Key);

        // The plain call fuses only a written range, so with fusion on it falls back to the generic composition.
        Assert.Equal(0, control.Stats.FilterCountFusionHits);
        var fallback = Assert.Single(control.Stats.Pipelines);
        Assert.False(fallback.Optimized);
        Assert.Equal("plain-count-plain-filter", fallback.Form);
        Assert.Equal("non-range source for plain filter-count", fallback.FallbackReason);
        Assert.Equal("not executed", fallback.SourceExecution);

        // Every route counts the same items with the same callback calls, in the same order, and charges the same
        // steps, checkpoints, peak depth and materialized items.
        foreach (var (route, run) in new[] { ("written", written), ("plain count", plainCount), ("generic", generic), ("plain call", control) })
        {
            Assert.True($"ok {receiver.Count}" == run.Outcome, $"{route}: {run.Outcome}");
            Assert.True(receiver.Calls == run.Calls, $"{route}: {run.Calls}");
            Assert.True(written.Work == run.Work, $"{route}: {run.Work}, written {written.Work}");
        }
    }

    private static void AssertFused(Observed run, Receiver receiver, string form)
    {
        Assert.Equal(1, run.Stats.FilterCountFusionHits);
        Assert.Equal(0, run.Stats.FilterCountFusionFallbacks);
        var pipeline = Assert.Single(run.Stats.Pipelines);
        Assert.True(pipeline.Optimized, pipeline.FallbackReason);
        Assert.Equal(form, pipeline.Form);
        Assert.Equal(receiver.Execution, pipeline.SourceExecution);
        Assert.Equal("source is not builtin range", pipeline.SourceExecutionFallbackReason);
        Assert.Equal(receiver.PredicateCalls, pipeline.PredicateCalls);
        Assert.Equal(receiver.Count, pipeline.ResultCount);
    }

    // ── 2. Cancellation requested by a callback inside the lazy branch ─────────────────────────────────────

    /// <summary>
    /// Where the cancelling <c>stop()</c> runs, and how many times the uncancelled run calls it. The other callbacks
    /// trace. In every program the fused branch reads the receiver; the cancelling callback runs while it judges a
    /// position (the predicate), reads one (a mapper, a deferred literal cell), or discovers one (the verdict of the
    /// one scan below it, or of a scan in a stack of 30 that a loop built, where each candidate climbs the stack from
    /// the bottom).
    /// </summary>
    private static readonly Dictionary<string, (string Source, int Stops)> CancellationSites = new()
    {
        ["predicate"] = ("count(range(1, 50).filter({ trace(x) > 0 }).filter({ stop() > 0 and x > 0 }))", 50),
        ["mapper"] = ("range(1, 50).map({ stop() + x }).filter({ trace(x) > 0 }).count", 50),
        ["inner scan"] = ("range(1, 50).filter({ stop() > 0 and x > 0 }).filter({ trace(x) > 0 }).count", 50),
        ["stacked scans"] = ("Step(xs) = xs.filter{stop() > 0 and x >= 0}\nrepeat(Step([0, 1, 2, 3]), 30).filter({ trace(x) > 0 }).count", 120),
        ["deferred cell"] = ("S(k) = k + 0 * stop()\n[S(1), S(2), S(3), S(4), S(5), S(6), S(7), S(8), S(9), S(10), S(11), S(12)].filter({ trace(x) > 0 }).count", 12),
    };

    public static TheoryData<string, int> CancellationPoints()
    {
        var data = new TheoryData<string, int>();
        foreach (var site in CancellationSites.Keys)
        {
            foreach (var cancelAt in new[] { 1, 2, 7 })
                data.Add(site, cancelAt);
        }

        return data;
    }

    /// <summary>One cancelled run: whether it threw the caller's token, and the callbacks it made.</summary>
    private sealed record Cancelled(bool ThrewTheCallersToken, bool EveryCallbackSawTheRunToken, int Stops, string Calls, SequencePipelineDiagnosticsSnapshot? Stats);

    private static Cancelled RunCancelled(string source, int cancelAt, bool? fusion)
    {
        using var cancellation = new CancellationTokenSource();
        var host = new Host(cancellation, cancelAt);
        var diagnostics = new SequencePipelineDiagnostics();
        var threw = false;
        try
        {
            if (fusion is { } fused)
            {
                Evaluator.RunCountedObserved(
                    StrategyNeutralBudgetParityTests.Program(source, host.Operations),
                    enableOptimizations: fused,
                    sequenceDiagnostics: diagnostics,
                    hostOperations: host.Operations,
                    enableLoopOptimization: true,
                    cancellationToken: cancellation.Token);
            }
            else
            {
                // The public engine runs the production configuration, fusion on.
                KatLangEngine.Run(source, new RunOptions { HostOperations = host.Operations, EvaluationCancellationToken = cancellation.Token });
            }
        }
        catch (OperationCanceledException thrown)
        {
            threw = thrown.CancellationToken == cancellation.Token;
        }

        return new Cancelled(threw, host.EveryCallbackSawTheRunToken, host.Stops, string.Join(",", host.Calls), fusion is null ? null : diagnostics.GetSnapshot());
    }

    [Theory]
    [MemberData(nameof(CancellationPoints))]
    public void CancellationByACallbackInsideTheLazyBranch_ThrowsTheCallersToken_AfterTheSameCalls_AndNoFurtherCallback(string site, int cancelAt)
    {
        var (source, stops) = CancellationSites[site];

        // The uncancelled run makes more stop() calls than the cancelling one, so the cancellation cuts real work.
        var complete = Run(source, fusion: false);
        Assert.StartsWith("ok ", complete.Outcome, StringComparison.Ordinal);
        var calls = complete.Calls.Split(',');
        Assert.Equal(stops, calls.Count(static call => call.StartsWith("stop#", StringComparison.Ordinal)));

        // A cancelled run makes exactly the calls the uncancelled run makes up to the cancelling stop(), and no other.
        var expected = string.Join(",", calls.Take(Array.IndexOf(calls, $"stop#{cancelAt}") + 1));

        var generic = RunCancelled(source, cancelAt, fusion: false);
        var fused = RunCancelled(source, cancelAt, fusion: true);
        var engine = RunCancelled(source, cancelAt, fusion: null);
        foreach (var (route, run) in new[] { ("generic", generic), ("fused", fused), ("engine", engine) })
        {
            Assert.True(run.ThrewTheCallersToken, $"{route}: the run did not throw OperationCanceledException with the caller's token");
            Assert.True(run.EveryCallbackSawTheRunToken, $"{route}: a callback received another token");
            Assert.True(cancelAt == run.Stops, $"{route}: {run.Stops} stop() calls");
            Assert.True(expected == run.Calls, $"{route}: {run.Calls}\nexpected: {expected}");
        }

        // The fused run was cancelled inside the lazy branch; the generic run built the stage.
        Assert.Equal(1, fused.Stats!.FilterCountFusionHits);
        Assert.Equal(LazySourceExecution, Assert.Single(fused.Stats.Pipelines).SourceExecution);
        Assert.Equal(0, generic.Stats!.FilterCountFusionHits);
    }

    // ── 3. Budget boundaries ───────────────────────────────────────────────────────────────────────────────

    // A map receiver: 30 mapper and 30 predicate calls; the range, the map stage and the 26 kept items are reserved.
    private const string MapReceiver = "range(1, 30).map({ x + 1 }).filter({ x > 5 }).count";

    // A scan receiver: 30 inner and 28 outer verdicts; the inner scan reserves its 28 matches when it completes.
    private const string ScanReceiver = "range(1, 30).filter({ x > 2 }).filter({ x mod 2 == 0 }).count";

    private const string LiteralReceiver = "S(k) = k\n[S(1), S(2), S(3)].filter({ x > 1 }).count";

    // The predicate calls G, which reads its argument one depth level further in.
    private const string NestedPredicate = "G(v) = v > 1\nP(v) = G(v)\nrange(1, 5).map({ x + 1 }).filter(P).count";

    // The scan below fails while the counted filter looks for its first position.
    internal const string FailingDiscovery = "range(1, 5).filter({ 10 / (x - 3) > 0 }).filter({ x > 0 }).count";

    /// <summary>
    /// A program, its limit, the outcome on both strategies, the work charged when the run ended
    /// (steps / expression checkpoints / peak depth / materialized items), and whether the fused run reached the lazy
    /// branch. Spans are 1-based and end-exclusive.
    /// </summary>
    private static readonly (string Id, string Source, EvaluationLimits Limits, string Outcome, string Work, bool InBranch)[] Boundaries =
    [
        ("map, steps at the work", MapReceiver, new() { MaxSteps = 60 }, "ok 26", "60/366/1/86", true),
        // One step short: the last predicate call is refused, at the written filter.
        ("map, steps one short", MapReceiver, new() { MaxSteps = 59 }, "err EvaluationStepLimitExceeded at [1:1, 1:46)", "59/360/1/60", true),
        // Half the steps: the sixteenth position's mapper is refused, at the map call that built the stage.
        ("map, steps half", MapReceiver, new() { MaxSteps = 30 }, "err EvaluationStepLimitExceeded at [1:1, 1:28)", "30/186/1/60", true),
        ("map, items at the work", MapReceiver, new() { MaxMaterializedItems = 86 }, "ok 26", "60/366/1/86", true),
        // The 26 kept items are reserved after the last predicate call, at the written filter, as the stage reserves them.
        ("map, items one short", MapReceiver, new() { MaxMaterializedItems = 85 }, "err MaterializationLimitExceeded at [1:1, 1:46)", "60/366/1/60", true),
        // The map stage reserves its 30 positions when it is built, before the fused branch starts.
        ("map, items below the stage", MapReceiver, new() { MaxMaterializedItems = 59 }, "err MaterializationLimitExceeded at [1:1, 1:28)", "0/6/0/30", false),
        ("scan, items at the work", ScanReceiver, new() { MaxMaterializedItems = 72 }, "ok 14", "58/466/1/72", true),
        ("scan, items one short", ScanReceiver, new() { MaxMaterializedItems = 71 }, "err MaterializationLimitExceeded at [1:1, 1:56)", "58/466/1/58", true),
        // The inner scan reserves its matches when the fused branch asks it past its last candidate: its own refusal.
        ("scan, items below the inner scan", ScanReceiver, new() { MaxMaterializedItems = 57 }, "err MaterializationLimitExceeded at [1:1, 1:31)", "58/466/1/30", true),
        ("scan, steps one short", ScanReceiver, new() { MaxSteps = 57 }, "err EvaluationStepLimitExceeded at [1:1, 1:56)", "57/456/1/30", true),
        ("literal, items at the work", LiteralReceiver, new() { MaxMaterializedItems = 5 }, "ok 2", "6/31/1/5", true),
        ("literal, items one short", LiteralReceiver, new() { MaxMaterializedItems = 4 }, "err MaterializationLimitExceeded at [2:1, 2:37)", "6/31/1/3", true),
        ("nested predicate, depth at the peak", NestedPredicate, new() { MaxDepth = 2 }, "ok 5", "15/71/2/15", true),
        // One level short: the first predicate call is refused where G reads its argument.
        ("nested predicate, depth one short", NestedPredicate, new() { MaxDepth = 1 }, "err EvaluationDepthExceeded at [2:10, 2:11)", "2/13/1/10", true),
        ("failing discovery, steps at the work", FailingDiscovery, new() { MaxSteps = 3 }, "err DivisionByZero at [1:22, 1:34)", "3/45/1/5", true),
        // One step short: the third verdict of the scan below is refused, at that scan.
        ("failing discovery, steps one short", FailingDiscovery, new() { MaxSteps = 2 }, "err EvaluationStepLimitExceeded at [1:1, 1:41)", "2/34/1/5", true),
    ];

    public static TheoryData<string> BoundaryIds()
    {
        var data = new TheoryData<string>();
        foreach (var boundary in Boundaries)
            data.Add(boundary.Id);
        return data;
    }

    [Theory]
    [MemberData(nameof(BoundaryIds))]
    public void ABudgetBoundary_ChargesTheSameWork_AndSucceedsOrRefusesAtTheSamePosition_OnBothStrategies(string id)
    {
        var (_, source, limits, outcome, work, inBranch) = Boundaries.Single(boundary => boundary.Id == id);
        var generic = Run(source, fusion: false, limits);
        var fused = Run(source, fusion: true, limits);

        Assert.Equal(outcome, generic.Outcome);
        Assert.Equal(work, generic.Work);
        Assert.Equal(generic.Outcome, fused.Outcome);
        Assert.Equal(generic.ErrorTree, fused.ErrorTree);
        Assert.Equal(generic.Work, fused.Work);

        Assert.Equal(0, generic.Stats.FilterCountFusionHits);
        Assert.Equal(inBranch ? 1 : 0, fused.Stats.FilterCountFusionHits);
        if (inBranch)
            Assert.Equal(LazySourceExecution, Assert.Single(fused.Stats.Pipelines).SourceExecution);
    }
}
