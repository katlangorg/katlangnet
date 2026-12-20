using KatLang.Evaluation;
using KatLang.Optimizations.Sequences;
using static KatLang.Tests.LoopDiagnosticParityAssertions;

namespace KatLang.Tests;

/// <summary>
/// The optimized dot filter followed by count consumes the completed receiver.
/// Compare callback order, work, failures and cancellation against generic execution
/// and the plain non-range fallback.
/// </summary>
public class CompleteReceiverFilterCountFusionTests
{
    internal const string EagerSourceExecution = "eager source collection";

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
        new("map-stage", "", "range(1, 6).map({ trace(x) + 1 })", "{ trace(x) > 3 }", 4,
            "trace(1),trace(2),trace(3),trace(4),trace(5),trace(6),trace(2),trace(3),trace(4),trace(5),trace(6),trace(7)",
            EagerSourceExecution, 6),
        new("filter-scan", "", "range(1, 6).filter({ trace(x) > 1 })", "{ trace(x) mod 2 == 0 }", 3,
            "trace(1),trace(2),trace(3),trace(4),trace(5),trace(6),trace(2),trace(3),trace(4),trace(5),trace(6)",
            EagerSourceExecution, 5),
        new("take-prefix", "", "range(1, 9).map({ trace(x) + 1 }).take(4)", "{ trace(x) > 3 }", 2,
            "trace(1),trace(2),trace(3),trace(4),trace(5),trace(6),trace(7),trace(8),trace(9),trace(2),trace(3),trace(4),trace(5)",
            EagerSourceExecution, 4),
        new("computed-literal", "S(k) = trace(k)\n", "[S(1), S(2), S(3)]", "{ trace(x) > 1 }", 2,
            "trace(1),trace(2),trace(3),trace(1),trace(2),trace(3)",
            EagerSourceExecution, 3),
        new("loop-scan-stack", "Step(xs) = xs.filter{trace(x) >= 0}\n", "repeat(Step([0, 1, 2]), 3)", "{ trace(x) > 0 }", 2,
            "trace(0),trace(1),trace(2),trace(0),trace(1),trace(2),trace(0),trace(1),trace(2),trace(0),trace(1),trace(2)",
            EagerSourceExecution, 3),
        new("constant-literal", "", "[1, 2, 3]", "{ trace(x) > 1 }", 2,
            "trace(1),trace(2),trace(3)",
            EagerSourceExecution, 3),
    ];

    private static string Written(Receiver receiver) => $"{receiver.Definitions}{receiver.Text}.filter({receiver.Predicate}).count";

    private static string PlainCount(Receiver receiver) => $"{receiver.Definitions}count({receiver.Text}.filter({receiver.Predicate}))";

    private static string PlainCall(Receiver receiver) => $"{receiver.Definitions}count(filter({receiver.Text}, {receiver.Predicate}))";

    /// <summary>
    /// Test the full receiver matrix in the strategy budget sweeps.
    /// (<see cref="StrategyNeutralBudgetParityTests.Corpus"/>), which sweeps step, item and string budgets.
    /// </summary>
    internal static IEnumerable<(string Id, string Source)> WrittenCompleteForms()
        => Receivers.Select(static receiver => ($"complete-{receiver.Id}", Written(receiver)));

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


    private static readonly Dictionary<string, (string Source, int Stops)> CancellationSites = new()
    {
        ["predicate"] = ("count(range(1, 50).filter({ trace(x) > 0 }).filter({ stop() > 0 and x > 0 }))", 50),
        ["mapper"] = ("range(1, 50).map({ stop() + x }).filter({ trace(x) > 0 }).count", 50),
        ["inner scan"] = ("range(1, 50).filter({ stop() > 0 and x > 0 }).filter({ trace(x) > 0 }).count", 50),
        ["stacked scans"] = ("Step(xs) = xs.filter{stop() > 0 and x >= 0}\nrepeat(Step([0, 1, 2, 3]), 30).filter({ trace(x) > 0 }).count", 120),
        ["literal item"] = ("S(k) = k + 0 * stop()\n[S(1), S(2), S(3), S(4), S(5), S(6), S(7), S(8), S(9), S(10), S(11), S(12)].filter({ trace(x) > 0 }).count", 12),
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
    public void CancellationByACallbackDuringAStage_ThrowsTheCallersToken_AfterTheSameCalls_AndNoFurtherCallback(string site, int cancelAt)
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

        // A callback building the source precedes commitment. Only a cancellation in
        // the outer predicate reaches the fused branch.
        var predicate = site == "predicate";
        Assert.Equal(predicate ? 1 : 0, fused.Stats!.FilterCountFusionHits);
        if (predicate)
            Assert.Equal(EagerSourceExecution, Assert.Single(fused.Stats.Pipelines).SourceExecution);
        else
            Assert.DoesNotContain(fused.Stats.Pipelines, static p => p.Optimized);
        Assert.Equal(0, generic.Stats!.FilterCountFusionHits);
    }


    private const string MapReceiver = "range(1, 30).map({ x + 1 }).filter({ x > 5 }).count";

    private const string ScanReceiver = "range(1, 30).filter({ x > 2 }).filter({ x mod 2 == 0 }).count";

    private const string LiteralReceiver = "S(k) = k\n[S(1), S(2), S(3)].filter({ x > 1 }).count";

    private const string NestedPredicate = "G(v) = v > 1\nP(v) = G(v)\nrange(1, 5).map({ x + 1 }).filter(P).count";

    internal const string FailingInput = "range(1, 5).filter({ 10 / (x - 3) > 0 }).filter({ x > 0 }).count";

    private static readonly (string Id, string Source, EvaluationLimits Limits, string Outcome, string Work, bool InBranch)[] Boundaries =
    [
        ("map, steps at the work", MapReceiver, new() { MaxSteps = 60 }, "ok 26", "60/366/1/86", true),
        ("map, steps one short", MapReceiver, new() { MaxSteps = 59 }, "err EvaluationStepLimitExceeded at [1:1, 1:46)", "59/360/1/60", true),
        ("map, steps half", MapReceiver, new() { MaxSteps = 30 }, "err EvaluationStepLimitExceeded at [1:1, 1:46)", "30/186/1/60", true),
        ("map, items at the work", MapReceiver, new() { MaxMaterializedItems = 86 }, "ok 26", "60/366/1/86", true),
        ("map, items one short", MapReceiver, new() { MaxMaterializedItems = 85 }, "err MaterializationLimitExceeded at [1:1, 1:46)", "60/366/1/60", true),
        ("map, items below the stage", MapReceiver, new() { MaxMaterializedItems = 59 }, "err MaterializationLimitExceeded at [1:1, 1:28)", "0/6/0/30", false),
        ("scan, items at the work", ScanReceiver, new() { MaxMaterializedItems = 72 }, "ok 14", "58/466/1/72", true),
        ("scan, items one short", ScanReceiver, new() { MaxMaterializedItems = 71 }, "err MaterializationLimitExceeded at [1:1, 1:56)", "58/466/1/58", true),
        ("scan, items below the inner scan", ScanReceiver, new() { MaxMaterializedItems = 57 }, "err MaterializationLimitExceeded at [1:1, 1:31)", "30/186/1/30", false),
        ("scan, steps one short", ScanReceiver, new() { MaxSteps = 57 }, "err EvaluationStepLimitExceeded at [1:1, 1:56)", "57/456/1/58", true),
        ("literal, items at the work", LiteralReceiver, new() { MaxMaterializedItems = 5 }, "ok 2", "6/34/1/5", true),
        ("literal, items one short", LiteralReceiver, new() { MaxMaterializedItems = 4 }, "err MaterializationLimitExceeded at [2:1, 2:37)", "6/34/1/3", true),
        ("nested predicate, depth at the peak", NestedPredicate, new() { MaxDepth = 2 }, "ok 5", "15/71/2/15", true),
        ("nested predicate, depth one short", NestedPredicate, new() { MaxDepth = 1 }, "err EvaluationDepthExceeded at [2:10, 2:11)", "6/37/1/10", true),
        ("failing input, steps at the work", FailingInput, new() { MaxSteps = 3 }, "err DivisionByZero at [1:22, 1:34)", "3/45/1/5", false),
        ("failing input, steps one short", FailingInput, new() { MaxSteps = 2 }, "err EvaluationStepLimitExceeded at [1:1, 1:41)", "2/34/1/5", false),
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
            Assert.Equal(EagerSourceExecution, Assert.Single(fused.Stats.Pipelines).SourceExecution);
    }
}
