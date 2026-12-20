using KatLang.Evaluation;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

/// <summary>Whole values and left-to-right effects on every invocation route.</summary>
public sealed class EagerReduceTests
{
    private static readonly TimeSpan WaitLimit = TimeSpan.FromSeconds(30);

    private static Task<SixRouteAgreement.Observation> RunAsync(string source)
        => SixRouteAgreement.OnEveryRouteAsync(source);

    private static void RequireCleanParse(string source, HostOperations operations) => ParseValidRoot(source, operations);

    private static Algorithm.User ParseValidRoot(string source, HostOperations operations)
    {
        var parsed = Parser.Parse(source, new RunOptions { HostOperations = operations });
        Assert.False(parsed.HasErrors, string.Join(Environment.NewLine, parsed.Diagnostics.Select(static d => d.Message)));
        return parsed.Root;
    }

    private static string Outcome(SixRouteAgreement.Observation observation) => observation.Kind switch
    {
        "ok" => $"ok {observation.Value}",
        "err" => $"err {observation.Errors[0][..observation.Errors[0].IndexOf(':')]}",
        _ => observation.Kind,
    };
    public static TheoryData<string, string, string> RegressionCases() => new()
    {
        { "Pick(item, acc) = item\nreduce([1, 2], Pick, 1 / 0)", "err DivisionByZero", "" },
        { "Pick(item, acc) = item\nreduce([1, 2], Pick, trace(7))", "ok 2", "trace(7)" },
        { "R(item, acc) = if(item == 1, 1 / 0, item)\nreduce([1, 2], R, 0)", "err DivisionByZero", "" },
        { "R(item, acc) = if(item == 1, trace(item), item)\nreduce([1, 2], R, 0)", "ok 2", "trace(1)" },
        { "Add(item, acc) = item + acc\nreduce([1, 2], Add, 1 / 0)", "err DivisionByZero", "" },
        { "Digits(item, acc) = acc * 10 + item\nreduce([1, 2, 3], Digits, 0)", "ok 123", "" },
        { "Pick(item, acc) = item\nreduce([], Pick, trace(7))", "ok 7", "trace(7)" },
        { "Pick(item, acc) = item\nreduce([], Pick, 1 / 0)", "err DivisionByZero", "" },
        { "reduce([], trace(5), trace(7))", "ok 7", "trace(7)" },
        { "reduce((), 1 / 0, trace(7))", "ok 7", "trace(7)" },
        { "Pick(item, acc) = item\nreduce([1 / 0, 2], Pick, 0)", "err DivisionByZero", "" },
        { "Pick(item, acc) = item\nreduce([1 / 0, 2], Pick, trace(0))", "err DivisionByZero", "" },
        { "Pick(item, acc) = item\nreduce([trace(1), trace(2)], Pick, trace(0))", "ok 2", "trace(1),trace(2),trace(0)" },
        { "reduce([1], 42, 1 / 0)", "err DivisionByZero", "" },
        { "reduce([1], 42, trace(0))", "err NotAnAlgorithm", "trace(0)" },
        { "reduce([[1][9]], 42, 1 / 0)", "err BadIndex", "" },
        { "R(x, a) = trace(x)\nreduce([trace(10), trace(20)], R, trace(0))", "ok 20", "trace(10),trace(20),trace(0),trace(10),trace(20)" },
        { "R(x, a) = if(x == 2, 1 / 0, trace(x))\nreduce([1, 2, 3], R, trace(0))", "err DivisionByZero", "trace(0),trace(1)" },
        { "Ignore(x) = 4\nIgnore(reduce([1], 42, 1 / 0))", "ok 4", "" },
        { "R(item, acc) = trace(item)\nreduce(range(1, 10)[1, 4], R, 0)", "ok 5", "trace(2),trace(5)" },
    };

    [Theory]
    [MemberData(nameof(RegressionCases))]
    public async Task Fold_FinishesInputThenInitialThenEachStep(string source, string expected, string hostCalls)
    {
        var observation = await RunAsync(source);
        Assert.Equal(expected, Outcome(observation));
        Assert.Equal(hostCalls, string.Join(",", observation.HostCalls));
    }

    [Fact]
    public async Task EffectOrder_TheFirstStepDrawsFirst()
    {
        var hostCounter = await RunAsync("R(item, acc) = tock() * item + acc\nreduce([1, 2], R, 0)");
        Assert.Equal("ok 5", Outcome(hostCounter));
        Assert.Equal(["tock#1", "tock#2"], hostCounter.HostCalls);

        var native = await RunAsync("R(item, acc) = tick() * item + acc\nreduce([1, 2], R, 0)");
        Assert.Equal("ok 5", Outcome(native));
    }

    [Fact]
    public async Task EffectOrder_StartsWithInitialAndPreservesGroupedResults()
    {
        const string reducer = "R(item, acc) = trace(item), acc\n";
        var fold = await RunAsync(reducer + "reduce([1, 2], R, trace(0))");
        Assert.Equal("ok S[2, S[1, 0]]", Outcome(fold));
        Assert.Equal(["trace(0)", "trace(1)", "trace(2)"], fold.HostCalls);
    }

    [Fact]
    public async Task AccumulatorReadTwice_RunsTheEarlierStepAndTheInitialComputationOnce()
    {
        var observation = await RunAsync("R(item, acc) = trace(item) + acc + acc\nreduce([1, 2], R, trace(100))");
        Assert.Equal("ok 404", Outcome(observation));
        Assert.Equal(["trace(100)", "trace(1)", "trace(2)"], observation.HostCalls);

        var native = await RunAsync("R(item, acc) = tick() + acc + acc\nreduce([1, 2], R, tick())");
        Assert.Equal("ok 11", Outcome(native));
    }

    [Fact]
    public async Task ForwardedAccumulator_WasEvaluatedEvenIfIgnored()
    {
        const string definitions = "Ignore(x) = 0\nSecond(x, y) = y\n";
        var ignored = await RunAsync(definitions + "R(item, acc) = Ignore(acc) + item\nreduce([1, 2], R, trace(9))");
        Assert.Equal("ok 2", Outcome(ignored));
        Assert.Equal(["trace(9)"], ignored.HostCalls);

        var read = await RunAsync(definitions + "R(item, acc) = Second(acc, acc) + Second(item, acc)\nreduce([1, 2], R, trace(9))");
        Assert.Equal("ok 36", Outcome(read));
        Assert.Equal(["trace(9)"], read.HostCalls);
    }

    [Fact]
    public async Task DemandedEarlierStepFailure_KeepsItsErrorAndGainsOneStepFrame()
    {
        var observation = await RunAsync("R(item, acc) = if(item == 1, 1 / 0, item + acc)\nreduce([1, 2, 3], R, 0)");
        Assert.Equal("err DivisionByZero", Outcome(observation));
        var error = Assert.Single(observation.Errors);
        Assert.Equal(1, CountOccurrences(error, "while evaluating reduce step"));
        Assert.Contains("@ [1:30, 1:35)", error);
    }

    [Fact]
    public async Task DemandedInitialFailure_UsesTheInitialAccumulatorDiagnostic()
    {
        const string definitions = "Add(item, acc) = Id(item) + acc\nId(x) = x\nInc(x) = x + 1\n";
        var demanded = await RunAsync(definitions + "Probe(u) = reduce([1, 2], Add, Inc)\nProbe(0)");
        Assert.Equal("err ArityMismatch", Outcome(demanded));
        Assert.Contains("initial accumulator", Assert.Single(demanded.Errors));

        var empty = await RunAsync(definitions + "Probe(u) = reduce([], Add, Inc)\nProbe(0)");
        Assert.Equal("err ArityMismatch", Outcome(empty));
        Assert.Contains("initial accumulator", Assert.Single(empty.Errors));

        var ignored = await RunAsync("Pick(item, acc) = item\nInc(x) = x + 1\nProbe(u) = reduce([1, 2], Pick, Inc)\nProbe(0)");
        Assert.Equal("err ArityMismatch", Outcome(ignored));
        Assert.Contains("initial accumulator", Assert.Single(ignored.Errors));
    }

    [Fact]
    public async Task FailureOfAnEarlierElement_PrecedesEveryStep()
    {
        var observation = await RunAsync("R(item, acc) = trace(item)\nreduce([1, [2][5], 3], R, trace(0))");
        Assert.Equal("err BadIndex", Outcome(observation));
        Assert.Empty(observation.HostCalls);
    }

    public static TheoryData<string, string, string> AccumulatorSlots() => new()
    {
        { "R(item, (a, b)) = (a + item, b + 1)\nreduce([4, 6], R, (0, 0))", "ok S[10, 2]", "" },
        { "R(item, (a, b)) = (item, b)\nreduce([1, 2], R, (trace(0), 0))", "ok S[2, 0]", "trace(0)" },
        { "R(item, (a, b)) = item\nreduce([1, 2], R, 1 / 0)", "err DivisionByZero", "" },
        { "R(item, [a, b]) = item\nreduce([1], R, (1, 2))", "err TypeMismatch", "" },
        { "R(item, (a, b)) = item\nreduce([1], R, (1, 2, 3))", "err ArityMismatch", "" },
        { "R(item, 0) = item\nR(item, acc) = item + acc\nreduce([1, 2], R, trace(0))", "ok 3", "trace(0)" },
        { "R(0, acc) = 0\nR(item, acc) = item\nreduce([1, 2], R, trace(0))", "ok 2", "trace(0)" },
        { "R(item, acc) = item\nreduce([1, 2], R, trace(0))", "ok 2", "trace(0)" },
        { "Keep(item, acc) = acc\n[reduce([1, 2], Keep, ())]", "ok L[S[]]", "" },
        { "Keep(item, acc) = acc\nreduce([1, 2], Keep, [])", "ok L[]", "" },
        { "Keep(item, acc) = acc\nreduce([1, 2], Keep, (5, 6))", "ok S[5, 6]", "" },
        { "Two(item, acc) = item, acc\nreduce([1, 2], Two, 0)", "ok S[2, S[1, 0]]", "" },
        { "Coll(item, *rest) = rest\nreduce([1], Coll, (5, 6))", "ok L[S[5, 6]]", "" },
        { "Coll(item, *rest) = rest\nreduce([1], Coll, ())", "ok L[S[]]", "" },
        { "Cnt(item, acc) = count(acc)\nreduce([1, 2], Cnt, (5, 6, 7))", "ok 1", "" },
        { "Clear(item, acc) = ()\nLen(item, acc) = [acc].count\nreduce([1, 2], Len, ())", "ok 1", "" },
        { "reduce([2, 3], Math.Pow, 2)", "ok 81", "" },
        { "reduce([2, 3], Math.Pow, 1 / 0)", "err DivisionByZero", "" },
        { "reduce([2, 3], Math.Pow, trace(2))", "ok 81", "trace(2)" },
        { "Pick(item, acc) = item\nA = Pick\nreduce([1, 2], A, 1 / 0)", "err DivisionByZero", "" },
        { "Pick(item, acc) = item\nFold(f, xs) = reduce(xs, f, 1 / 0)\nFold(Pick, [1, 2])", "err DivisionByZero", "" },
    };

    [Theory]
    [MemberData(nameof(AccumulatorSlots))]
    public async Task AccumulatorSlot_IsDemandedThroughTheOrdinaryBinderAndArgumentRoles(string source, string expected, string hostCalls)
    {
        var observation = await RunAsync(source);
        Assert.Equal(expected, Outcome(observation));
        Assert.Equal(hostCalls, string.Join(",", observation.HostCalls));
    }

    [Fact]
    public async Task HostReducer_DemandsTheAccumulatorAsAnOrdinaryArgument()
    {
        foreach (var suspending in new[] { false, true })
        {
            var calls = new List<string>();
            Result Join(IReadOnlyList<Result> args)
            {
                lock (calls) calls.Add($"join({SixRouteAgreement.Neutral(args[0])}, {SixRouteAgreement.Neutral(args[1])})");
                return new Result.ListValue([args[0], args[1]]);
            }

            var operation = suspending
                ? HostOperation.CreateAsync("join", async (args, _) => { await Task.Yield(); return Join(args); }, "item", "acc")
                : HostOperation.Create("join", (args, _) => Join(args), "item", "acc");
            var options = new RunOptions { HostOperations = HostOperations.Create(operation) };
            const string source = "reduce([1, 2], join, 0)";
            RequireCleanParse(source, options.HostOperations);
            var result = suspending ? await KatLangEngine.RunAsync(source, options) : KatLangEngine.Run(source, options);

            var success = Assert.IsType<RunResult.Success>(result);
            Assert.Equal("L[2, L[1, 0]]", SixRouteAgreement.Neutral(success.Value));
            Assert.Equal(["join(1, 0)", "join(2, L[1, 0])"], calls);
        }
    }

    [Fact]
    public async Task InitialCallableIdentity_IsNotTransferredToTheReducer()
    {
        const string definitions = "Inc(x) = x + 1\nCall(item, acc) = acc(item)\n";
        Assert.Equal("ok 2", Outcome(await RunAsync(definitions + "Call(1, Inc)")));
        Assert.Equal("err NotAnAlgorithm", Outcome(await RunAsync("Zero() = 0\nCall(item, acc) = acc()\nreduce([1], Call, Zero)")));
        Assert.Equal("err ArityMismatch", Outcome(await RunAsync(definitions + "Probe(u) = reduce([1], Call, Inc)\nProbe(0)")));
        Assert.Equal("err NotAnAlgorithm", Outcome(await RunAsync(
            definitions + "Later(item, acc) = if(item == 1, 5, acc(item))\nreduce([1, 2], Later, 0)")));
    }

    [Fact]
    public async Task InitialWrittenCallPlan_IsNotTransferredToTheReducer()
    {
        const string definitions = "F(x) = x + trace(x)\nCap(meta c) = c.Invoke()\n";
        var direct = await RunAsync(definitions + "R(item, acc) = Cap(acc)\nR(1, F(5))");
        Assert.Equal("ok 10", Outcome(direct));

        var forwarded = await RunAsync(definitions + "R(item, acc) = Cap(acc)\nreduce([1], R, F(5))");
        Assert.Equal("err NotAnAlgorithm", Outcome(forwarded));
        Assert.Equal(["trace(5)"], forwarded.HostCalls);

        var declared = await RunAsync("F(x) = x + trace(x)\nR(item, meta acc) = acc.Invoke()\nreduce([1], R, F(5))");
        Assert.Equal("err NotAnAlgorithm", Outcome(declared));
        Assert.Equal(["trace(5)"], declared.HostCalls);

        var step = await RunAsync("R(item, meta acc) = item\nreduce([1, 2], R, 0)");
        Assert.Equal("err NotAnAlgorithm", Outcome(step));
    }

    [Fact]
    public async Task InitialRetainedSlice_IsNotTransferredToTheReducer()
    {
        const string definitions = "Cnt(item, acc) = count(acc)\n";
        var direct = await RunAsync(definitions + "F(*xs) = Cnt(1, xs)\nF(trace(1), trace(2))");
        Assert.Equal("ok 2", Outcome(direct));
        Assert.Empty(direct.HostCalls);

        var folded = await RunAsync(definitions + "F(*xs) = reduce([1], Cnt, xs)\nF(trace(1), trace(2))");
        Assert.Equal("ok 2", Outcome(folded));
        Assert.Equal(["trace(1)", "trace(2)"], folded.HostCalls);
    }

    [Fact]
    public async Task WrittenSpread_IsFormedEvenWhenItsSlotIsIgnored()
    {
        var observation = await RunAsync("Pick(item, acc) = item\nOne = [trace(9)]\nreduce([1, 2], Pick, One*)");
        Assert.Equal("ok 2", Outcome(observation));
        Assert.Equal(["trace(9)"], observation.HostCalls);

        var failing = await RunAsync("Pick(item, acc) = trace(item)\nBad = 1 / 0\nreduce([1, 2], Pick, Bad*)");
        Assert.Equal("err DivisionByZero", Outcome(failing));
        Assert.Empty(failing.HostCalls);
    }

    [Theory]
    [InlineData("reduce([1, 2], Pick, 1 / 0)")]
    [InlineData("[1, 2].reduce(Pick, 1 / 0)")]
    [InlineData("Fold = reduce\nFold([1, 2], Pick, 1 / 0)")]
    [InlineData("Fold = reduce\n[1, 2].Fold(Pick, 1 / 0)")]
    [InlineData("Fold(xs, f, i) = reduce(xs, f, i)\nFold([1, 2], Pick, 1 / 0)")]
    public async Task PlainDottedAndAliasedCalls_ShareTheEagerFold(string call)
    {
        Assert.Equal("err DivisionByZero", Outcome(await RunAsync("Pick(item, acc) = item\n" + call)));
    }

    [Theory]
    [InlineData("reduce([1, 2], T, 0)")]
    [InlineData("[1, 2].reduce(T, 0)")]
    [InlineData("Fold = reduce\nFold([1, 2], T, 0)")]
    public async Task PlainDottedAndAliasedCalls_ShareTheEffectOrder(string call)
    {
        var observation = await RunAsync("T(item, acc) = tock() * item + acc\n" + call);
        Assert.Equal("ok 5", Outcome(observation));
    }

    private static (EvalResult<Evaluator.CountedResult> Result, EvaluationBudget Budget) Observe(string source, bool optimized = true)
    {
        var parsed = SourceProvenance.ParseValid(source);
        return Evaluator.RunCountedObserved(new Expr.AlgorithmExpr(parsed.Root), enableOptimizations: optimized);
    }

    private static async Task<(EvalResult<Evaluator.CountedResult> Result, EvaluationBudget Budget)> ObserveSuspendingAsync(
        string source)
    {
        var parsed = SourceProvenance.ParseValid(source);
        var cache = new HoldingAsyncZeroArgPropertyResultCache(holdAtAccess: 1);
        var run = Evaluator.RunCountedObservedAsync(new Expr.AlgorithmExpr(parsed.Root), zeroArgPropertyResultCache: cache).AsTask();
        try
        {
            Assert.Same(cache.Reached, await Task.WhenAny(cache.Reached, run));
            Assert.False(run.IsCompleted);
        }
        finally
        {
            cache.Release();
        }
        return await run;
    }

    private const string CallingAdd = "Id(x) = x\nAdd(item, acc) = Id(item) + acc\n";

    [Theory]
    [InlineData(2)]
    [InlineData(200)]
    [InlineData(3000)]
    public async Task AccumulatingFold_RunsAtTheDepthOfOneStep(int count)
    {
        var source = CallingAdd + $"Seed = 0\nreduce(range(1, {count}), Add, Seed)";
        var expected = (long)count * (count + 1) / 2;
        var (twoResult, twoBudget) = Observe(CallingAdd + "Seed = 0\nreduce(range(1, 2), Add, Seed)");
        Assert.True(twoResult.IsOk);

        foreach (var optimized in new[] { false, true })
        {
            var (result, budget) = Observe(source, optimized);
            Assert.True(result.IsOk, result.IsError ? result.Error.ToString() : null);
            Assert.Equal(expected.ToString(), SixRouteAgreement.Neutral(result.Value.Value));
            Assert.Equal(twoBudget.PeakDepth, budget.PeakDepth);
            Assert.True(budget.PeakDepth < EvaluationLimits.MaxSupportedDepth);
            Assert.Equal(0, budget.CurrentDepth);
        }

        var (suspended, suspendedBudget) = await ObserveSuspendingAsync(source);
        Assert.True(suspended.IsOk, suspended.IsError ? suspended.Error.ToString() : null);
        Assert.Equal(expected.ToString(), SixRouteAgreement.Neutral(suspended.Value.Value));
        Assert.Equal(twoBudget.PeakDepth, suspendedBudget.PeakDepth);
    }

    [Fact]
    public void GenuineRecursionInsideAReducer_StillReachesTheDepthLimit()
    {
        var (result, budget) = Observe("Deep(item, acc) = Deep(item, acc) + 1\nreduce(range(1, 50), Deep, 0)");
        Assert.True(result.IsError);
        Assert.True(Innermost(result.Error) is EvalError.EvaluationDepthExceeded or EvalError.EvaluationStackExhausted, result.Error.ToString());
        Assert.Equal(0, budget.CurrentDepth);

        var (nested, nestedBudget) = Observe(
            CallingAdd + "Outer(item, acc) = reduce(range(1, item), Add, acc)\nreduce(range(1, 40), Outer, 0)");
        Assert.True(nested.IsOk, nested.IsError ? nested.Error.ToString() : null);
        Assert.Equal(Enumerable.Range(1, 40).Sum(static n => n * (n + 1) / 2).ToString(), SixRouteAgreement.Neutral(nested.Value.Value));
        Assert.Equal(0, nestedBudget.CurrentDepth);
    }

    [Fact]
    public void StepLimit_CountsEveryInvocationEvenWhenTheAccumulatorIsIgnored()
    {
        const string source = "Pick(item, acc) = item\nreduce(range(1, 1000), Pick, 0)";
        var (unlimited, budget) = Observe(source);
        Assert.True(unlimited.IsOk);

        var parsed = SourceProvenance.ParseValid(source);
        var (exact, _) = Evaluator.RunCountedObserved(new Expr.AlgorithmExpr(parsed.Root), new EvaluationLimits { MaxSteps = budget.ConsumedSteps });
        Assert.True(exact.IsOk);
        Assert.Equal(1000, budget.ConsumedSteps);
        var (limited, exhausted) = Evaluator.RunCountedObserved(new Expr.AlgorithmExpr(parsed.Root),
            new EvaluationLimits { MaxSteps = budget.ConsumedSteps - 1 });
        Assert.True(limited.IsError);
        Assert.IsType<EvalError.EvaluationStepLimitExceeded>(Innermost(limited.Error));
        Assert.Equal(0, exhausted.CurrentDepth);
    }

    [Theory]
    [InlineData("R(item, acc) = pause(item) + acc\nreduce([1, 2, 3], R, 0)", 1)]
    [InlineData("R(item, acc) = acc + pause(item)\nreduce([1, 2, 3], R, 0)", 1)]
    public async Task CancellationDuringASuspendedStep_StartsNoFurtherStep(string source, int pausedItem)
    {
        using var cancellation = new CancellationTokenSource();
        var reached = new TaskCompletionSource(TaskCreationOptions.RunContinuationsAsynchronously);
        var release = new TaskCompletionSource(TaskCreationOptions.RunContinuationsAsynchronously);
        var paused = new List<string>();
        var operations = HostOperations.Create(HostOperation.CreateAsync("pause", async (args, _) =>
        {
            lock (paused) paused.Add(SixRouteAgreement.Neutral(args[0]));
            reached.TrySetResult();
            await release.Task;
            return args[0];
        }, "x"));
        RequireCleanParse(source, operations);
        var task = KatLangEngine.RunAsync(source, new RunOptions { HostOperations = operations, EvaluationCancellationToken = cancellation.Token });
        try
        {
            await reached.Task.WaitAsync(WaitLimit);
            Assert.False(task.IsCompleted);
            cancellation.Cancel();
        }
        finally
        {
            release.TrySetResult();
        }

        var thrown = await Assert.ThrowsAnyAsync<OperationCanceledException>(async () => await task);
        Assert.Equal(cancellation.Token, thrown.CancellationToken);
        Assert.Equal([pausedItem.ToString()], paused);
    }

    [Fact]
    public void CancellationDuringASynchronousDemandedStep_EndsTheRunWithTheHostToken()
    {
        using var cancellation = new CancellationTokenSource();
        var stopped = new List<string>();
        var operations = HostOperations.Create(HostOperation.Create("stop", (args, _) =>
        {
            lock (stopped) stopped.Add(SixRouteAgreement.Neutral(args[0]));
            cancellation.Cancel();
            return args[0];
        }, "x"));
        const string source = "R(item, acc) = acc + stop(item)\nreduce([1, 2, 3], R, 0)";
        RequireCleanParse(source, operations);

        var thrown = Assert.ThrowsAny<OperationCanceledException>(
            () => KatLangEngine.Run(source, new RunOptions { HostOperations = operations, EvaluationCancellationToken = cancellation.Token }));
        Assert.Equal(cancellation.Token, thrown.CancellationToken);
        Assert.Equal(["1"], stopped);
    }

    [Fact]
    public void HostExceptionInInitial_ReachesTheCallerAsTheSameObject()
    {
        var thrown = new InvalidOperationException("host failure");
        var operations = HostOperations.Create(HostOperation.Create("fail", (_, _) => throw thrown));
        const string source = CallingAdd + "reduce(range(1, 3000), Add, fail())";
        RequireCleanParse(source, operations);

        var caught = Assert.Throws<InvalidOperationException>(
            () => KatLangEngine.Run(source, new RunOptions { HostOperations = operations }));
        Assert.Same(thrown, caught);
    }

    private static int Item(Result value) => (int)((Result.Atom)value).Value;

    [Theory]
    [InlineData(false, Flow.Normal, 4)]
    [InlineData(false, Flow.Suppressed, 4)]
    [InlineData(true, Flow.Normal, 4)]
    [InlineData(true, Flow.Suppressed, 4)]
    [InlineData(false, Flow.Normal, 100)]
    [InlineData(false, Flow.Suppressed, 100)]
    public void SynchronousCallbacks_HaveTheirOwnHostContext(bool accumulatorFirst, Flow flow, int count)
    {
        var ambient = new AsyncLocal<int>();
        var contexts = Enumerable.Range(0, count + 1).Select(_ => new SynchronizationContext()).ToArray();
        var caller = SynchronizationContext.Current;
        var entries = new List<int>();
        var observations = new List<(int Item, int Ambient, bool OwnContext, bool Suppressed)>();
        var operations = HostOperations.Create(
            HostOperation.Create("enter", (args, _) =>
            {
                var item = Item(args[0]);
                entries.Add(ambient.Value);
                ambient.Value = item;
                SynchronizationContext.SetSynchronizationContext(contexts[item]);
                return args[0];
            }, "x"),
            HostOperation.Create("observe", (args, _) =>
            {
                var item = Item(args[0]);
                observations.Add((item, ambient.Value, SynchronizationContext.Current == contexts[item], ExecutionContext.IsFlowSuppressed()));
                return new Result.Atom(0);
            }, "x"));
        var body = accumulatorFirst ? "acc + enter(item) + observe(item)" : "enter(item) + acc + observe(item)";
        var source = $"Add(item, acc) = {body}\nreduce(range(1, {count}), Add, 0)";
        RequireCleanParse(source, operations);

        var run = HostFlow.Under(flow, () => KatLangEngine.Run(source, new RunOptions { HostOperations = operations }));
        Assert.Equal((count * (count + 1) / 2).ToString(), SixRouteAgreement.Neutral(Assert.IsType<RunResult.Success>(run).Value));
        Assert.Equal(Enumerable.Repeat(0, count), entries);
        Assert.Equal(Enumerable.Range(1, count).Select(i => (i, i, true, flow == Flow.Suppressed)), observations);
        Assert.Equal(0, ambient.Value);
        Assert.Same(caller, SynchronizationContext.Current);
    }

    [Theory]
    [InlineData("Add(item, acc) = mark(item) + acc")]
    [InlineData("Id(x) = x\nAdd(item, acc) = Id(item) + acc + 0 * mark(item)")]
    public void LongFoldCallbacks_RunInOrder_OnTheCallingThread(string reducer)
    {
        const int count = 4000;
        var calls = new List<(int Item, int Thread, string? Name)>();
        var active = 0;
        var overlapped = false;
        var operations = HostOperations.Create(HostOperation.Create("mark", (args, _) =>
        {
            if (Interlocked.Increment(ref active) != 1) overlapped = true;
            lock (calls) calls.Add((Item(args[0]), Environment.CurrentManagedThreadId, Thread.CurrentThread.Name));
            Interlocked.Decrement(ref active);
            return args[0];
        }, "x"));
        var source = reducer + $"\nreduce(range(1, {count}), Add, 0)";
        RequireCleanParse(source, operations);

        RunResult? result = null;
        Exception? failure = null;
        var calling = -1;
        var thread = new Thread(() =>
        {
            calling = Environment.CurrentManagedThreadId;
            try { result = KatLangEngine.Run(source, new RunOptions { HostOperations = operations }); }
            catch (Exception error) { failure = error; }
        }, maxStackSize: 1024 * 1024);
        thread.Start();
        Assert.True(thread.Join(TimeSpan.FromMinutes(5)), "the fold did not finish");

        Assert.Null(failure);
        var success = Assert.IsType<RunResult.Success>(result);
        Assert.Equal(((long)count * (count + 1) / 2).ToString(), SixRouteAgreement.Neutral(success.Value));
        Assert.False(overlapped, "two host calls overlapped");
        var expected = Enumerable.Range(1, count);
        Assert.Equal(expected, calls.Select(static call => call.Item));
        Assert.All(calls, call => Assert.True(call.Thread == calling,
            $"mark({call.Item}) ran on thread {call.Thread} ({call.Name ?? "unnamed"})"));
    }

    [Theory]
    [InlineData("Add(item, acc) = pause(item) + acc")]
    [InlineData("Id(x) = x\nAdd(item, acc) = Id(item) + acc + 0 * pause(item)")]
    public async Task LongFoldWithGenuinelySuspendingCallbacks_KeepsTheirOrder(string reducer)
    {
        const int count = 3000;
        var calls = new List<int>();
        var active = 0;
        var overlapped = false;
        var operations = HostOperations.Create(HostOperation.CreateAsync("pause", async (args, _) =>
        {
            if (Interlocked.Increment(ref active) != 1) overlapped = true;
            await Task.Yield();
            lock (calls) calls.Add(Item(args[0]));
            Interlocked.Decrement(ref active);
            return args[0];
        }, "x"));
        var source = reducer + $"\nreduce(range(1, {count}), Add, 0)";
        RequireCleanParse(source, operations);

        var result = await KatLangEngine.RunAsync(source, new RunOptions { HostOperations = operations }).WaitAsync(TimeSpan.FromMinutes(5));

        var success = Assert.IsType<RunResult.Success>(result);
        Assert.Equal(((long)count * (count + 1) / 2).ToString(), SixRouteAgreement.Neutral(success.Value));
        Assert.False(overlapped, "two host calls overlapped");
        Assert.Equal(Enumerable.Range(1, count), calls);
    }

    private static EvalError Innermost(EvalError error)
    {
        while (error is EvalError.WithContext context)
            error = context.Inner;
        return error;
    }

    private static int CountOccurrences(string text, string value)
    {
        var count = 0;
        for (var index = text.IndexOf(value, StringComparison.Ordinal); index >= 0; index = text.IndexOf(value, index + value.Length, StringComparison.Ordinal))
            count++;
        return count;
    }
}
