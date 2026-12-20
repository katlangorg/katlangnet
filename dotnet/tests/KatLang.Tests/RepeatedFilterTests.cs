using System.Globalization;
using KatLang.Evaluation;
using KatLang.Evaluation.Caching;

namespace KatLang.Tests;

/// <summary>Many loop rounds over lists preserve order, stack safety and terminal refusals.</summary>
public sealed class RepeatedFilterTests
{
    private static async Task<SixRouteAgreement.Observation> Expect(string source, string expected, string hostCalls = "")
    {
        var observation = await SixRouteAgreement.OnEveryRouteAsync(source);
        var outcome = observation.Kind switch
        {
            "ok" => $"ok {observation.Value}",
            "err" => $"err {observation.Errors[0][..observation.Errors[0].IndexOf(':')]}",
            _ => observation.Kind,
        };
        Assert.Equal(expected, outcome);
        Assert.Equal(hostCalls, string.Join(",", observation.HostCalls));
        return observation;
    }

    private static string Height(int height) => height.ToString(CultureInfo.InvariantCulture);


    public static TheoryData<string, string> RepeatedStages() => new()
    {
        { "Step(xs) = xs.filter{x >= 0}\nrepeat(Step([0, 1]), 3000).count", "ok 2" },
        { "Step(xs) = xs.filter{x >= 0}\nrepeat(Step([0, 1]), 3000)", "ok L[0, 1]" },
        { "Step(xs) = xs.filter{x >= 0}\nrepeat(Step([0, 1]), 3000).first", "ok 0" },
        { "Step(xs) = xs.filter{x > 0}\nrepeat(Step([0, 1, 2]), 3000)", "ok L[1, 2]" },
        { "Step(xs) = xs.filter{x >= 0}.map{x + 1}\nrepeat(Step([0, 1]), 3000)", "ok L[3000, 3001]" },
        { "Step(xs) = xs.map{x + 1}.filter{x > 0}.take(2)\nrepeat(Step([0, 1, 2]), 3000)", "ok L[3000, 3001]" },
        { "Step(xs) = xs.filter{x >= 0}.take(1)\nrepeat(Step([0, 1]), 3000)", "ok L[0]" },
        { "Step(xs) = xs.filter{1 / x > 0}\nrepeat(Step([1, 0, 2]), 3000).first", "err DivisionByZero" },
        { "Step(xs) = xs.filter{1 / x > 0}\nrepeat(Step([1, 0, 2]), 3000).take(1)", "err DivisionByZero" },
        { "Step(xs) = xs.filter{1 / x > 0}\nrepeat(Step([1, 0, 2]), 3000).count", "err DivisionByZero" },
        { "Step(xs) = xs.filter{1 / x > 0}\nrepeat(Step([1, 0, 2]), 3000)", "err DivisionByZero" },
    };

    [Theory]
    [MemberData(nameof(RepeatedStages))]
    public async Task EveryRoundCompletesOnEveryRoute(string source, string expected)
        => await Expect(source, expected);


    private static Expr Program(string source) => new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);

    [Fact]
    public void TwentyThousandFilters_CompleteOnA256KiBThread_JudgingEachCandidateOnce()
    {
        const int Scans = 20_000;
        var program = Program("Step(xs) = xs.filter{tick() > 0 and x >= 0}\nrepeat(Step([0, 1]), " + Height(Scans) + ")");
        foreach (var optimized in new[] { false, true })
        {
            var (result, budget) = AstStructuralDepthProcessTests.RunOnThreadWithStack(
                256 * 1024, () => Evaluator.RunCountedObserved(program, enableOptimizations: optimized));
            Assert.True(result.IsOk, result.IsError ? result.Error.ToString() : null);
            Assert.Equal("L[0, 1]", SixRouteAgreement.Neutral(result.Value.Value));
            Assert.Equal(2L * Scans, budget.TickCount);
        }

        var mapped = Program("Step(xs) = xs.filter{tick() > 0 and x >= 0}.map{x + 1}\nrepeat(Step([0, 1]), " + Height(Scans) + ")");
        var (mappedResult, mappedBudget) = AstStructuralDepthProcessTests.RunOnThreadWithStack(
            256 * 1024, () => Evaluator.RunCountedObserved(mapped, enableOptimizations: true));
        Assert.True(mappedResult.IsOk, mappedResult.IsError ? mappedResult.Error.ToString() : null);
        Assert.Equal("L[20000, 20001]", SixRouteAgreement.Neutral(mappedResult.Value.Value));
        Assert.Equal(2L * Scans, mappedBudget.TickCount);
    }

    [Fact]
    public async Task TwentyThousandFilters_CompleteByTheTwinOnA256KiBThread()
    {
        var program = Program("Step(xs) = xs.filter{x >= 0}\nrepeat(Step([0, 1]), 20000).count");
        var pending = AstStructuralDepthProcessTests.RunOnThreadWithStack(256 * 1024, () =>
            Evaluator.RunCountedAsync(program, new RunScopedAsyncZeroArgPropertyResultCache()).AsTask());
        var result = await pending;
        Assert.True(result.IsOk, result.IsError ? result.Error.ToString() : null);
        Assert.Equal("2", SixRouteAgreement.Neutral(result.Value.Value));
    }


    [Fact]
    public async Task VerdictsFollowCandidateOrderWithinEachRound()
    {
        await Expect(
            "Step(xs) = xs.map{x + 10}.filter{trace(x) > 0}\nrepeat(Step([1, 2]), 3).count",
            "ok 2",
            "trace(11),trace(12),trace(21),trace(22),trace(31),trace(32)");
        await Expect(
            "Step(xs) = xs.map{x + 10}.filter{trace(x) != 21}\nrepeat(Step([1, 2]), 3).count",
            "ok 1",
            "trace(11),trace(12),trace(21),trace(22),trace(32)");
        await Expect(
            "Step(xs) = xs.map{x + 10}.filter{trace(x) > 0}\nrepeat(Step([1, 2]), 3).first",
            "ok 31",
            "trace(11),trace(12),trace(21),trace(22),trace(31),trace(32)");
    }

    [Fact]
    public async Task FailureInTheFirstRound_IsIndependentOfTheRepeatCount()
    {
        var one = await Expect("Step(xs) = xs.filter{1 / x > 0}\nrepeat(Step([1, 0, 2]), H).count\nH = 1", "err DivisionByZero");
        var tall = await Expect("Step(xs) = xs.filter{1 / x > 0}\nrepeat(Step([1, 0, 2]), H).count\nH = 2000", "err DivisionByZero");
        Assert.Equal(one.Errors, tall.Errors);
        Assert.Contains("while evaluating filter predicate for item 1", tall.Errors[0], StringComparison.Ordinal);
    }

    [Fact]
    public async Task AStepLimit_IsReachedAtTheSameStepOnBothRoutes()
    {
        const string source = "Step(xs) = xs.filter{x >= 0}\nrepeat(Step([0, 1, 2]), 400).count";
        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
        var unlimited = Evaluator.RunCountedObserved(program, enableOptimizations: false);
        Assert.True(unlimited.Result.IsOk);
        var steps = unlimited.Budget.ConsumedSteps;
        foreach (var limit in new[] { steps, steps - 1 })
        {
            var limits = new EvaluationLimits { MaxSteps = limit };
            var sync = Evaluator.RunCountedObserved(program, limits, enableOptimizations: false);
            var twin = await Evaluator.RunCountedObservedAsync(program, limits, new RunScopedAsyncZeroArgPropertyResultCache());
            Assert.Equal(limit == steps, sync.Result.IsOk);
            Assert.Equal(sync.Result.IsOk, twin.Result.IsOk);
            if (!sync.Result.IsOk)
            {
                Assert.Equal(KatLangErrorCode.EvaluationStepLimitExceeded, sync.Result.Error.Code);
                Assert.Equal(KatLangErrorCode.EvaluationStepLimitExceeded, twin.Result.Error.Code);
            }

            Assert.Equal(sync.Budget.ConsumedSteps, twin.Budget.ConsumedSteps);
            Assert.Equal(sync.Budget.ConsumedExpressionCheckpoints, twin.Budget.ConsumedExpressionCheckpoints);
        }
    }


    [Fact]
    public async Task Cancellation_DuringALongRun_EndsTheRunWithoutAnotherVerdict()
    {
        foreach (var asynchronous in new[] { false, true })
        {
            using var cancellation = new CancellationTokenSource();
            var calls = 0;
            Result Stop()
            {
                if (Interlocked.Increment(ref calls) == 100) cancellation.Cancel();
                return new Result.Atom(1);
            }

            var operations = asynchronous
                ? HostOperations.Create(HostOperation.CreateAsync("stop", async (_, _) =>
                {
                    await Task.Yield();
                    return Stop();
                }))
                : HostOperations.Create(HostOperation.Create("stop", (_, _) => Stop()));
            var options = new RunOptions { HostOperations = operations, EvaluationCancellationToken = cancellation.Token };
            const string source = "Step(xs) = xs.filter{stop() > 0 and x >= 0}\nrepeat(Step([0, 1, 2, 3]), 2000).count";
            var thrown = asynchronous
                ? await Assert.ThrowsAnyAsync<OperationCanceledException>(() => KatLangEngine.RunAsync(source, options))
                : Assert.ThrowsAny<OperationCanceledException>(() => KatLangEngine.Run(source, options));
            Assert.Equal(cancellation.Token, thrown.CancellationToken);
            Assert.Equal(100, Volatile.Read(ref calls));
        }
    }

    [Theory]
    [InlineData("Step(xs) = xs.filter{x > 0}\nS = repeat(Step([1, 2]), 30).filter{S.count >= x}\nS")]
    [InlineData("Step(xs) = xs.filter{x > 0 and S.count >= 0}\nS = repeat(Step([1, 2]), 30)\nS")]
    public async Task ReentrantFilter_StopsAtTheRecursionLimit(string source)
    {
        var result = await SixRouteAgreement.OnEveryRouteAsync(source, limits: new EvaluationLimits { MaxDepth = 32 });
        Assert.Equal(KatLangErrorCode.EvaluationDepthExceeded.ToString(), result.Errors.Single().Split(':')[0]);
    }
}
