using KatLang.Evaluation.Caching;
using static KatLang.Tests.SixRouteAgreement;

namespace KatLang.Tests;

/// <summary>
/// The order in which a callee DEMANDS its supplied argument computations (Model C, NEED-01..05;
/// constitution CALL-03, restated 2026-10-09). Every callee forms its supply the same way — only
/// arbitrary explicit spreads are evaluated at formation, and cardinality is checked before any
/// other demand — so what a callee owns is which suspended computations it demands, and when:
/// <list type="bullet">
/// <item>a collection builtin demands its collection first, then its value controls in parameter
/// order, and a failure ends the run before any later slot is demanded;</item>
/// <item>a Math wrapper checks each argument's numeric type and each random bound's domain
/// in parameter order before the next demand (<c>ApplyMathNativeCall</c>);</item>
/// <item>a host operation reads and checks each whole argument in parameter order before the host runs
/// (<c>CollectHostOperationArguments</c>).</item>
/// </list>
/// Each program runs on the six routes, which must agree exactly (value, every error's code,
/// message and span, host-call log); the expected outcome and host log are written by hand.
/// <c>pair(a, b)</c> is a two-parameter host operation that logs its arguments when it runs.
/// </summary>
public class ArgumentDemandOrderTests
{
    [Theory]
    [InlineData("take(trace([1, 2, 3]), trace(2))", "ok L[1, 2]", "trace(L[1, 2, 3]) | trace(2)")]
    [InlineData("contains(trace([1, 2]), trace(2))", "ok true", "trace(L[1, 2]) | trace(2)")]
    [InlineData("Add(x, y) = x + y\nreduce(trace([1, 2]), Add, trace(0))", "ok 3", "trace(L[1, 2]) | trace(0)")]
    [InlineData("contains(1 / 0, trace(2))", "err DivisionByZero", "")]
    // Formation comes first: the spread control is evaluated before the builtin demands its collection.
    [InlineData("take(trace([1, 2, 3]), trace(2)*)", "ok L[1, 2]", "trace(2) | trace(L[1, 2, 3])")]
    public async Task CollectionBuiltin_DemandsItsCollection_ThenItsControls(string source, string outcome, string hostCalls)
        => AssertOutcome(await OnEveryRouteAsync(source), outcome, hostCalls);

    [Theory]
    [InlineData("contains([[trace(1)], [trace(2)]], [trace(3)])", "ok false", "trace(1) | trace(2) | trace(3)")]
    [InlineData("contains([[1], [1 / 0]], [1])", "err DivisionByZero", "")]
    // A failure constructing the input precedes even a failing non-list item expression.
    [InlineData("contains([[1 / 0]], 1 + 'a')", "err DivisionByZero", "")]
    [InlineData("contains([1, [1 + 'a']], [1 / 0])", "err TypeMismatch", "")]
    [InlineData("contains([[2], [tick()]], [tick()])", "ok true", "")]
    [InlineData("contains([], [1 / 0])", "err DivisionByZero", "")]
    [InlineData("distinct([[1 / 0]]).count", "err DivisionByZero", "")]
    public async Task Comparison_ReadsWholeElementsInOrder_ThenTheSearchedItem(string source, string outcome, string hostCalls)
        => AssertOutcome(await OnEveryRouteAsync(source), outcome, hostCalls);

    [Theory]
    [InlineData("pow(trace('a'), trace(1))", "err TypeMismatch", "trace('a')")]
    [InlineData("pow(trace(2), trace('a'))", "err TypeMismatch", "trace(2) | trace('a')")]
    [InlineData("pow(trace(2), trace(3))", "ok 8", "trace(2) | trace(3)")]
    [InlineData("Math.Pow(trace('a'), trace(1))", "err TypeMismatch", "trace('a')")]
    [InlineData("log(trace(1), trace(0))", "ok NaN", "trace(1) | trace(0)")]
    [InlineData("Math.Log(trace(-1), trace('bad'))", "err TypeMismatch", "trace(-1) | trace('bad')")]
    [InlineData("log(trace('bad'), trace(0))", "err TypeMismatch", "trace('bad')")]
    [InlineData("log(trace(1), trace(0), trace(2))", "err ArityMismatch", "")]
    [InlineData("randomInt(trace('a'), trace(1))", "err TypeMismatch", "trace('a')")]
    public async Task MathAndRandomWrappers_DemandAndCheckOneArgumentAtATime(string source, string outcome, string hostCalls)
        => AssertOutcome(await OnEveryRouteAsync(source), outcome, hostCalls);

    [Theory]
    [InlineData("randomInt(1.5, 1 / 0)", "IllegalInEval", "")]
    [InlineData("randomInt(1.5, trace(3))", "IllegalInEval", "")]
    [InlineData("randomInt(1e40, trace(3))", "IllegalInEval", "")]
    [InlineData("Math.RandomInt(-1e40, trace(3))", "IllegalInEval", "")]
    [InlineData("random(ln(0), trace(3))", "IllegalInEval", "")]
    [InlineData("Math.Random(sqrt(-1), trace(3))", "IllegalInEval", "")]
    [InlineData("Math.RandomInt(ln(0), trace(3))", "IllegalInEval", "")]
    [InlineData("Math.RandomInt(trace(1.5), trace(3))", "IllegalInEval", "trace(1.5)")]
    [InlineData("random(trace('a'), trace(3))", "TypeMismatch", "trace('a')")]
    [InlineData("randomInt(trace(1), 1 / 0)", "DivisionByZero", "trace(1)")]
    [InlineData("randomInt(trace(1), trace(2.5))", "IllegalInEval", "trace(1) | trace(2.5)")]
    [InlineData("random(trace(1), ln(0))", "IllegalInEval", "trace(1)")]
    [InlineData("Math.Random(trace(3), trace(1))", "IllegalInEval", "trace(3) | trace(1)")]
    [InlineData("randomInt(trace(3), trace(1))", "IllegalInEval", "trace(3) | trace(1)")]
    // Formation and cardinality still precede wrapper demands.
    [InlineData("randomInt(1.5, trace(3)*)", "IllegalInEval", "trace(3)")]
    [InlineData("randomInt(trace(1.5), trace(3), 4)", "ArityMismatch", "")]
    [InlineData("range(1.5, 1 / 0)", "IllegalInEval", "")]
    public async Task RandomBounds_RejectEachBoundBeforeTheInterval(string source, string code, string hostCalls)
        => AssertOutcome(await OnEveryRouteAsync(source), "err " + code, hostCalls);

    [Theory]
    [InlineData("pair(trace(1), trace(2))", "ok 1", "trace(1) | trace(2) | pair(1, 2)")]
    [InlineData("pair([trace(1), trace(2)], trace(3))", "ok L[1, 2]", "trace(1) | trace(2) | trace(3) | pair(L[1, 2], 3)")]
    [InlineData("pair(trace(1), 1 / 0)", "err DivisionByZero", "trace(1)")]
    [InlineData("pair(1 / 0, trace(2))", "err DivisionByZero", "")]
    // The parameters are the caller's transported cells: pair demands F's b, then F's a.
    [InlineData("F(a, b) = pair(b, a)\nF(trace(1), trace(2))", "ok 2", "trace(2) | trace(1) | pair(2, 1)")]
    public async Task HostOperation_DemandsEveryArgumentInParameterOrder_BeforeItRuns(string source, string outcome, string hostCalls)
        => AssertOutcome(await OnEveryRouteAsync(source), outcome, hostCalls);

    [Theory]
    [InlineData("pair(Capture(Inc(1)), 1 / 0)", "TypeMismatch", "")]
    [InlineData("pair(Capture(Inc(1)), trace(2))", "TypeMismatch", "")]
    [InlineData("pair([[Capture(Inc(1)).Arguments]], trace(2))", "TypeMismatch", "")]
    [InlineData("pair([Capture(Inc(1)), trace(1)], trace(2))", "TypeMismatch", "trace(1)")]
    [InlineData("pair([Capture(Inc(1)), 1 / 0], trace(2))", "DivisionByZero", "")]
    [InlineData("pair(Capture(Inc(1)), trace(2)*)", "TypeMismatch", "trace(2)")]
    public async Task HostOperation_ChecksEachArgumentAfterReadingItWhole(string call, string code, string hostCalls)
    {
        const string definitions = "Capture(meta op) = op\nInc(x) = x + 1\n";
        AssertOutcome(await OnEveryRouteAsync(definitions + call), "err " + code, hostCalls);
    }

    /// <summary>
    /// Each value slot is demanded AND validated before the next is demanded, so the second
    /// argument's division by zero is reached only where the first argument passes its check.
    /// </summary>
    [Theory]
    [InlineData("pow('a', 1 / 0)", "err TypeMismatch", "")]
    [InlineData("randomInt('a', 1 / 0)", "err TypeMismatch", "")]
    [InlineData("take('a', 1 / 0)", "err DivisionByZero", "")]
    [InlineData("range('a', 1 / 0)", "err TypeMismatch", "")]
    [InlineData("if('a', 1 / 0, 2)", "err TypeMismatch", "")]
    [InlineData("range(trace('a'), trace(1))", "err TypeMismatch", "trace('a')")]
    [InlineData("Step = {x + 1}\nrepeat(Step(trace(1)), trace('a'))", "err TypeMismatch", "trace('a')")]
    public async Task EachValueSlot_IsValidatedBeforeTheNextIsDemanded(string source, string outcome, string hostCalls)
        => AssertOutcome(await OnEveryRouteAsync(source), outcome, hostCalls);

    private static void AssertOutcome(Observation observation, string outcome, string hostCalls)
    {
        string[] expectedCalls = hostCalls.Length == 0 ? [] : hostCalls.Split(" | ");
        if (outcome.StartsWith("ok ", StringComparison.Ordinal))
        {
            Assert.True(observation.Kind == "ok", $"expected {outcome}, got {observation}");
            Assert.Equal(outcome["ok ".Length..], observation.Value);
        }
        else
        {
            var code = outcome["err ".Length..];
            Assert.True(observation.Kind == "err", $"expected {outcome}, got {observation}");
            Assert.StartsWith(code + ":", Assert.Single(observation.Errors), StringComparison.Ordinal);
        }

        Assert.Equal(expectedCalls, observation.HostCalls);
    }

    /// <summary>
    /// Runs <paramref name="source"/> on the six routes with the logging host operations and
    /// requires every route to agree with the synchronous engine. Returns the oracle.
    /// </summary>
    private static async Task<Observation> OnEveryRouteAsync(string source)
    {
        var oracle = await ObserveAsync(Route.EngineSync, source);
        foreach (var route in Routes.Skip(1))
        {
            var observation = await ObserveAsync(route, source);
            Assert.True(oracle.AgreesWith(observation), $"{route}: expected {oracle}, got {observation}\nsource:\n{source}");
        }

        return oracle;
    }

    private sealed class HostLog
    {
        public List<string> Calls { get; } = [];

        public Result Trace(Result value)
        {
            lock (Calls)
                Calls.Add($"trace({Neutral(value)})");
            return value;
        }

        public Result Pair(Result first, Result second)
        {
            lock (Calls)
                Calls.Add($"pair({Neutral(first)}, {Neutral(second)})");
            return first;
        }
    }

    private static HostOperations OperationsFor(HostLog log, bool suspending)
        => suspending
            ? HostOperations.Create(
                HostOperation.CreateAsync("trace", async (args, _) => { await Task.Yield(); return log.Trace(args[0]); }, "x"),
                HostOperation.CreateAsync("pair", async (args, _) => { await Task.Yield(); return log.Pair(args[0], args[1]); }, "a", "b"))
            : HostOperations.Create(
                HostOperation.Create("trace", (args, _) => log.Trace(args[0]), "x"),
                HostOperation.Create("pair", (args, _) => log.Pair(args[0], args[1]), "a", "b"));

    private static async Task<Observation> ObserveAsync(Route route, string source)
    {
        var log = new HostLog();
        var options = new RunOptions
        {
            HostOperations = OperationsFor(log, route is Route.EngineAsyncTwin or Route.ForcedTwin),
        };

        switch (route)
        {
            case Route.EngineSync:
                return FromRunResult(KatLangEngine.Run(source, options), log);
            case Route.EngineAsync:
            case Route.EngineAsyncTwin:
                return FromRunResult(await KatLangEngine.RunAsync(source, options), log);
        }

        var parsed = Parser.Parse(source, options);
        Assert.False(parsed.HasErrors, string.Join("\n", parsed.Diagnostics));
        var program = new Expr.AlgorithmExpr(parsed.Root);
        var (result, _) = route switch
        {
            Route.Generic => Evaluator.RunCountedObserved(program, enableOptimizations: false, hostOperations: options.HostOperations),
            Route.Optimized => Evaluator.RunCountedObserved(program, enableOptimizations: true, hostOperations: options.HostOperations),
            Route.ForcedTwin => await Evaluator.RunCountedObservedAsync(
                program,
                zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache(),
                hostOperations: options.HostOperations),
            _ => throw new ArgumentOutOfRangeException(nameof(route), route, null),
        };

        return result.IsError
            ? new Observation("err", null, [Describe(KatLangError.FromEvalError(result.Error))], [.. log.Calls])
            : new Observation("ok", Neutral(result.Value.Value), [], [.. log.Calls]);
    }

    private static Observation FromRunResult(RunResult result, HostLog log) => result switch
    {
        RunResult.Success success => new("ok", Neutral(success.Value), [], [.. log.Calls]),
        RunResult.EvalFailure failure => new("err", null, [.. failure.Errors.Select(Describe)], [.. log.Calls]),
        RunResult.ParseFailure failure => new("parse", null, [.. failure.Errors.Select(Describe)], [.. log.Calls]),
        RunResult.NoProgramOutput none => new("none", null, [none.Diagnostic.Code.ToString()], [.. log.Calls]),
    };

    private static string Describe(KatLangError error) => $"{error.Code}: {error.Message} @ {error.Span}";
}
