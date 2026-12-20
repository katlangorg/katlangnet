using KatLang.Evaluation;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

/// <summary>
/// Ordinary lists, including each stage result, complete in order when demanded. Reuse is by binding.
/// Check values and failures alongside the independently observable traces.
/// <para>Unless a test names its route, every program runs on the six established routes
/// (<see cref="SixRouteAgreement"/>: the synchronous and asynchronous engines, the engine's genuinely
/// suspending asynchronous twin, the generic and the optimized evaluator, and the forced twin), which must
/// agree on the value, every error (code, message, span) and the exact host-call log.</para>
/// </summary>
public sealed class CompleteCollectionTests
{
    private static Task<SixRouteAgreement.Observation> RunAsync(string source)
        => SixRouteAgreement.OnEveryRouteAsync(source);

    private static string Outcome(SixRouteAgreement.Observation observation) => observation.Kind switch
    {
        "ok" => $"ok {observation.Value}",
        "err" => $"err {observation.Errors[0][..observation.Errors[0].IndexOf(':')]}",
        _ => observation.Kind,
    };

    private static async Task Expect(string source, string expected, string hostCalls)
    {
        var observation = await RunAsync(source);
        Assert.Equal(expected, Outcome(observation));
        Assert.Equal(hostCalls, string.Join(",", observation.HostCalls));
    }

    // ── 1. The issue's examples and the sharing pins ──────────────────────────────────────────

    /// <summary>source, expected outcome, expected host-call log.</summary>
    public static TheoryData<string, string, string> AcceptanceCases() => new()
    {
        { "[10, 1 / 0][0]", "err DivisionByZero", "" },
        { "[1, 2].map{if(n == 1, 10, 1 / 0)}.first", "err DivisionByZero", "" },
        { "[1, 0].filter{1 / n > 0}.take(1)", "err DivisionByZero", "" },
        { "L = [tick(), tick(), tick()]\nL[2, 0, 2], L[0], tick()", "ok S[S[3, 1, 3], 1, 4]", "" },
        { "L = [tick()]\nL, tick()", "ok S[L[1], 2]", "" },
        { "first(map([1 / 0], 7))", "err DivisionByZero", "" },
        { "count(map([1 / 0, 2], 7))", "err DivisionByZero", "" },
    };

    [Theory]
    [MemberData(nameof(AcceptanceCases))]
    public Task ConstructionAndSharing(string source, string expected, string hostCalls) => Expect(source, expected, hostCalls);

    // ── 2. List literals ──────────────────────────────────────────────────────────────────────

    public static TheoryData<string, string, string> LiteralCases() => new()
    {
        { "[trace(1), trace(2)].count", "ok 2", "trace(1),trace(2)" },
        { "[trace(1), trace(2)][1]", "ok 2", "trace(1),trace(2)" },
        { "[trace(1), trace(2)].last", "ok 2", "trace(1),trace(2)" },
        { "[trace(1), trace(2)].first", "ok 1", "trace(1),trace(2)" },
        { "[trace(1), (trace(2), trace(3))*, trace(4)].count", "ok 4", "trace(1),trace(2),trace(3),trace(4)" },
        { "[trace(1), (trace(2), trace(3))*][0]", "ok 1", "trace(1),trace(2),trace(3)" },
        { "[trace(1), { trace(2) / 0 }][1]", "err DivisionByZero", "trace(1),trace(2)" },
        { "[trace(1), { trace(2) / 0 }*][0]", "err DivisionByZero", "trace(1),trace(2)" },
        { "X = [trace(1)]\nX[0], X[0]", "ok S[1, 1]", "trace(1)" },
        { "F = [trace(1)]\nF()[0], F()[0]", "ok S[1, 1]", "trace(1),trace(1)" },
        // An element is evaluated in the literal's own environment.
        { "F(a) = [a + 1, a / 0]\nF(4)[0]", "err DivisionByZero", "" },
        // A parameter element is the parameter's own computation: one completion for both.
        { "F(a) = [a, a][1] + a\nF(trace(3))", "ok 6", "trace(3)" },
        // Nested lists are positions like any other.
        { "[[1 / 0], 2][1]", "err DivisionByZero", "" },
        { "[[1 / 0], 2][0].count", "err DivisionByZero", "" },
        { "[[trace(1), trace(2)], trace(3)]", "ok L[L[1, 2], 3]", "trace(1),trace(2),trace(3)" },
        { "[]", "ok L[]", "" },
        { "[()]", "ok L[S[]]", "" },
    };

    [Theory]
    [MemberData(nameof(LiteralCases))]
    public Task AListLiteral_CompletesItsItemsInOrder(string source, string expected, string hostCalls)
        => Expect(source, expected, hostCalls);

    // ── 3. map ────────────────────────────────────────────────────────────────────────────────

    public static TheoryData<string, string, string> MapCases() => new()
    {
        { "[trace(1), trace(2)].map{x * 10}[1]", "ok 20", "trace(1),trace(2)" },
        { "[1, 2, 3].map{trace(x)}.count", "ok 3", "trace(1),trace(2),trace(3)" },
        { "[1, 2, 3].map{trace(x)}.last", "ok 3", "trace(1),trace(2),trace(3)" },
        { "M = [1, 2, 3].map{trace(x)}\nM[1], M[1], M.count", "ok S[2, 2, 3]", "trace(1),trace(2),trace(3)" },
        { "map([], 7)", "ok L[]", "" },
        { "map([1], 7).count", "err NotAnAlgorithm", "" },
        { "map([1], 7)", "err NotAnAlgorithm", "" },
        { "map([trace(1)], 7).first", "err NotAnAlgorithm", "trace(1)" },
        { "(trace(1), trace(2)).map{x + 1}.first", "ok 2", "trace(1),trace(2)" },
        { "map(5, {x + 1})", "ok L[6]", "" },
        // Named, dotted, aliased and forwarded reads share the one stage.
        { "Twice(x) = trace(x) * 2\nM = map([1, 2], Twice)\nA = M\nM.first, A.first, A[1]", "ok S[2, 2, 4]", "trace(1),trace(2)" },
        { "Twice(x) = trace(x) * 2\nPass(v) = v[0]\nPass([1, 2].map(Twice)), 0", "ok S[2, 0]", "trace(1),trace(2)" },
        // A pipeline across a call boundary.
        { "Stage(xs) = xs.map{trace(x) + 1}\nStage([1, 2, 3])[2]", "ok 4", "trace(1),trace(2),trace(3)" },
    };

    [Theory]
    [MemberData(nameof(MapCases))]
    public Task Map_PreservesPositionsAndRunsEveryMapper(string source, string expected, string hostCalls)
        => Expect(source, expected, hostCalls);

    // ── 4. filter ─────────────────────────────────────────────────────────────────────────────

    public static TheoryData<string, string, string> FilterCases() => new()
    {
        { "[trace(1), trace(2), trace(3)].filter{x > 1}.first", "ok 2", "trace(1),trace(2),trace(3)" },
        { "[trace(1), trace(2), trace(3)].filter{x > 1}.count", "ok 2", "trace(1),trace(2),trace(3)" },
        { "F = [trace(1), trace(2), trace(3)].filter{x > 1}\nF.first, F.count, F.first", "ok S[2, 2, 2]", "trace(1),trace(2),trace(3)" },
        { "F = [1, 2, 3].filter{trace(x) > 1}\nF.first, F[1], F.count", "ok S[2, 3, 2]", "trace(1),trace(2),trace(3)" },
        { "[1, 0, 2].filter{1 / x > 0}.take(1)", "err DivisionByZero", "" },
        { "[1, 0, 2].filter{1 / x > 0}.take(2)", "err DivisionByZero", "" },
        { "F = [1, 0, 2].filter{1 / x > 0}\nF.first, F.take(1), F.first", "err DivisionByZero", "" },
        { "F = [1, 0, 2].filter{1 / x > 0}\nF.first, F.count", "err DivisionByZero", "" },
        { "filter([], 7)", "ok L[]", "" },
        { "[1].filter(7).take(0)", "err NotAnAlgorithm", "" },
        { "[1].filter(7).count", "err NotAnAlgorithm", "" },
        { "[1, 2].filter{x}", "err TypeMismatch", "" },
        { "[1 / 0, 2].filter{true}.count", "err DivisionByZero", "" },
        { "[1, 2, 3, 4, 5, 6].filter{x > 1}.map{x * 10}.filter{x > 30}.take(2)", "ok L[40, 50]", "" },
        { "[trace(1), trace(2), trace(3), trace(4)].filter{x > 1}.map{x * 10}.first", "ok 20", "trace(1),trace(2),trace(3),trace(4)" },
        { "[trace(1), trace(2), trace(3)].map{x * 10}.filter{x > 10}.first", "ok 20", "trace(1),trace(2),trace(3)" },
        { "[1, 2, 3, 4].map{trace(x)}.filter{x > 2}.map{x + 100}.take(1)", "ok L[103]", "trace(1),trace(2),trace(3),trace(4)" },
        { "[5, 6, 7].filter{x > 5}.filter{x > 6}.first", "ok 7", "" },
    };

    [Theory]
    [MemberData(nameof(FilterCases))]
    public Task Filter_CompletesInSourceOrder(string source, string expected, string hostCalls)
        => Expect(source, expected, hostCalls);

    // ── 5. take, first, last, count and selection ─────────────────────────────────────────────

    public static TheoryData<string, string, string> ConsumerCases() => new()
    {
        { "[trace(1), trace(2)].take(0)", "ok L[]", "trace(1),trace(2)" },
        { "[trace(1), trace(2)].take(-3)", "ok L[]", "trace(1),trace(2)" },
        { "[trace(1), trace(2)].take(1)", "ok L[1]", "trace(1),trace(2)" },
        { "[1, 2, 3].take(99)", "ok L[1, 2, 3]", "" },
        { "[1 / 0].take('a')", "err DivisionByZero", "" },
        { "[1 / 0].take(1 / 0)", "err DivisionByZero", "" },
        { "[1 / 0, 2].take(2).count", "err DivisionByZero", "" },
        { "L = [tick(), tick()]\nL.take(1), L[0], tick()", "ok S[L[1], 1, 3]", "" },
        { "L = [tick(), tick()]\nP = L.take(1)\nP[0], L[0], tick()", "ok S[1, 1, 3]", "" },
        { "[trace(1), trace(2), trace(3)].filter{x > 0}.take(2)", "ok L[1, 2]", "trace(1),trace(2),trace(3)" },
        { "[1, 2, 1 / 0].filter{x > 0}.take(2).count", "err DivisionByZero", "" },
        // `first`, `last` and `count` over an empty list.
        { "[1].filter{x > 9}.first", "err BadIndex", "" },
        { "[1].filter{x > 9}.last", "err BadIndex", "" },
        { "[1].filter{x > 9}.count", "ok 0", "" },
        // Selection validates and reads its selectors in written order.
        { "[trace(1), trace(2), trace(3)][2, 0]", "ok S[3, 1]", "trace(1),trace(2),trace(3)" },
        { "[1, 1 / 0][5]", "err DivisionByZero", "" },
        { "[1 / 0, 2][0, 'a']", "err DivisionByZero", "" },
        { "[1 / 0, 2]['a', 0]", "err DivisionByZero", "" },
        { "[1 / 0, 2][1, 9]", "err DivisionByZero", "" },
        { "[1, 2, 3].filter{x > 1}[1]", "ok 3", "" },
        { "[1, 2, 3].filter{x > 1}[2]", "err BadIndex", "" },
        { "[trace(1)].filter{x > 0}[2147483647]", "err BadIndex", "trace(1)" },
        { "[1, 0].filter{1 / x > 0}[2147483648]", "err DivisionByZero", "" },
        { "[trace(1), trace(2), trace(3)].filter{x > 0}[1, 0]", "ok S[2, 1]", "trace(1),trace(2),trace(3)" },
        { "[trace(1), trace(2)][]", "ok S[]", "trace(1),trace(2)" },
    };

    [Theory]
    [MemberData(nameof(ConsumerCases))]
    public Task AConsumer_ReceivesCompleteInputs(string source, string expected, string hostCalls)
        => Expect(source, expected, hostCalls);

    // ── 6. Patterns and deconstruction ────────────────────────────────────────────────────────

    public static TheoryData<string, string, string> PatternCases() => new()
    {
        { "P([a, b]) = 7\nP([trace(1), trace(2)])", "ok 7", "trace(1),trace(2)" },
        { "P([a, b]) = b\nP([trace(1), trace(2)])", "ok 2", "trace(1),trace(2)" },
        { "P([a, b]) = a + a\nP([trace(1), trace(2)])", "ok 2", "trace(1),trace(2)" },
        { "P([a, b]) = a\nP([1 / 0])", "err DivisionByZero", "" },
        { "P([a]) = 1\nP(x) = 2\nP([1 / 0, 2])", "err DivisionByZero", "" },
        { "P(0) = 1\nP(x) = 2\nP([1 / 0])", "err DivisionByZero", "" },
        { "P(0) = 1\nP(x) = 2\nP([1].filter{1 / 0 > 0})", "err ArityMismatch", "" },
        { "P(0) = 1\nP(x) = 2\nP([1].filter{x / 0 > 0})", "err DivisionByZero", "" },
        { "P([]) = 1\nP(x) = 2\nP([1].filter{x > 9})", "ok 1", "" },
        { "P([]) = 1\nP(x) = 2\nP([trace(1)].filter{x > 0})", "ok 2", "trace(1)" },
        { "P([a, *rest]) = rest.count\nP([1, 1 / 0, 1 / 0])", "err DivisionByZero", "" },
        { "P([a, *rest]) = rest[1]\nP([trace(1), trace(2), trace(3)])", "ok 3", "trace(1),trace(2),trace(3)" },
        { "P([[a, b], c]) = b\nP([[trace(1), trace(2)], trace(3)])", "ok 2", "trace(1),trace(2),trace(3)" },
        // A literal field is a field: it is read after the cardinality is known.
        { "P([0, b]) = 1\nP(x) = 2\nP([trace(5), trace(6)])", "ok 2", "trace(5),trace(6)" },
        { "a, b = [trace(1), 1 / 0]\na", "err DivisionByZero", "trace(1)" },
        { "a, b = [trace(1), trace(2)].map{x * 10}\nb", "ok 20", "trace(1),trace(2)" },
        // A repeated name compares whole values.
        { "P(x, x) = x\nP([1 + 1], [2])", "ok L[2]", "" },
        { "P(x, x) = 1\nP(x, y) = 2\nP([trace(1)], [trace(2)])", "ok 2", "trace(1),trace(2)" },
    };

    [Theory]
    [MemberData(nameof(PatternCases))]
    public Task APattern_ChecksKindAndCardinalityBeforeItsFields(string source, string expected, string hostCalls)
        => Expect(source, expected, hostCalls);

    // ── 7. Spread, strict builtins, equality, the run result and host arguments ───────────────

    public static TheoryData<string, string, string> WholeValueCases() => new()
    {
        // An explicit spread reads the level it opens, in order, and supplies values.
        { "F(*xs) = xs.count\nF([trace(1), trace(2)]*)", "ok 2", "trace(1),trace(2)" },
        { "F(*xs) = xs[1]\nF([trace(1), trace(2)].filter{x > 0}*)", "ok 2", "trace(1),trace(2)" },
        { "[[trace(1)], trace(2)]*", "ok S[L[1], 2]", "trace(1),trace(2)" },
        { "sum([trace(1), trace(2)])", "ok 3", "trace(1),trace(2)" },
        { "[trace(3), trace(1)].order", "ok L[1, 3]", "trace(3),trace(1)" },
        { "skip([trace(1), trace(2)], 1)", "ok L[2]", "trace(1),trace(2)" },
        { "contains([[trace(1)], 2], [1])", "ok true", "trace(1)" },
        { "distinct([[trace(1)], [trace(1)]]).count", "ok 1", "trace(1),trace(1)" },
        { "atoms([[trace(1)], trace(2)])", "ok L[1, 2]", "trace(1),trace(2)" },
        // A failing initial follows all input effects, even when the reducer ignores it.
        { "Pick(item, acc) = item\nreduce([trace(1), trace(2)], Pick, 1 / 0)", "err DivisionByZero", "trace(1),trace(2)" },
        { "[trace(1)] == [trace(2)]", "ok false", "trace(1),trace(2)" },
        { "[1, 1 / 0] == [2, 3]", "err DivisionByZero", "" },
        { "[trace(1), [trace(2)]] != [1, [2]]", "ok false", "trace(1),trace(2)" },
        { "[trace(1), [trace(2), trace(3)]], trace(4)", "ok S[L[1, L[2, 3]], 4]", "trace(1),trace(2),trace(3),trace(4)" },
        { "[1, 1 / 0]", "err DivisionByZero", "" },
        { "trace([1 + 1, 2])", "ok L[2, 2]", "trace(L[2, 2])" },
        { "trace([trace(1)].map{x + 1})", "ok L[2]", "trace(1),trace(L[2])" },
    };

    [Theory]
    [MemberData(nameof(WholeValueCases))]
    public Task AWholeValueConsumer_ReadsEveryPositionInOrder(string source, string expected, string hostCalls)
        => Expect(source, expected, hostCalls);

    // ── 8. Diagnostics read nothing ───────────────────────────────────────────────────────────

    [Fact]
    public async Task ADiagnostic_DescribesTheCompletedList()
    {
        var literal = await RunAsync("[1, trace(2)] + 1");
        Assert.Equal("err TypeMismatch", Outcome(literal));
        Assert.Equal(["trace(2)"], literal.HostCalls);
        Assert.Contains("a list value with 2 elements: [1, 2]", literal.Errors[0], StringComparison.Ordinal);

        var scan = await RunAsync("[trace(1)].filter{x > 0} + 1");
        Assert.Equal("err TypeMismatch", Outcome(scan));
        Assert.Equal(["trace(1)"], scan.HostCalls);
        Assert.Contains("a list value with 1 element: [1]", scan.Errors[0], StringComparison.Ordinal);
    }

    [Fact]
    public async Task APredicateFailure_ReportsUnderTheEnclosingFilter()
    {
        var observation = await RunAsync("count(filter([1, 2], {x}))");
        Assert.Equal("err TypeMismatch", Outcome(observation));
        Assert.StartsWith("TypeMismatch: while evaluating call to count: while evaluating call to filter: "
            + "Type mismatch: filter predicate result must be a Boolean value (true or false), but was numeric value 1 @ ",
            Assert.Single(observation.Errors), StringComparison.Ordinal);

        var mapped = await RunAsync("[1, 2].map{x / 0}.first");
        Assert.Equal("err DivisionByZero", Outcome(mapped));
        Assert.Contains("while evaluating dotCall .map of [1, 2]", mapped.Errors[0], StringComparison.Ordinal);
    }

    // ── 9. Cycles ─────────────────────────────────────────────────────────────────────────────

    [Theory]
    [InlineData("L = [L[0]]\nL")]
    [InlineData("L = [L]\nL")]
    [InlineData("L = [L]\nL.count")]
    [InlineData("L = [1, L]\nL[0]")]
    [InlineData("L = [1, [L]]\nL == L")]
    [InlineData("S = [1].filter{S.count >= x}\nS")]
    [InlineData("M = [1].map{x + M[0]}\nM")]
    [InlineData("M = [M[1] + 1, 2]\nM, M[0]")]
    [InlineData("M = [M[0] + 1, 2]\nM[1], M")]
    public async Task ReentrantDataConstruction_ReachesTheDepthLimit(string source)
    {
        var observation = await SixRouteAgreement.OnEveryRouteAsync(source,
            limits: new EvaluationLimits { MaxDepth = 32 });
        Assert.Equal("err EvaluationDepthExceeded", Outcome(observation));
    }

    // ── 10. Stack safety ──────────────────────────────────────────────────────────────────────

    [Fact]
    public async Task DeepNesting_IsBuiltReadAndComparedWithoutNativeRecursion()
    {
        await Expect("W(x) = [x]\nA = W(1).repeat(4000)\nA.count", "ok 1", "");
        await Expect("W(x) = [x]\nA = W(1).repeat(4000)\nB = W(1).repeat(4000)\nA == B", "ok true", "");
        await Expect("W(x) = [x]\nA = W(1).repeat(4000)\natoms(A)", "ok L[1]", "");
    }

    [Theory]
    [InlineData("Step(xs) = xs.map{x + 1}\nrepeat(Step([0]), 6000).first", "ok 6000")]
    [InlineData("Step(xs) = xs.map{x + 1}\nrepeat(Step([0, 5]), 6000)", "ok L[6000, 6005]")]
    [InlineData("Step(xs) = xs.map{x + 1}\nrepeat(Step([0, 5]), 6000).count", "ok 2")]
    [InlineData("Step(xs) = xs.map{x + 1}.take(2)\nrepeat(Step([0, 5, 9]), 6000).last", "ok 6005")]
    [InlineData("Step(xs) = xs.map{x + 1}\nrepeat(Step([0, 5].filter{x > 1}), 6000)", "ok L[6005]")]
    [InlineData("Step(xs) = xs.map{x + 1}\nrepeat(Step([0, 5]), 6000).filter{x > 6000}.count", "ok 1")]
    [InlineData("Step(xs) = xs.map{x + 1}\nrepeat(Step([1 / 0]), 6000).first", "err DivisionByZero")]
    [InlineData("Step(xs) = xs.map{x + 1}\nrepeat(Step([1 / 0, 2]), 6000).last", "err DivisionByZero")]
    public async Task RepeatedMap_CompletesEachRound(string source, string expected)
        => await Expect(source, expected, "");

    [Fact]
    public async Task RepeatedFilter_CompletesEachRound()
    {
        await Expect("Step(xs) = xs.filter{x >= 0}\nrepeat(Step([0, 1]), 100).count", "ok 2", "");
        await Expect("Step(xs) = xs.filter{x >= 0}.map{x + 1}\nrepeat(Step([0, 1]), 100)", "ok L[100, 101]", "");
    }

    [Theory]
    [InlineData("F(x) = [x].map(F)\nF(1)", "err EvaluationDepthExceeded")]
    [InlineData("F(x) = [repeat(F(x), 1)]\nF(1)", "err EvaluationLoopNestingExceeded")]
    [InlineData("F(x) = [x].map(F)\nF(1) == F(1)", "err EvaluationDepthExceeded")]
    [InlineData("F(x) = [x].map(F)\nF(1).count", "err EvaluationDepthExceeded")]
    [InlineData("F(x) = [x].map(F)\nF(1)[0][0][0].count", "err EvaluationDepthExceeded")]
    [InlineData("Nest(n) = if(n == 0, [7], [Nest(n - 1)])\natoms(Nest(200))", "err EvaluationDepthExceeded")]
    public async Task RecursiveConstruction_IsBounded(string source, string expected)
    {
        var observation = await SixRouteAgreement.OnEveryRouteAsync(source,
            limits: new EvaluationLimits { MaxDepth = 12, MaxLoopNesting = 8 });
        Assert.Equal(expected, Outcome(observation));
    }

    [Fact]
    public async Task FiniteRecursion_CompletesWithSufficientHostStack()
    {
        const string source = "Nest(n) = if(n == 0, [7], [Nest(n - 1)])\natoms(Nest(100))";
        foreach (var route in SixRouteAgreement.Routes)
        {
            var pending = AstStructuralDepthProcessTests.RunOnThreadWithStack(16 * 1024 * 1024,
                () => SixRouteAgreement.ObserveAsync(route, source, limits: new EvaluationLimits { MaxDepth = 512 }));
            Assert.Equal("ok L[7]", Outcome(await pending));
        }
    }

    [Theory]
    [InlineData("Nest(n) = if(n == 0, [7], [Nest(n - 1)])\natoms(Nest(8))", "ok L[7]")]
    [InlineData("W(x) = [x]\natoms(W(5).repeat(4000))", "ok L[5]")]
    [InlineData("Cons(l, n) = [n * 2, l], n + 1\natoms(repeat(Cons([], 0), 3000)).count", "ok 3001")]
    public async Task CompletedTreesRemainTraversable(string source, string expected)
        => await Expect(source, expected, "");

    // ── 11. Limits, cancellation ──────────────────────────────────────────────────────────────

    private static Expr Program(string source)
        => new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);

    [Fact]
    public void Filter_VisitsEveryCandidateBeforeTheExactReservation_ThenStopsTheRun()
    {
        var ctx = Evaluator.EvalCtx.Empty with
        {
            CallStack = [BuiltinRegistry.CreateRuntimePreludeAlgorithm()],
            Budget = EvaluationBudget.Create(new EvaluationLimits { MaxMaterializedItems = 3 }),
        };
        var result = Evaluator.EvalCounted(Program("[1, 2, 3].filter{tick() + x > 0}, tick()"), ctx, []);
        Assert.True(result.IsError);
        Assert.Equal(KatLangErrorCode.MaterializationLimitExceeded, result.Error.Code);
        Assert.Equal(3, ctx.Budget.TickCount);
        Assert.Equal(3, ctx.Budget.MaterializedItems);
    }

    [Fact]
    public void CountingAMap_ChargesItsWork()
    {
        const string mapped = "Slow(x) = x + 1\n[1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map(Slow)";
        var smallest = Enumerable.Range(1, 512).First(steps =>
            Evaluator.Run(Program(mapped + ".count"), new EvaluationLimits { MaxSteps = steps }).IsOk);
        var result = Evaluator.Run(Program(mapped + ".count"), new EvaluationLimits { MaxSteps = smallest - 1 });
        Assert.True(result.IsError);
        Assert.Equal(KatLangErrorCode.EvaluationStepLimitExceeded, result.Error.Code);
    }

    [Fact]
    public async Task Cancellation_DuringConstruction_EndsTheRun()
    {
        using var cancellation = new CancellationTokenSource();
        var operations = HostOperations.Create(
            HostOperation.CreateAsync("stop", async (_, _) =>
            {
                await Task.Yield();
                cancellation.Cancel();
                return new Result.Atom(1);
            }));
        var options = new RunOptions { HostOperations = operations, EvaluationCancellationToken = cancellation.Token };
        var parsed = Parser.Parse("[stop(), 2].map{x + 1}", options);
        Assert.False(parsed.HasErrors, string.Join(Environment.NewLine, parsed.Diagnostics.Select(static d => d.Message)));

        var thrown = await Assert.ThrowsAnyAsync<OperationCanceledException>(
            () => KatLangEngine.RunAsync("[stop(), 2].map{x + 1}", options));
        Assert.Equal(cancellation.Token, thrown.CancellationToken);
    }

    [Theory]
    [InlineData("L, tick()", "S[L[1, 2], 3]", "1,1")]
    [InlineData("(L, tick())", "S[L[1, 2], 3]", "1")]
    [InlineData("L, More()*", "L[1, 2]", "1,0")]
    [InlineData("(L, More()*)", "L[1, 2]", "1")]
    [InlineData("L, L[1]", "S[L[1, 2], 2]", "1,1")]
    [InlineData("a, *r = [0, tick(), tick()]\nr, tick()", "S[L[1, 2], 3]", "1,1")]
    [InlineData("[[tick()], tick()]*", "S[L[1], 2]", "2")]
    public async Task RootRowsFinishInOrderAndKeepTheirPartitions(string rows, string value, string counts)
    {
        var source = "L = [tick(), tick()]\nMore() = if(tick() == 1, [7], [])\n" + rows;
        await Expect(source, "ok " + value, "");
        var run = Assert.IsType<RunResult.Success>(KatLangEngine.Run(source));
        Assert.Equal(counts, string.Join(",", run.OutputRowCounts));
        Assert.Equal(value, SixRouteAgreement.Neutral(run.Value));
    }

    // ── 12. Passive observations ──────────────────────────────────────────────────────────────

    [Fact]
    public void APassiveObservation_ShowsCompletedListsEvenUnderCount()
    {
        var options = new RunOptions { ObservePropertyValues = true };

        var read = Assert.IsType<RunResult.Success>(KatLangEngine.Run("Whole = [1 + 1, 2]\nWhole", options));
        var whole = Assert.Single(read.PropertyObservations!, static o => o.Name == "Whole");
        Assert.Equal(PropertyValueStatus.Available, whole.Status);
        Assert.Equal("L[2, 2]", SixRouteAgreement.Neutral(whole.Value!));

        var counted = Assert.IsType<RunResult.Success>(KatLangEngine.Run("Part = [1 + 1, 3]\nPart.count", options));
        var part = Assert.Single(counted.PropertyObservations!, static o => o.Name == "Part");
        Assert.Equal(PropertyValueStatus.Available, part.Status);
        Assert.Equal("L[2, 3]", SixRouteAgreement.Neutral(part.Value!));
    }

    // ── 13. The C#-only boundaries, paired with Lean ──────────────────────────────────────────
    [Theory]
    [InlineData("P([x, y]) = x, y\nrepeat(P([1 + 0, 2 + 0]), 1)", "ok S[1, 2]")]
    [InlineData("P([x, y]) = x, y\nrepeat(P([1, 2]), 1)", "ok S[1, 2]")]
    [InlineData("Q([x]) = Id(x)\nId(v) = v\nrepeat(Q([1 + 0]), 1)", "ok 1")]
    [InlineData("N([x]) = x\nrepeat(N([[1 + 0]]), 1)", "ok L[1]")]
    [InlineData("Sw([x, y]) = [y, x]\nrepeat(Sw([1 + 0, 2 + 0]), 3)", "ok L[2, 1]")]
    [InlineData("Wh([x, y], n) = [y, x], n - 1, n > 0\nwhile(Wh([1 + 0, 2 + 0], 3))", "ok S[L[2, 1], 0]")]
    [InlineData("Sw([x, y]) = [y, x]\nrepeat(Sw([1 / 0, 2 + 0]), 2).count", "err DivisionByZero")]
    public Task ALoopStateOverLists_HoldsTheirValues(string source, string expected)
        => Expect(source, expected, "");

    [Theory]
    // Literal and map reserve before work, filter after computing its exact result.
    [InlineData("[1, 2, 3].map{x / 0}.count", "err DivisionByZero", 6)]
    [InlineData("[1, 2, 3].filter{x > 1}.count", "ok 2", 5)]
    [InlineData("[1, 2, 3].filter{x > 1}.map{x + 1}.count", "ok 2", 7)]
    [InlineData("[1, 2, 3].filter{x > 1}.map{x + 1}", "ok L[3, 4]", 7)]
    public async Task AReservation_IsTheCardinalityTheLeanModelComputes(string source, string expected, int reserved)
    {
        var admitted = await SixRouteAgreement.OnEveryRouteAsync(source,
            limits: new EvaluationLimits { MaxMaterializedItems = reserved });
        Assert.Equal(expected, Outcome(admitted));
        var refused = await SixRouteAgreement.OnEveryRouteAsync(source,
            limits: new EvaluationLimits { MaxMaterializedItems = reserved - 1 });
        Assert.Equal("err MaterializationLimitExceeded", Outcome(refused));
    }

    // ── 14. Consumers of one pipeline that ask for different things ───────────────────────────
    // Each reader sees the same complete stage results. Distinct markers bracket the readers.

    private const string SharedPipeline =
        "Keep(n) = trace(100 + n) mod 2 == 0\nProject(n) = trace(200 + n)\n"
        + "F = [trace(1), trace(2), trace(3), trace(4), 1 / 0].filter(Keep)\nM = F.map(Project)\nP = M.take(1)\n";

    private const string TotalPipeline =
        "Keep(n) = trace(100 + n) mod 2 == 0\nProject(n) = trace(200 + n)\n"
        + "F = [trace(1), trace(2), trace(3), trace(4)].filter(Keep)\nM = F.map(Project)\nP = M.take(1)\n";

    private const string StageTrace =
        "trace(1),trace(2),trace(3),trace(4),trace(101),trace(102),trace(103),trace(104),trace(202),trace(204)";

    // Four source ticks, four predicate ticks, two mapper ticks, then the readers.
    private const string TickedPipeline =
        "S(k) = 0 * tick() + k\nKeep(n) = tick() > 0 and n mod 2 == 0\nProject(n) = 100 * tick() + n\n"
        + "F = [S(1), S(2), S(3), S(4)].filter(Keep)\nM = F.map(Project)\nP = M.take(1)\n";

    /// <summary>source, expected outcome, expected host-call log.</summary>
    public static TheoryData<string, string, string> SharedPipelineCases() => new()
    {
        { SharedPipeline + "P.count", "err DivisionByZero", "trace(1),trace(2),trace(3),trace(4)" },
        {
            TotalPipeline + "P.count, M[1], P.first, M[0]",
            "ok S[1, 204, 202, 202]",
            StageTrace
        },
        {
            TotalPipeline + "P.count, trace(-1), M[1], trace(-2), P.first, trace(-3), M[0]",
            "ok S[1, -1, 204, -2, 202, -3, 202]",
            StageTrace + ",trace(-1),trace(-2),trace(-3)"
        },
        {
            TotalPipeline + "P.first, trace(-1), P.count, trace(-2), M[1], trace(-3), M[0]",
            "ok S[202, -1, 1, -2, 204, -3, 202]",
            StageTrace + ",trace(-1),trace(-2),trace(-3)"
        },
        {
            TotalPipeline + "A = M\nP.count, trace(-1), A[1], trace(-2), P.first, trace(-3), A[0], M[1]",
            "ok S[1, -1, 204, -2, 202, -3, 202, 204]",
            StageTrace + ",trace(-1),trace(-2),trace(-3)"
        },
        {
            TotalPipeline + "a, b = M.take(2)\nb, trace(-1), M[0], trace(-2), a",
            "ok S[204, -1, 202, -2, 202]",
            StageTrace + ",trace(-1),trace(-2)"
        },
        {
            TotalPipeline + "P.count, trace(-1), M.take(2).filter{x > 0}.count, trace(-2), M[0], M[1]",
            "ok S[1, -1, 2, -2, 202, 204]",
            StageTrace + ",trace(-1),trace(-2)"
        },
        {
            TotalPipeline + "P.count, trace(-1), M[1], trace(-2), F.count",
            "ok S[1, -1, 204, -2, 2]",
            StageTrace + ",trace(-1),trace(-2)"
        },
        {
            TotalPipeline + "P, trace(-1), M[1]",
            "ok S[L[202], -1, 204]",
            StageTrace + ",trace(-1)"
        },
        {
            "Keep(n) = trace(100 + n) mod 2 == 0\nProject(n) = trace(200 + n)\n"
                + "Make() = [trace(1), trace(2), trace(3), trace(4)].filter(Keep).map(Project)\n"
                + "Make().first, trace(-1), Make().first",
            "ok S[202, -1, 202]",
            StageTrace + ",trace(-1)," + StageTrace
        },
        {
            "Keep(n) = trace(100 + n) mod 2 == 0\nProject(n) = trace(200 + n)\n"
                + "Make() = [trace(1), trace(2), trace(3), trace(4)].filter(Keep).map(Project)\n"
                + "X = Make()\nX.first, trace(-1), X.first",
            "ok S[202, -1, 202]",
            StageTrace + ",trace(-1)"
        },
        { "F = [1, 0, 2].filter{1 / trace(x) > 0}\nF.take(1).first, F.first", "err DivisionByZero", "trace(1),trace(0)" },
        { TickedPipeline + "P.count, tick(), M[1], tick(), P.first, tick(), M[0], tick()", "ok S[1, 11, 1004, 12, 902, 13, 902, 14]", "" },
        { TickedPipeline + "P.first, tick(), P.count, tick(), M[1], tick(), M[0], tick()", "ok S[902, 11, 1, 12, 1004, 13, 902, 14]", "" },
        { TickedPipeline + "a, b = M.take(2)\nb, tick(), M[0], tick(), a, tick()", "ok S[1004, 11, 902, 12, 902, 13]", "" },
        {
            "S(k) = 0 * tick() + k\nKeep(n) = tick() > 0 and n mod 2 == 0\nProject(n) = 100 * tick() + n\n"
                + "Make() = [S(1), S(2), S(3), S(4)].filter(Keep).map(Project)\nMake().first, tick(), Make().first, tick()",
            "ok S[902, 11, 2002, 22]",
            ""
        },
    };

    [Theory]
    [MemberData(nameof(SharedPipelineCases))]
    public Task ConsumersOfOnePipeline_ShareItsCompletedResults(string source, string expected, string hostCalls)
        => Expect(source, expected, hostCalls);

    [Fact]
    public async Task TheFirstPredicateFailure_PreservesItsLocation_OnEveryRoute()
    {
        // The run ends at the failing candidate's predicate, on every route with the same code, frames and
        // span (OnEveryRouteAsync compares them): the division the predicate wrote.
        const string source = "F = [1, 0, 2].filter{1 / trace(x) > 0}\nF.take(1).first, F.first, F[1]";
        var observation = await RunAsync(source);
        Assert.Equal("err DivisionByZero", Outcome(observation));
        Assert.Equal(["trace(1)", "trace(0)"], observation.HostCalls);
        var error = Assert.Single(observation.Errors);
        Assert.Contains("while evaluating filter predicate for item 1", error, StringComparison.Ordinal);
        Assert.EndsWith(" @ [1:22, 1:34)", error, StringComparison.Ordinal);
    }

    [Theory]
    // A name inside a list reads its argument cell. After the list reads its
    // VALUE, the parameter's CALLABLE is still found (a zero-parameter callable given an item).
    [InlineData("Seven = 7\nP(f) = [f][0] + [1].map(f).sum\nP(Seven)", "err ArityMismatch")]
    [InlineData("Seven = 7\nP(f) = [f + 1][0] + [1].map(f).sum\nP(Seven)", "err ArityMismatch")]
    // A completed list item has no CALLABLE channel…
    [InlineData("Seven = 7\nP([f]) = [1].map(f).sum\nP([Seven])", "err NotAnAlgorithm")]
    [InlineData("Seven = 7\nP([f]) = f + [1].map(f).sum\nP([Seven])", "err NotAnAlgorithm")]
    // …and no META channel.
    [InlineData("Capture(meta op) = op\nL = [1 + 1]\nL[0] + 0, Capture(L[0])", "err NotAnAlgorithm")]
    // A failed list never publishes a value.
    [InlineData("L = [tick(), 1 / 0, tick() * 10]\nL[2] + L[0], L.count, L[0], tick()", "err DivisionByZero")]
    [InlineData("L = [tick(), 1 / 0]\nL[0], L[1]", "err DivisionByZero")]
    // A nested literal read through a shared outer list.
    [InlineData("Inner = [tick(), tick()]\nOuter = [Inner, [Inner[1] * 10]]\nOuter[1][0], Outer[0], Outer, tick()", "ok S[20, L[1, 2], L[L[1, 2], L[20]], 3]")]
    public async Task ListPositions_KeepTheirChannelsAndOutcomes_OnEveryRoute(string source, string expected)
        => await Expect(source, expected, "");

    // Both original shared-prefix workloads now fail while constructing the source.
    [Theory]
    [InlineData("S(k) = k\nKeep(n) = n mod 2 == 0\nProject(n) = 200 + n\nF = [S(1), S(2), S(3), S(4), 1 / 0].filter(Keep)\nM = F.map(Project)\nP = M.take(1)\nP.count, M.take(2).filter{x > 0}.count, M[0], M[1]")]
    [InlineData("S(k) = k\nKeep(n) = n mod 2 == 0\nProject(n) = 200 + n\nRound(i) = {\n    F = [S(i), S(i + 1), S(i + 2), S(i + 3), 1 / 0].filter(Keep)\n    M = F.map(Project)\n    P = M.take(1)\n    P.count + M.take(2).filter{x > 0}.count\n}\nrange(1, 2000).map(Round).sum")]
    public Task ASharedPrefixCannotHideAFailingSuffix(string source)
        => Expect(source, "err DivisionByZero", "");
}
