using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using static KatLang.Tests.SixRouteAgreement;

namespace KatLang.Tests;

/// <summary>
/// Current behavior behind <c>docs/design/deconstruction-owner-decision-brief-2026-12.md</c>.
/// Ordinary source examples use <see cref="SixRouteAgreement"/>. Repeated failure uses a test
/// receiver so that two demands can be observed independently within one run.
/// </summary>
public sealed class DeconstructionOwnerDecisionTests
{
    /// <summary>
    /// <paramref name="source"/> on every route: <c>ok value</c>, or <c>err Code @ span</c> for its one
    /// error, and the host-call log in order.
    /// </summary>
    private static async Task Expect(string source, string expected, params string[] hostCalls)
    {
        var observation = await OnEveryRouteAsync(source);
        var observed = observation.Kind switch
        {
            "ok" => "ok " + observation.Value,
            "err" => "err " + Head(Assert.Single(observation.Errors)),
            _ => observation.ToString(),
        };
        Assert.True(expected == observed, $"expected {expected}, observed {observed}\nsource:\n{source}");
        Assert.Equal(hostCalls, observation.HostCalls);
    }

    // `Code: message @ span` as `Code @ span`.
    private static string Head(string error)
        => error[..error.IndexOf(':', StringComparison.Ordinal)] + error[error.LastIndexOf(" @ ", StringComparison.Ordinal)..];

    private const string ViewPrelude = "Capture(meta op) = op\nPack(*items) = 0\n";

    // ── Question 1: what L2 (and L3) would change ───────────────────────────

    [Theory]
    // The first read of the target demands its slice before the observer runs.
    [InlineData("a, *r = [1, 1 / 0, 5]\nr[1]", "err DivisionByZero @ [1:13, 1:18)")]
    [InlineData("a, *r = [1, 1 / 0, 5]\ncount(r)", "err DivisionByZero @ [1:13, 1:18)")]
    [InlineData("a, *r = [1, 1 / 0, 5]\nlast(r)", "err DivisionByZero @ [1:13, 1:18)")]
    [InlineData("a, *r = [1, 1 / 0, 5]\ntake(r, 0)", "err DivisionByZero @ [1:13, 1:18)")]
    [InlineData("a, *r = [1, 1 / 0]\ncount(r)", "err DivisionByZero @ [1:13, 1:18)")]
    // A stored list, a middle and a lone collector, a read through a property, a list pattern opening the target.
    [InlineData("L = [1, 1 / 0, 5]\na, *r = L\nr[1]", "err DivisionByZero @ [1:9, 1:14)")]
    [InlineData("a, *m, z = [1, 1 / 0, 5, 6]\nm[1], z", "err DivisionByZero @ [1:16, 1:21)")]
    [InlineData("*all = [1, 1 / 0, 5]\nall[2]", "err DivisionByZero @ [1:12, 1:17)")]
    [InlineData("a, *r = [1, 1 / 0, 5]\nS = r\nS[1]", "err DivisionByZero @ [1:13, 1:18)")]
    [InlineData("a, *r = [1, 1 / 0, 5]\nSecond([x, y]) = y\nSecond(r)", "err DivisionByZero @ [1:13, 1:18)")]
    public Task ADeconstructedListsCollectingTarget_DemandsItsWholeSliceBeforeTheObserver(string source, string expected)
        => Expect(source, expected);

    [Fact]
    public async Task ADeconstructedListsCollectingTarget_RunsEveryCollectedEffect_OnceAndInWrittenOrder()
    {
        const string list = "a, *r = [trace(1), trace(2), trace(3)]\n";
        await Expect(list + "r[1]", "ok 3", "trace(2)", "trace(3)");
        await Expect(list + "count(r)", "ok 2", "trace(2)", "trace(3)");
        await Expect(list + "r[1], r[1], r", "ok S[3, 3, L[2, 3]]", "trace(2)", "trace(3)");
        // The order is visible in values too: the slice's ticks run before the row's own.
        await Expect("a, *r = [tick(), tick(), tick()]\nr[1], tick()", "ok S[2, 3]");
        await Expect("a, *r = [0, tick(), tick()]\nr, tick()", "ok S[L[1, 2], 3]");
    }

    [Fact]
    public Task ReturningTheCollectedList_ReportsItsFailureBeforeTheNextRow()
        => Expect("a, *r = [0, 1 / 0, 4]\nr\n[7][2]", "err DivisionByZero @ [1:13, 1:18)");

    // ── Question 1: what only L3 would change ───────────────────────────────

    [Theory]
    // Returning the collector or matching a list pattern against it requires its value.
    [InlineData("T([h, *rest]) = rest\nT([1, 1 / 0, 5])[1]", "err DivisionByZero @ [2:7, 2:12)")]
    [InlineData("T([h, *rest]) = rest\ncount(T([1, 1 / 0, 5]))", "err DivisionByZero @ [2:13, 2:18)")]
    [InlineData("First([h, *t]) = h\nSecond([h, *t]) = First(t)\nSecond([1, 2, 1 / 0])", "err DivisionByZero @ [3:15, 3:20)")]
    public Task ReturningOrMatchingAListPatternCollector_DemandsItsWholeSlice(string source, string expected)
        => Expect(source, expected);

    [Fact]
    public async Task ReturningOrMatchingAListPatternCollector_RunsEveryCollectedEffect()
    {
        await Expect("T([h, *rest]) = rest\nT([trace(1), trace(2), trace(3)])[1]", "ok 3", "trace(2)", "trace(3)");
        await Expect("First([h, *t]) = h\nSecond([h, *t]) = First(t)\nSecond([trace(1), trace(2), trace(3)])", "ok 2", "trace(2)", "trace(3)");
    }

    // ── Question 1: binding, spread and value boundaries ───────────────────

    [Theory]
    // Binding demands the list and its cardinality, never a position: fixed targets stay suspended.
    [InlineData("a, *r = [1, 1 / 0, 5]\na", "ok 1")]
    [InlineData("a, *r = [1, 1 / 0, 5]\n7", "ok 7")]
    [InlineData("a, *r = [tick(), tick(), tick()]\na, tick()", "ok S[1, 2]")]
    // A failing position is a failure wherever it is read, and a whole read reads every position.
    [InlineData("a, *r = [1, 1 / 0, 5]\nr[0]", "err DivisionByZero @ [1:13, 1:18)")]
    [InlineData("a, *r = [1, 1 / 0, 5]\nr", "err DivisionByZero @ [1:13, 1:18)")]
    [InlineData("a, *r = [1, 1 / 0, 5]\nCount(*xs) = count(xs)\nCount(r*)", "err DivisionByZero @ [1:13, 1:18)")]
    // Empty and singleton slices; the list itself keeps its own positions.
    [InlineData("a, *r = [1]\nr, count(r)", "ok S[L[], 0]")]
    [InlineData("a, *r = [1 / 0]\nr, count(r)", "ok S[L[], 0]")]
    [InlineData("a, *r = [1, 2]\nr, count(r)", "ok S[L[2], 1]")]
    [InlineData("L = [1, 1 / 0, 5]\na, *r = L\nL[2], count(L)", "ok S[5, 3]")]
    [InlineData("a, *r = [1, 2, 3, 4].filter{x > 1}\nr[0], count(r)", "ok S[3, 2]")]
    // Forcing a slice is one level deep: a nested list keeps its own positions.
    [InlineData("a, *r = [1, [2, 1 / 0], 3]\nr[1]", "ok 3")]
    [InlineData("a, *r = [1, [2, 1 / 0], 3]\nr[0][0], count(r[0])", "ok S[2, 2]")]
    [InlineData("a, *r = [1, [2, 1 / 0], 3]\nr[0][1]", "err DivisionByZero @ [1:17, 1:22)")]
    // A sequence right-hand side is one value evaluated whole when a target is read.
    [InlineData("a, *r = 1, 1 / 0, 5\na", "err DivisionByZero @ [1:12, 1:17)")]
    [InlineData("a, *r = 1, 1 / 0, 5\n7", "ok 7")]
    public Task ADeconstructedList_BindingAndWholeReads(string source, string expected)
        => Expect(source, expected);

    [Theory]
    // Inside its body a list pattern's collector is a retained slice: these observers read only what they need,
    // through a property or a fixed parameter too, and a spread transfers its cells.
    [InlineData("F([h, *rest]) = rest[1]\nF([1, 1 / 0, 5])", "ok 5")]
    [InlineData("F([h, *rest]) = count(rest)\nF([1, 1 / 0, 5])", "ok 2")]
    [InlineData("F([h, *rest]) = last(rest)\nF([1, 1 / 0, 5])", "ok 5")]
    [InlineData("F([h, *rest]) = take(rest, 0)\nF([1, 1 / 0, 5])", "ok L[]")]
    [InlineData("G([h, *rest]) = {\n  S = rest\n  S[1]\n}\nG([1, 1 / 0, 5])", "ok 5")]
    [InlineData("Pick(xs) = xs[1]\nF([h, *rest]) = Pick(rest)\nF([1, 1 / 0, 5])", "ok 5")]
    [InlineData("Count(*xs) = count(xs)\nF([h, *rest]) = Count(rest*)\nF([1, 1 / 0, 5])", "ok 2")]
    [InlineData("F([h, *rest]) = rest[1], tick()\nF([tick(), tick(), tick()])", "ok S[1, 2]")]
    [InlineData("F([h, *rest]) = rest\nF([1, 1 / 0, 5])", "err DivisionByZero @ [2:7, 2:12)")]
    [InlineData("F([h, *rest]) = rest, count(rest)\nF([1 / 0])", "ok S[L[], 0]")]
    [InlineData("F([h, *rest]) = rest\nF([1, 2])", "ok L[2]")]
    [InlineData("F([h, *rest]) = rest[0][0], count(rest[0]), rest[1]\nF([1, [2, 1 / 0], 3])", "ok S[2, 2, 3]")]
    // Plain names stay suspended. A literal, nested field or repeated value must be inspected to match.
    [InlineData("F([h, *rest]) = 7\nF([1 / 0, 1 / 0])", "ok 7")]
    [InlineData("F([0, *rest]) = 7\nF([1 / 0, 2])", "err DivisionByZero @ [2:4, 2:9)")]
    [InlineData("F([h, [x], *rest]) = 7\nF([1, 1 / 0, 5])", "err DivisionByZero @ [2:7, 2:12)")]
    [InlineData("F([x, x, *rest]) = 7\nF([1, 1 / 0, 5])", "err DivisionByZero @ [2:7, 2:12)")]
    [InlineData("F([0, *rest]) = 'zero'\nF(other) = 'other'\nF([1, 1 / 0])", "ok 'other'")]
    // A sequence argument is one value evaluated whole when the pattern demands it.
    [InlineData("G((h, *rest)) = rest[1]\nG((1, 1 / 0, 5))", "err DivisionByZero @ [2:7, 2:12)")]
    [InlineData("G((h, *rest)) = 7\nG((1, 1 / 0, 5))", "err DivisionByZero @ [2:7, 2:12)")]
    // A collecting parameter of a call behaves as a list pattern's collector does.
    [InlineData("F(h, *rest) = rest[1]\nF(1, 1 / 0, 5)", "ok 5")]
    [InlineData("F(h, *rest) = count(rest)\nF(1, 1 / 0, 5)", "ok 2")]
    [InlineData("F(h, *rest) = rest\nF(1, 1 / 0, 5)[1]", "err DivisionByZero @ [2:6, 2:11)")]
    public Task AListPatternsCollector_InsideItsBody(string source, string expected)
        => Expect(source, expected);

    [Theory]
    // The comparison point (issue #207): a deconstructed view's collecting target is a list of its positions.
    [InlineData("R = Capture(Pack(1, 1 / 0, 5))\na, *r = R.Arguments\nr[1]", "ok 5")]
    [InlineData("R = Capture(Pack(1, 1 / 0, 5))\na, *r = R.Arguments\ncount(r)", "ok 2")]
    [InlineData("R = Capture(Pack(1, 1 / 0, 5))\na, *r = R.Arguments\nS = r\nS[1]", "ok 5")]
    [InlineData("R = Capture(Pack(1, 1 / 0, 5))\na, *r = R.Arguments\nr", "err DivisionByZero @ [3:21, 3:26)")]
    [InlineData("R = Capture(Pack(1, 1 / 0, 5))\na, *r = R.Arguments\nCount(*xs) = count(xs)\nCount(r*)", "err DivisionByZero @ [3:21, 3:26)")]
    [InlineData("R = Capture(Pack(tick(), tick(), tick()))\na, *r = R.Arguments\nr[1], tick()", "ok S[1, 2]")]
    [InlineData("R = Capture(Pack(1, [2, 1 / 0], 3))\na, *r = R.Arguments\nr[1], r[0][0], count(r[0])", "ok S[3, 2, 2]")]
    public Task ADeconstructedViewsCollectingTarget(string body, string expected)
        => Expect(ViewPrelude + body, expected);

    [Fact]
    public async Task ADeconstructedViewsCollectingTarget_RunsOnlyTheSelectedEffect()
        => await Expect(ViewPrelude + "R = Capture(Pack(trace(1), trace(2), trace(3)))\na, *r = R.Arguments\nr[1]", "ok 3", "trace(3)");

    /// <summary>
    /// A failing position demanded twice in ONE live run (ordinary evaluation stops at the first failure, so
    /// the internal receiver <c>ObserveTwice</c> demands both of its supplied cells in order): the failing
    /// computation runs once, and both demands report its memoized <c>DivisionByZero</c> with the same blame,
    /// the position written in the list or the captured call. Under the current rule a deconstructed list's
    /// good position <c>r[1]</c> fails too, because reading <c>r</c> forces the slice; L2 and L3 make that row
    /// <c>ok 5</c> twice, with no execution.
    /// </summary>
    [Theory]
    [InlineData("L = [1, Mark(1) / 0, 5]\na, *r = L\nObserveTwice(r[0], L[1])", "err", "err", 1, 9)]
    [InlineData("L = [1, Mark(1) / 0, 5]\na, *r = L\nObserveTwice(L[1], r[0])", "err", "err", 1, 9)]
    [InlineData("L = [1, Mark(1) / 0, 5]\na, *r = L\nObserveTwice(r[1], r[1])", "err", "err", 1, 9)]
    [InlineData("L = [1, Mark(1) / 0, 5]\nF([h, *rest]) = ObserveTwice(rest[0], L[1])\nF(L)", "err", "err", 1, 9)]
    [InlineData("L = [1, Mark(1) / 0, 5]\nF([h, *rest]) = ObserveTwice(rest[1], rest[0])\nF(L)", "ok 5", "err", 1, 9)]
    [InlineData(ViewPrelude + "R = Capture(Pack(1, Mark(1) / 0, 5))\na, *r = R.Arguments\nObserveTwice(r[0], R.Arguments[1])", "err", "err", 3, 21)]
    [InlineData(ViewPrelude + "R = Capture(Pack(1, Mark(1) / 0, 5))\na, *r = R.Arguments\nObserveTwice(r[1], r[0])", "ok 5", "err", 3, 21)]
    public async Task ARepeatedDemandOfAFailingPosition_RunsItOnce_AndReportsOneBlame(
        string source, string first, string second, int line, int column)
    {
        foreach (var route in new[] { Route.EngineSync, Route.Generic, Route.Optimized, Route.ForcedTwin })
        {
            var executions = 0;
            var operations = HostOperations.Create(
                HostOperation.Create("Mark", (args, _) => { executions++; return args[0]; }, "x"),
                HostOperation.Create("ObserveTwice", (_, _) => throw new InvalidOperationException("Missing test receiver"), "first", "second"));
            void Read(NeedCell? supplied, string expected)
            {
                var cell = Assert.IsType<NeedCell>(supplied);
                var result = route == Route.ForcedTwin ? cell.DemandAsync().AsTask().GetAwaiter().GetResult() : cell.Demand();
                if (expected != "err")
                {
                    Assert.True(result.IsOk);
                    Assert.Equal(expected, "ok " + Neutral(result.Value.Value));
                    Assert.Equal(0, executions);
                    return;
                }
                Assert.True(result.IsError);
                var error = KatLangError.FromEvalError(result.Error);
                Assert.Equal(KatLangErrorCode.DivisionByZero, error.Code);
                Assert.Equal(new SourceSpan(new(line, column), new(line, column + "Mark(1) / 0".Length)), error.Span);
                Assert.Equal(1, executions);
            }
            using var active = InvocationPlanTestSeam.Activate(new InvocationPlanTestSeam(
                new Dictionary<string, Func<IReadOnlyList<NeedCell?>, Result>>
                {
                    ["ObserveTwice"] = cells =>
                    {
                        Assert.Equal(0, executions);
                        Read(cells[0], first);
                        Read(cells[1], second);
                        return new Result.Atom(42);
                    },
                }));
            var options = new RunOptions { HostOperations = operations };
            if (route == Route.EngineSync)
            {
                var run = Assert.IsType<RunResult.Success>(KatLangEngine.Run(source, options));
                Assert.Equal(new Result.Atom(42), run.Value);
            }
            else
            {
                var parsed = await SourceProvenance.ParseValidAsync(source, options);
                var program = new Expr.AlgorithmExpr(parsed.Root);
                var (result, _) = route == Route.ForcedTwin
                    ? await Evaluator.RunCountedObservedAsync(program, zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache(),
                        hostOperations: operations)
                    : Evaluator.RunCountedObserved(program, enableOptimizations: route == Route.Optimized, hostOperations: operations);
                Assert.True(result.IsOk);
                Assert.Equal(new Result.Atom(42), result.Value.Value);
            }
            Assert.Equal(1, executions);
        }
    }

    // ── Question 2: what R-B and R-C would change ───────────────────────────

    [Theory]
    // No output row requires `x`: the whole root is reported before any row, at the right-hand side that requires it.
    // R-B runs the rows first (the trace happens, an earlier failing row wins); R-C returns the rows' value.
    [InlineData("a, b = x\ntrace(1)", "err UnresolvedImplicitParams @ [1:8, 1:9)")]
    [InlineData("left, right = x\n1 / 0", "err UnresolvedImplicitParams @ [1:15, 1:16)")]
    [InlineData("a, b = x\nP = a + 1\ntrace(1)", "err UnresolvedImplicitParams @ [1:8, 1:9)")]
    [InlineData("a, b = x\nc, d = y\ntrace(1)", "err UnresolvedImplicitParams @ [1:8, 1:9)")]
    [InlineData("a, b = x / 0\ntrace(1)", "err UnresolvedImplicitParams @ [1:8, 1:13)")]
    [InlineData("a, b = x\n7", "err UnresolvedImplicitParams @ [1:8, 1:9)")]
    public Task AnInputOnlyAnUnusedDeconstructionReads_IsReportedBeforeAnyRow(string source, string expected)
        => Expect(source, expected);

    [Fact]
    public async Task TheWholeRootReport_NamesEveryRootInput()
    {
        var observation = await OnEveryRouteAsync("a, b = x\nc, d = y\ntrace(1)");
        Assert.Contains("Identifiers 'x' and 'y'", Assert.Single(observation.Errors), StringComparison.Ordinal);
    }

    // ── Question 2: what no option changes ──────────────────────────────────

    [Theory]
    // The demanded-target controls: a row that reads a target (directly or through a declaration) requires `x`.
    [InlineData("a, b = x\ntrace(1)\na", "err UnresolvedImplicitParams @ [3:1, 3:2)", "trace(1)")]
    [InlineData("left, right = x\nleft\n1 / 0", "err UnresolvedImplicitParams @ [2:1, 2:5)")]
    [InlineData("left, right = x\n1 / 0\nleft", "err DivisionByZero @ [2:1, 2:6)")]
    [InlineData("a, b = x\nP = a + 1\ntrace(1)\nP", "err UnresolvedImplicitParams @ [4:1, 4:2)", "trace(1)")]
    // Another row that requires another input stops the run there; the deconstruction's input is never named.
    [InlineData("a, b = x\ntrace(1)\ny + 1", "err UnresolvedImplicitParams @ [3:1, 3:6)", "trace(1)")]
    // An unused PROPERTY's unknown name is that property's own parameter, so nothing is reported.
    [InlineData("A = x + 1\ntrace(1)", "ok 1", "trace(1)")]
    public Task TheControls(string source, string expected, params string[] hostCalls)
        => Expect(source, expected, hostCalls);

    [Fact]
    public async Task WhenAnotherRowRequiresAnInput_OnlyThatRowsInputIsNamed()
    {
        var observation = await OnEveryRouteAsync("a, b = x\ntrace(1)\ny + 1");
        var error = Assert.Single(observation.Errors);
        Assert.Contains("Identifier 'y'", error, StringComparison.Ordinal);
        Assert.DoesNotContain("'x'", error, StringComparison.Ordinal);
    }
}
