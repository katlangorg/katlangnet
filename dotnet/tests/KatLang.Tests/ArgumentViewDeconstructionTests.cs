using KatLang.Evaluation;
using KatLang.Evaluation.Caching;

namespace KatLang.Tests;

/// <summary>
/// ASSIGNMENT DECONSTRUCTION UNPACKS AN ARGUMENT VIEW LAZILY (issue #207, Constitution Q-84; VAR-05,
/// CR-12). When the captured right-hand side is a view <c>R.Arguments</c>, the unpacking receiver binds
/// its targets to the view's effective argument positions, in index order, by the ordinary allocation
/// of a deconstruction: fixed targets from the front and the back, the collecting target the exact
/// slice between them as a list. Nothing is prepared until a target is read; the cardinality comes
/// from the plan's one sticky supply before any argument VALUE; a target reads its position's own
/// cell, shared with the view. A collecting target completes its allocated slice on first demand.
///
/// <para>Every source program parses cleanly and runs through the public engine, and
/// <see cref="Observe"/> additionally requires the synchronous generic and optimized evaluator routes
/// and the forced async twin to give the SAME outcome and the SAME host effects. Host operations count
/// effects: <c>trace(x)</c> returns <c>x</c> and counts, <c>pair()</c> returns <c>(1, 2)</c> and
/// counts. Laziness is observed through those counts, never through final values alone.
/// Lean: <c>EvalBody.bindUserHead</c> / <c>viewTargetValues</c>,
/// <c>KatLangArityLaws/ArgumentViewUnpacking.lean</c> (laws) and <c>ArgumentViewUnpackingGuards.lean</c>
/// (the same programs, executable); the canonical cases are
/// <c>conformance/features/argument-view-deconstruction.json</c>.</para>
/// </summary>
public class ArgumentViewDeconstructionTests
{
    private sealed class Effects
    {
        public int Traces;
        public int Pairs;

        public override string ToString() => $"traces={Traces} pairs={Pairs}";
    }

    private static HostOperations Operations(Effects effects) => HostOperations.Create(
        HostOperation.Create("trace", (args, _) => { effects.Traces++; return args[0]; }, "x"),
        HostOperation.Create("pair", (_, _) =>
        {
            effects.Pairs++;
            return new Result.SequenceValue([new Result.Atom(1), new Result.Atom(2)]);
        }));

    private static string Describe(EvalError error)
    {
        var projected = KatLangError.FromEvalError(error);
        return $"err {projected.Code}: {Innermost(error)}";
    }

    private static string Innermost(EvalError error)
    {
        while (error is EvalError.WithContext context)
            error = context.Inner;
        return error switch
        {
            EvalError.TypeMismatch mismatch => mismatch.Message,
            EvalError.IllegalInEval illegal => illegal.Reason,
            EvalError.NotAnAlgorithm notAnAlgorithm => notAnAlgorithm.Description,
            EvalError.ArityMismatch arity => $"{arity.Expected}/{arity.Actual}",
            _ => error.GetType().Name,
        };
    }

    private static Expr Program(string source, HostOperations operations)
    {
        var parsed = Parser.Parse(source, new RunOptions { HostOperations = operations });
        Assert.False(parsed.HasErrors, string.Join(Environment.NewLine, parsed.Diagnostics.Select(static d => d.Message)));
        return new Expr.AlgorithmExpr(parsed.Root);
    }

    private static string Engine(string source, Effects effects)
    {
        var run = KatLangEngine.Run(source, new RunOptions { HostOperations = Operations(effects) });
        return run switch
        {
            RunResult.Success success => "ok " + SemanticExplorerHarness.Neutral(success.Value),
            RunResult.EvalFailure failure => failure.Errors[0].Source is { } source1
                ? Describe(source1)
                : $"err {failure.Errors[0].Code}: {failure.Errors[0].Message}",
            RunResult.ParseFailure parse => $"parse {parse.Errors[0].Code}: {parse.Errors[0].Message}",
            _ => run.GetType().Name,
        };
    }

    private static string Direct(string source, Effects effects, bool optimized)
    {
        var operations = Operations(effects);
        var (result, _) = Evaluator.RunCountedObserved(Program(source, operations), enableOptimizations: optimized,
            hostOperations: operations);
        return result.IsOk ? "ok " + SemanticExplorerHarness.Neutral(result.Value.Value) : Describe(result.Error);
    }

    private static string AsyncTwin(string source, Effects effects)
    {
        var operations = Operations(effects);
        var (result, _) = Evaluator.RunCountedObservedAsync(Program(source, operations),
            zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache(),
            hostOperations: operations).AsTask().GetAwaiter().GetResult();
        return result.IsOk ? "ok " + SemanticExplorerHarness.Neutral(result.Value.Value) : Describe(result.Error);
    }

    /// <summary>
    /// The observation of <paramref name="source"/> on the public engine, after requiring the generic and
    /// optimized evaluator routes and the async twin to agree with it — outcome and host effects.
    /// </summary>
    private static (string Outcome, Effects Effects) Observe(string source)
    {
        var engineEffects = new Effects();
        var engine = Engine(source, engineEffects);
        foreach (var (route, run) in new (string, Func<Effects, string>)[]
        {
            ("generic", effects => Direct(source, effects, optimized: false)),
            ("optimized", effects => Direct(source, effects, optimized: true)),
            ("async twin", effects => AsyncTwin(source, effects)),
        })
        {
            var effects = new Effects();
            var outcome = run(effects);
            Assert.True(engine == outcome, $"{route}: {outcome} vs engine {engine}");
            Assert.Equal(engineEffects.ToString(), effects.ToString());
        }

        return (engine, engineEffects);
    }

    private const string Prelude = """
        Add(x, y) = x + y
        Mul(x, y) = x * y
        Inc(z) = z + 1
        Pack(*items) = 0
        Three(a, b, c) = 0
        Zero() = 7
        Capture(meta operation) = operation
        """;

    private static string Run(string body) => Observe(Prelude + "\n" + body).Outcome;

    private static (string Outcome, Effects Effects) Watch(string body) => Observe(Prelude + "\n" + body);

    private static (string Outcome, int Traces) Traces(string body)
    {
        var (outcome, effects) = Watch(body);
        return (outcome, effects.Traces);
    }

    private static (string Outcome, int Pairs) Pairs(string body)
    {
        var (outcome, effects) = Watch(body);
        return (outcome, effects.Pairs);
    }

    private static KatLangError Failure(string source)
    {
        var failure = Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(source));
        return Assert.Single(failure.Errors);
    }

    // ── The issue's example ─────────────────────────────────────────────────

    private const string IssueProgram = """
        Capture(meta op) = op
        F(a, b) = 0
        R = Capture(F(10, 1 / 0))

        V = R.Arguments
        firstArg, *others = V

        """;

    [Fact]
    public void TheIssueExample_BindsTheFirstArgument_AndLeavesTheFailingOneSuspended()
        => Assert.Equal("ok 10", Observe(IssueProgram + "firstArg").Outcome);

    [Fact]
    public void TheIssueExample_WithTheCollectedPositionSelected_IsThatArgumentsOwnFailure()
    {
        Assert.Equal("err DivisionByZero: DivByZero", Observe(IssueProgram + "others[0]").Outcome);
        // The same failure, with the same blame, as selecting the view's position: the argument
        // `1 / 0` written in the captured call (row 3).
        var collected = Failure(IssueProgram + "others[0]");
        var selected = Failure(IssueProgram + "V[1]");
        Assert.Equal(KatLangErrorCode.DivisionByZero, collected.Code);
        Assert.Equal(selected.Code, collected.Code);
        Assert.NotNull(collected.Span);
        Assert.Equal(selected.Span, collected.Span);
        Assert.Equal(3, collected.Span!.Value.Start.Line);
        Assert.Equal(19, collected.Span.Value.Start.Column);
    }

    [Fact]
    public void TheIssueExample_KeepsTheViewsOwnOperations()
    {
        Assert.Equal("ok S[2, 10]", Observe(IssueProgram + "count(V), V[0]").Outcome);
        Assert.Equal("err DivisionByZero: DivByZero", Observe(IssueProgram + "count(others)").Outcome);
    }

    // ── Allocation: fixed targets from both ends, the collector the exact middle ──

    [Theory]
    // Fixed targets, a direct and a stored view.
    [InlineData("R = Capture(Add(10, 20))\na, b = R.Arguments\na, b", "ok S[10, 20]")]
    [InlineData("R = Capture(Add(10, 20))\nV = R.Arguments\na, b = V\nb, a", "ok S[20, 10]")]
    // A lone collector lists every position; an empty view gives the empty list.
    [InlineData("R = Capture(Add(10, 20))\n*all = R.Arguments\nall, count(all)", "ok S[L[10, 20], 2]")]
    [InlineData("R = Capture(Zero())\n*all = R.Arguments\nall, count(all)", "ok S[L[], 0]")]
    [InlineData("R = Capture(Add(7, 8))\na, *rest = R.Arguments\na, rest", "ok S[7, L[8]]")]
    [InlineData("R = Capture(Pack(7))\na, *rest = R.Arguments\na, rest", "ok S[7, L[]]")]
    // Prefix, collector and suffix.
    [InlineData("R = Capture(Pack(1, 2, 3, 4, 5, 6))\na, b, *m, y, z = R.Arguments\na, b, m, y, z", "ok S[1, 2, L[3, 4], 5, 6]")]
    [InlineData("R = Capture(Pack(1, 2, 3, 4, 5))\na, b, *m, y, z = R.Arguments\na, b, m, y, z", "ok S[1, 2, L[3], 4, 5]")]
    [InlineData("R = Capture(Pack(1, 2, 3, 4))\na, b, *m, y, z = R.Arguments\na, b, m, y, z", "ok S[1, 2, L[], 3, 4]")]
    [InlineData("R = Capture(Pack(1, 2, 3))\n*init, z = R.Arguments\ninit, z", "ok S[L[1, 2], 3]")]
    // The EFFECTIVE supply: an explicit spread's items, an extension's receiver, a member call's arguments.
    [InlineData("R = Capture(Pack(1, (2, 3)*, 4))\na, *m, z = R.Arguments\na, m, z", "ok S[1, L[2, 3], 4]")]
    [InlineData("E = Capture(5.Add(1))\nx, y = E.Arguments\nx, y", "ok S[5, 1]")]
    [InlineData("Box = { public G(x) = x * 2 }\nM = Capture(Box.G(2))\n*all = M.Arguments\nall", "ok L[2]")]
    public void TargetsBindTheViewsPositions_ByTheOrdinaryAllocation(string body, string expected)
        => Assert.Equal(expected, Run(body));

    [Theory]
    // A sequence or list written as ONE argument is one position.
    [InlineData("R = Capture(Pack(1, (2, 3), [4, 5], 6))\na, b, *rest = R.Arguments\na, b, rest", "ok S[1, S[2, 3], L[L[4, 5], 6]]")]
    [InlineData("R = Capture(Pack((1, 2)))\n*all = R.Arguments\nall", "ok L[S[1, 2]]")]
    [InlineData("R = Capture(Pack([1, 2]))\n*all = R.Arguments\nall", "ok L[L[1, 2]]")]
    [InlineData("R = Capture(Pack((1, 2)))\na, b = R.Arguments\na", "err ArityMismatch: 2/1")]
    // Selecting the position first hands deconstruction an ordinary value to open.
    [InlineData("R = Capture(Pack((1, 2)))\npair = R.Arguments[0]\na, b = pair\na, b", "ok S[1, 2]")]
    public void AStructuredArgument_IsOnePosition_AndIsNeverOpened(string body, string expected)
        => Assert.Equal(expected, Run(body));

    // ── Call-by-need ────────────────────────────────────────────────────────

    [Fact]
    public void AnUnusedDeconstruction_LeavesTheSupplyUnprepared()
    {
        // The captured call's explicit spread would run `pair()` during preparation.
        Assert.Equal(("ok 7", 0), Pairs("R = Capture(Add(pair()*))\na, b = R.Arguments\n7"));
        // A plain definition of the view prepares nothing either.
        Assert.Equal(("ok true", 0), Pairs("R = Capture(Add(pair()*))\nsaved = R.Arguments\nsaved == saved"));
    }

    [Fact]
    public void ReadingATarget_PreparesTheSharedSupplyOnce_ForEveryObserver()
    {
        Assert.Equal(("ok S[1, 2]", 1), Pairs("R = Capture(Add(pair()*))\na, b = R.Arguments\na, b"));
        Assert.Equal(("ok S[1, 2, 2, 3, 3]", 1),
            Pairs("R = Capture(Add(pair()*))\na, b = R.Arguments\na, b, count(R.Arguments), R.Invoke(), Add(R.Arguments*)"));
        // Whoever comes first prepares; the deconstruction then reads the record.
        Assert.Equal(("ok S[2, 1]", 1), Pairs("R = Capture(Add(pair()*))\na, b = R.Arguments\ncount(R.Arguments), a"));
    }

    [Fact]
    public void AFixedTarget_DemandsOnlyItsOwnArgument_Once_SharedWithTheView()
    {
        const string capture = "R = Capture(Three(trace(10), trace(20), trace(30)))\nV = R.Arguments\na, b, c = V\n";
        Assert.Equal(("ok 20", 1), Traces(capture + "b"));
        Assert.Equal(("ok S[20, 20, 20]", 1), Traces(capture + "b, V[1], b"));
        Assert.Equal(("ok S[20, 20]", 1), Traces(capture + "V[1], b"));
        Assert.Equal(("ok S[10, 30]", 2), Traces(capture + "a, c"));
        Assert.Equal(("ok 7", 0), Traces(capture + "7"));
    }

    [Fact]
    public void Unpacking_NeverInvokesTheCapturedTarget()
    {
        Assert.Equal(("ok S[1, 2]", 0), Traces("Loud(a, b) = trace(99)\nR = Capture(Loud(1, 2))\na, b = R.Arguments\na, b"));
        // The original VALUE and an explicit invocation still run it, over the same arguments.
        Assert.Equal(("ok S[10, 10, 10]", 1),
            Traces("Keep(a, b) = a\nR = Capture(Keep(trace(10), 2))\na, b = R.Arguments\na, R.Invoke(), R.Invoke()"));
    }

    [Fact]
    public void TheCollectingTarget_CompletesItsSliceOnFirstDemand()
    {
        const string capture = "R = Capture(Three(trace(10), trace(20), trace(30)))\nV = R.Arguments\nhead, *others = V\n";
        Assert.Equal(("ok 2", 2), Traces(capture + "count(others)"));
        Assert.Equal(("ok 10", 1), Traces(capture + "head"));
        Assert.Equal(("ok S[30, 20, 30]", 2), Traces(capture + "V[2], others[0], others[1]"));
        Assert.Equal(("ok 30", 2), Traces(capture + "others[1]"));
        Assert.Equal(("ok S[30, 30, 30]", 2), Traces(capture + "others[1], V[2], others[1]"));
        Assert.Equal(("ok 20", 2), Traces(capture + "first(others)"));
        // A whole read reads every collected position, and nothing twice.
        Assert.Equal(("ok L[20, 30]", 2), Traces(capture + "others"));
        Assert.Equal(("ok S[30, L[20, 30], 20]", 2), Traces(capture + "others[1], others, V[1]"));
        Assert.Equal(("ok 50", 2), Traces(capture + "others.sum"));
    }

    [Fact]
    public void AnyCollectedListObservation_ReportsTheFirstFailure()
    {
        const string capture = "R = Capture(Three(10, 1 / 0, 30))\nhead, *others = R.Arguments\n";
        Assert.Equal("ok 10", Run(capture + "head"));
        Assert.Equal("err DivisionByZero: DivByZero", Run(capture + "others[1], count(others), head"));
        Assert.Equal("err DivisionByZero: DivByZero", Run(capture + "last(others)"));
        Assert.Equal("err DivisionByZero: DivByZero", Run(capture + "others[0]"));
        Assert.Equal("err DivisionByZero: DivByZero", Run(capture + "first(others)"));
        // A whole read needs every position.
        Assert.Equal("err DivisionByZero: DivByZero", Run(capture + "others"));
        Assert.Equal("err DivisionByZero: DivByZero", Run(capture + "others == [1, 30]"));
    }

    [Theory]
    [InlineData(false, false)]
    [InlineData(false, true)]
    [InlineData(true, false)]
    [InlineData(true, true)]
    public async Task ACollectedPosition_SharesTheArgumentsMemoizedFailure_AndItsBlame(bool asynchronous, bool viewFirst)
    {
        const string source = """
            Capture(meta op) = op
            F(a, b, c) = 0
            Bad(x) = Mark(x) / 0
            R = Capture(F(10, Bad(1), 30))
            V = R.Arguments
            first, *others = V
            ObserveFailure(others[0], V[1])
            """;
        var executions = 0;
        var operations = HostOperations.Create(
            HostOperation.Create("Mark", (args, _) => { executions++; return args[0]; }, "x"),
            HostOperation.Create("ObserveFailure", (_, _) => throw new InvalidOperationException("Missing test receiver"), "collected", "viewed"));
        // Ordinary evaluation stops at the first failure. The receiver can read both source
        // expressions in the same live run and check the effect count after each demand.
        KatLangError Read(NeedCell? supplied)
        {
            var cell = Assert.IsType<NeedCell>(supplied);
            var result = asynchronous ? cell.DemandAsync().AsTask().GetAwaiter().GetResult() : cell.Demand();
            Assert.True(result.IsError);
            Assert.Equal(1, executions);
            return KatLangError.FromEvalError(result.Error);
        }
        using var active = InvocationPlanTestSeam.Activate(new InvocationPlanTestSeam(
            new Dictionary<string, Func<IReadOnlyList<NeedCell?>, Result>>
            {
                ["ObserveFailure"] = cells =>
                {
                    Assert.Equal(0, executions);
                    var first = Read(cells[viewFirst ? 1 : 0]);
                    var second = Read(cells[viewFirst ? 0 : 1]);
                    Assert.Equal(KatLangErrorCode.DivisionByZero, first.Code);
                    Assert.Equal(first.Code, second.Code);
                    Assert.Equal(3, first.Span!.Value.Start.Line);
                    Assert.Equal(first.Span, second.Span);
                    return new Result.Atom(42);
                },
            }));
        var root = Program(source, operations);
        var (result, _) = asynchronous
            ? await Evaluator.RunCountedObservedAsync(root, zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache(),
                hostOperations: operations)
            : Evaluator.RunCountedObserved(root, hostOperations: operations);
        Assert.True(result.IsOk);
        Assert.Equal(new Result.Atom(42), result.Value.Value);
        Assert.Equal(1, executions);
    }

    // ── Cardinality ─────────────────────────────────────────────────────────

    [Theory]
    [InlineData("a, b = R.Arguments\na", "2/3")]
    [InlineData("a, b, c, d = R.Arguments\na", "4/3")]
    [InlineData("a, b, c, *d, e = R.Arguments\na", "4/3")]
    [InlineData("a, b, c, *d, e = R.Arguments\nd", "4/3")]
    public void AWrongTargetCount_IsTheAssignmentsArityMismatch_BeforeAnyArgumentValue(string body, string payload)
    {
        // Every argument would fail, or count, if it were evaluated.
        var (outcome, traces) = Traces("R = Capture(Three(trace(1) / 0, trace(2), trace(3)))\n" + body);
        Assert.Equal("err ArityMismatch: " + payload, outcome);
        Assert.Equal(0, traces);
    }

    [Fact]
    public void AWrongTargetCount_ReportsTheAssignmentPattern_OnlyWhenATargetIsRead()
    {
        const string source = """
            Capture(meta op) = op
            F(a, b, c) = 0
            R = Capture(F(1 / 0, 2, 3))
            a, b = R.Arguments

            """;
        var error = Failure(source + "a");
        Assert.Equal(KatLangErrorCode.ArityMismatch, error.Code);
        Assert.Equal("Assignment pattern `a, b` expects 2 values from the right-hand side, but it supplied 3 values.", error.Message);
        Assert.IsType<RunResult.Success>(KatLangEngine.Run(source + "7"));
        // With the right count the failing argument is the target's own.
        Assert.Equal("err DivisionByZero: DivByZero", Run("R = Capture(Three(1 / 0, 2, 3))\na, b, c = R.Arguments\na"));
        Assert.Equal("ok 2", Run("R = Capture(Three(1 / 0, 2, 3))\na, b, c = R.Arguments\nb"));
    }

    [Fact]
    public void AnEmptyView_HasNoPositionForAFixedTarget()
    {
        Assert.Equal("err ArityMismatch: 1/0", Run("R = Capture(Zero())\na, *rest = R.Arguments\na"));
        Assert.Equal("err ArityMismatch: 1/0", Run("R = Capture(Zero())\na = 1\nx, *rest = R.Arguments\nrest"));
        Assert.Equal("ok 1", Run("R = Capture(Zero())\na, *rest = R.Arguments\n1"));
    }

    // ── Preparation: route resolution and explicit spreads, as for `count(V)` ──

    [Fact]
    public void APreparationFailure_IsTheRightHandSidesOwn_NeverTheAssignmentPatternsCount()
    {
        const string spread = "R = Capture(Add(1, (1 / 0)*))\nx, y = R.Arguments\n";
        Assert.Equal("ok 7", Run(spread + "7"));
        Assert.Equal(Run("R = Capture(Add(1, (1 / 0)*))\ncount(R.Arguments)"), Run(spread + "x"));
        Assert.Equal("err DivisionByZero: DivByZero", Run(spread + "x"));
        // A preparation failure that is itself an arity mismatch — the spread of a call that
        // supplies too few arguments — keeps its own report; it is never read as the targets' count.
        const string callable = "R = Capture(Add(Inc()*))\nx, y = R.Arguments\n";
        Assert.Equal(Run("R = Capture(Add(Inc()*))\ncount(R.Arguments)"), Run(callable + "x"));
        var report = Failure(Prelude + "\n" + callable + "x");
        Assert.Equal(KatLangErrorCode.ArityMismatch, report.Code);
        Assert.DoesNotContain("Assignment pattern", report.Message);
        // The failure is sticky: every observer of the view reports it.
        Assert.Equal("err DivisionByZero: DivByZero", Run(spread + "count(R.Arguments)"));
    }

    [Fact]
    public void ADemandCycleThroughTheViewsOwnPreparation_IsReported()
        // The captured call spreads a target of its own view's deconstruction.
        => Assert.Equal("err DemandCycle: DemandCycle", Run("R = Capture(Pack(a*))\na, *rest = R.Arguments\na"));

    // ── Targets are values; the other uses of a view are unchanged ──────────

    [Fact]
    public void ATarget_ObservesItsArgumentsValue_AsIndexingWould_AndIsNeverCallable()
    {
        const string capture = "Use(x, f) = f(1) + x\nR = Capture(Pack(5, Inc))\nV = R.Arguments\na, f = V\n";
        // The argument spread still transports the original cells: `Inc` stays callable there.
        Assert.Equal("ok S[7, 5]", Run(capture + "Use(V*), a"));
        // The target holds the argument's VALUE: the zero-argument demand of `Inc`, like `V[1]`.
        Assert.Equal(Run(capture + "V[1]"), Run(capture + "f"));
        Assert.StartsWith("err ArityMismatch", Run(capture + "f"));
        Assert.StartsWith("err ArityMismatch", Run(capture + "f(1)"));
        // A collected list is a list of values: spreading it supplies values, never callables.
        Assert.Equal("ok L[5]", Run("R = Capture(Pack(5, Inc))\n*all, f = R.Arguments\nall"));
        Assert.StartsWith("err ArityMismatch", Run("Call1(f) = f(1)\nR = Capture(Pack(Inc))\n*all = R.Arguments\nCall1(all*)"));
    }

    [Theory]
    [InlineData("a, b = V*\na")]
    [InlineData("a, b = (V*)\na")]
    [InlineData("*all = V*\nall")]
    [InlineData("a, b = V*, 1\na")]
    public void AValuePositionSpread_OnTheRightHandSide_IsStillRefused(string body)
        => Assert.Equal("err TypeMismatch: " + Evaluator.ArgumentViewSpreadMessage,
            Run("R = Capture(Add(10, 20))\nV = R.Arguments\n" + body));

    [Fact]
    public void APlainDefinition_RetainsTheView_AndAListHoldsTheViewItself()
    {
        const string capture = "R = Capture(Add(10, 20))\nV = R.Arguments\n";
        Assert.Equal("ok S[true, 2, 20]", Run(capture + "saved = V\nsaved == V, count(saved), saved[1]"));
        Assert.Equal("ok S[1, true, 20]", Run(capture + "all = [V]\ncount(all), all[0] == V, all[0][1]"));
        // Deconstructing a list or sequence that holds a view opens the list, not the view.
        Assert.Equal("ok S[true, 0]", Run(capture + "x, *rest = [V]\nx == V, count(rest)"));
        Assert.Equal("ok S[true, 5]", Run(capture + "x, y = V, 5\nx == V, y"));
        Assert.Equal("err ArityMismatch: 2/1", Run(capture + "x, y = [V]\nx"));
    }

    [Theory]
    // The rule follows the runtime value: a member, a parameter, a selection, a conditional result.
    [InlineData("Box = { public Saved = Capture(Add(10, 20)).Arguments }\na, b = Box.Saved\na, b", "ok S[10, 20]")]
    [InlineData("Pick(v) = { a, b = v\n  b }\nR = Capture(Add(10, 20))\nPick(R.Arguments)", "ok 20")]
    [InlineData("R = Capture(Add(10, 20))\nViews = [R.Arguments]\na, b = Views[0]\na, b", "ok S[10, 20]")]
    [InlineData("R = Capture(Add(10, 20))\na, b = if(true, R.Arguments, 0)\na, b", "ok S[10, 20]")]
    [InlineData("K(z) = { R = Capture(Add(z, z + 1))\n  a, b = R.Arguments\n  a * 10 + b }\nK(1), K(5)", "ok S[12, 56]")]
    [InlineData("Obj = { a, b = Capture(Add(10, 20)).Arguments }\nObj.a, Obj.b", "ok S[10, 20]")]
    public void TheRule_AppliesToTheRuntimeValue_HoweverTheViewWasObtained(string body, string expected)
        => Assert.Equal(expected, Run(body));

    [Fact]
    public void TargetCalls_ReuseTheSharedUnpacking()
    {
        // `a()` freshly invokes the target's projection, which reads the one shared bind (Q-38).
        Assert.Equal(("ok S[10, 10, 20]", 2),
            Traces("R = Capture(Add(trace(10), trace(20)))\na, b = R.Arguments\na(), a, b()"));
    }

    // ── A host-built head: the ordinary call route, and where the receiver is not the whole head ──

    private static readonly IReadOnlyList<ParameterPattern> PairTargets =
        [new CaptureParameterPattern("p"), new CaptureParameterPattern("q")];

    /// <summary>
    /// The valid program <paramref name="source"/>, which declares a placeholder <c>H</c>, with that
    /// property's algorithm replaced by a host-built one: its parameter patterns are
    /// <paramref name="patterns"/> and its rows are <paramref name="output"/>.
    /// </summary>
    private static Expr WithHostHelper(string source, IReadOnlyList<ParameterPattern> patterns, params Expr[] output)
    {
        var parsed = Parser.Parse(source);
        Assert.False(parsed.HasErrors, string.Join(Environment.NewLine, parsed.Diagnostics.Select(static d => d.Message)));
        var root = Assert.IsType<Algorithm.User>(parsed.Root);
        var placeholder = Assert.IsType<Algorithm.User>(root.Properties.Single(static property => property.Name == "H").Value);
        var helper = (placeholder with { Output = new OutputBundle(output) }).WithParameterPatterns(patterns);
        return new Expr.AlgorithmExpr(root with
        {
            Properties = [.. root.Properties.Select(property => property.Name == "H" ? property with { Value = helper } : property)],
        });
    }

    private static string RunHost(Expr program, bool asynchronous)
    {
        var result = asynchronous
            ? Evaluator.RunCountedObservedAsync(program, zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache())
                .AsTask().GetAwaiter().GetResult().Result
            : Evaluator.RunCountedObserved(program).Result;
        return result.IsOk ? "ok " + SemanticExplorerHarness.Neutral(result.Value.Value) : Describe(result.Error);
    }

    private const string HostProgram = "Capture(meta op) = op\nF(a, b) = 0\nR = Capture(F(10, 1 / 0))\n";

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void AHostBuiltHead_ThatIsExactlyTheReceiver_UnpacksThroughTheOrdinaryCall(bool asynchronous)
    {
        // `H` is not a parser deconstruction helper, so `H(R.Arguments)` is an ordinary call: its
        // head, one unpacking receiver over one supplied cell, unpacks the view all the same.
        var program = WithHostHelper(HostProgram + "H(v) = 0\nH(R.Arguments)",
            [new UnpackingParameterPattern(PairTargets)], new Expr.Param("p"));
        Assert.Equal("ok 10", RunHost(program, asynchronous));
        var failing = WithHostHelper(HostProgram + "H(v) = 0\nH(R.Arguments)",
            [new UnpackingParameterPattern(PairTargets)], new Expr.Param("q"));
        Assert.Equal("err DivisionByZero: DivByZero", RunHost(failing, asynchronous));
        var mismatched = WithHostHelper(HostProgram + "H(v) = 0\nH(R.Arguments)",
            [new UnpackingParameterPattern([.. PairTargets, new CaptureParameterPattern("r")])], new Expr.Param("p"));
        Assert.Equal("err ArityMismatch: 3/2", RunHost(mismatched, asynchronous));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void AHostBuiltReceiver_ThatIsNotTheWholeHead_KeepsTheViewAsOneItem(bool asynchronous)
    {
        // Beside another parameter, or nested in a pattern, the receiver is outside the elaborated
        // core (Constitution FORMAL-08 (o)): both engines keep its earlier total behavior, where a
        // view is neither a sequence nor a list and so one item.
        var beside = WithHostHelper(HostProgram + "H(v, r) = 0\nH(R.Arguments, 1)",
            [new UnpackingParameterPattern(PairTargets), new CaptureParameterPattern("r")], new Expr.Param("r"));
        Assert.Equal("err ArityMismatch: 2/1", RunHost(beside, asynchronous));
        var single = WithHostHelper(HostProgram + "H(v, r) = 0\nH(R.Arguments, 1)",
            [new UnpackingParameterPattern([new CaptureParameterPattern("p", Kind: ParameterKind.Collecting)]), new CaptureParameterPattern("r")],
            new Expr.Call(new Expr.Resolve("count"), [new Expr.Param("p")]));
        Assert.Equal("ok 1", RunHost(single, asynchronous));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void AHostBuiltLoopStep_WhoseHeadIsTheReceiver_UnpacksItsOneStateCell(bool asynchronous)
    {
        // `H(R.Arguments).repeat(1)`: the loop's first state is the one cell holding the view, and
        // the step binds its head through the same head binder as the ordinary call.
        var program = WithHostHelper("Capture(meta op) = op\nF(a, b) = 0\nR = Capture(F(10, 20))\nH(v) = 0\nH(R.Arguments).repeat(1)",
            [new UnpackingParameterPattern(PairTargets)], new Expr.Param("q"), new Expr.Param("p"));
        Assert.Equal("ok S[20, 10]", RunHost(program, asynchronous));
    }

    // ── The examples the Constitution states (VAR-05, CR-12) ───────────────

    [Theory]
    // VAR-05, the example block and the paragraph after it.
    [InlineData("Capture(meta op) = op\nF(a, b) = 0\nR = Capture(F(10, 1 / 0))\nV = R.Arguments\nfirstArg, *others = V\nfirstArg", "ok 10")]
    [InlineData("Capture(meta op) = op\nF(a, b) = 0\nR = Capture(F(10, 1 / 0))\nV = R.Arguments\nfirstArg, *others = V\nothers[0]", "err DivisionByZero: DivByZero")]
    [InlineData("Capture(meta op) = op\nF(a, b) = 0\nR = Capture(F(10, 1 / 0))\nV = R.Arguments\nV[1]", "err DivisionByZero: DivByZero")]
    [InlineData("Capture(meta op) = op\nF(a, b, c) = 0\nR = Capture(F(10, 1 / 0, 30))\nfirst, *others = R.Arguments\nothers[1], count(others)", "err DivisionByZero: DivByZero")]
    [InlineData("Capture(meta op) = op\nF(a, b, c) = 0\nR = Capture(F(1 / 0, 2, 3))\na, b = R.Arguments\na", "err ArityMismatch: 2/3")]
    [InlineData("Capture(meta op) = op\nF(a, b) = 0\nR = Capture(F(tick(), 5))\nV = R.Arguments\na, b = V\na, V[0], a, tick()", "ok S[1, 1, 1, 2]")]
    [InlineData("Capture(meta op) = op\nPack(*items) = 0\nR = Capture(Pack(1, (2, 3), [4, 5], 6))\na, b, *rest = R.Arguments\na, b, rest", "ok S[1, S[2, 3], L[L[4, 5], 6]]")]
    [InlineData("Capture(meta op) = op\nZero() = 7\nR = Capture(Zero())\n*all = R.Arguments\nall", "ok L[]")]
    // VAR-05, the qualifications.
    [InlineData("Capture(meta op) = op\nF(a, b) = a + b\nR = Capture(F(1, 2))\nx, y = R.Arguments*\nx", "err TypeMismatch: " + Evaluator.ArgumentViewSpreadMessage)]
    [InlineData("Capture(meta op) = op\nF(a, b) = a + b\nR = Capture(F(1, 2))\nV = R.Arguments\nall = [V]\ncount(all), all[0][1]", "ok S[1, 2]")]
    [InlineData("a, *r = [1, 1 / 0, 5]\nr[1]", "err DivisionByZero: DivByZero")]
    // CR-12, the second example.
    [InlineData("Capture(meta op) = op\nF(a, b) = 0\nR = Capture(F(1, 2))\nV = R.Arguments\nsaved = V\nx, *rest = [V]\n*all = V\nsaved == V, x == V, count(rest), all", "ok S[true, true, 0, L[1, 2]]")]
    public void ConstitutionExamples_HoldAsWritten(string source, string expected)
        => Assert.Equal(expected, Observe(source).Outcome);

    // ── Resource limits, cancellation and genuinely suspending routes ───────

    [Fact]
    public void TheCollectedList_ReservesItsPositions_AsACollectingBindingsListDoes()
    {
        var limits = new EvaluationLimits { MaxCollectionItems = 2 };
        string Limited(string body)
        {
            var run = KatLangEngine.Run(Prelude + "\n" + body, new RunOptions { EvaluationLimits = limits });
            return run switch
            {
                RunResult.Success success => "ok " + SemanticExplorerHarness.Neutral(success.Value),
                RunResult.EvalFailure failure => $"err {failure.Errors[0].Code} limit={failure.Errors[0].IsResourceLimit}",
                _ => run.GetType().Name,
            };
        }

        // Three collected positions exceed the limit when the list is read, exactly as an ordinary
        // collecting parameter's list does; fixed targets build no collection.
        var ordinary = Limited("Coll(*xs) = xs\nColl(1, 2, 3)");
        Assert.EndsWith("limit=True", ordinary);
        Assert.Equal(ordinary, Limited("R = Capture(Pack(1, 2, 3))\n*all = R.Arguments\nall"));
        Assert.Equal("ok S[1, 3]", Limited("R = Capture(Pack(1, 2, 3))\na, b, c = R.Arguments\na, c"));
        // Counting the collected list reads the list, so it reserves it — as counting a collecting
        // parameter's VALUE does when the collector is no longer a retained slice.
        Assert.Equal(Limited("Coll(*xs) = { A = [xs*]\n  A.count }\nColl(1, 2, 3)"),
            Limited("R = Capture(Pack(1, 2, 3))\n*all = R.Arguments\ncount(all)"));
        // A slice within the limit is admitted exactly where the ordinary collector's is.
        Assert.Equal(Limited("Tail(a, *rest) = rest\nTail(1, 2, 3)"),
            Limited("R = Capture(Pack(1, 2, 3))\na, *rest = R.Arguments\nrest"));
        Assert.Equal("ok L[2, 3]", Limited("R = Capture(Pack(1, 2, 3))\na, *rest = R.Arguments\nrest"));
        // An unread collected list reserves nothing.
        Assert.Equal("ok 1", Limited("R = Capture(Pack(1, 2, 3))\n*all, z = R.Arguments\n1"));
        Assert.Equal("ok 3", Limited("R = Capture(Pack(1, 2, 3))\n*all, z = R.Arguments\nz"));
        // The unobserved slice can exceed the limit, even with a failing element.
        Assert.Equal("ok 4", Limited("R = Capture(Pack(1 / 0, 2, 3, 4))\n*all, z = R.Arguments\nz"));
        Assert.Equal(ordinary, Limited("R = Capture(Pack(1 / 0, 2, 3, 4))\n*all, z = R.Arguments\nall[1]"));
    }

    [Fact]
    public void AStepLimitReachedWhilePreparing_IsTerminal_AsItIsForCount()
    {
        var limits = new EvaluationLimits { MaxSteps = 200 };
        const string program = "Spin(n) = n + 1, n < 100000\nR = Capture(Pack(Spin(0).while*))\n";
        static (KatLangErrorCode Code, bool Limit) Outcome(RunResult run)
        {
            var failure = Assert.IsType<RunResult.EvalFailure>(run);
            return (failure.Errors[0].Code, failure.Errors[0].IsResourceLimit);
        }

        var counted = Outcome(KatLangEngine.Run(Prelude + "\n" + program + "count(R.Arguments)", new RunOptions { EvaluationLimits = limits }));
        Assert.True(counted.Limit);
        Assert.Equal(counted, Outcome(KatLangEngine.Run(Prelude + "\n" + program + "x, *rest = R.Arguments\nx", new RunOptions { EvaluationLimits = limits })));
    }

    [Fact]
    public async Task ACancelledRun_IsNeverAnOrdinaryFailure_OfTheUnpacking()
    {
        using var tokens = new CancellationTokenSource();
        var operations = HostOperations.Create(HostOperation.Create("stop", (_, _) =>
        {
            tokens.Cancel();
            return new Result.Atom(0);
        }));
        // The captured call's spread cancels the run while the deconstruction prepares the view.
        const string source = "Capture(meta op) = op\nPack(*items) = 0\nR = Capture(Pack(stop()*, 2))\nx, y = R.Arguments\nx";
        var options = new RunOptions { HostOperations = operations, EvaluationCancellationToken = tokens.Token };
        var thrown = Assert.ThrowsAny<OperationCanceledException>(() => KatLangEngine.Run(source, options));
        Assert.Equal(tokens.Token, thrown.CancellationToken);

        using var asyncTokens = new CancellationTokenSource();
        var asyncOperations = HostOperations.Create(HostOperation.Create("stop", (_, _) =>
        {
            asyncTokens.Cancel();
            return new Result.Atom(0);
        }));
        var asyncOptions = new RunOptions { HostOperations = asyncOperations, EvaluationCancellationToken = asyncTokens.Token };
        var asyncThrown = await Assert.ThrowsAnyAsync<OperationCanceledException>(() => KatLangEngine.RunAsync(source, asyncOptions));
        Assert.Equal(asyncTokens.Token, asyncThrown.CancellationToken);
    }

    [Fact]
    public async Task AGenuinelySuspendingSupply_IsPreparedOnce_AndItsArgumentsReadOnce_ThroughTheAsyncRoute()
    {
        var spreads = 0;
        var arguments = 0;
        var operations = HostOperations.Create(
            HostOperation.CreateAsync("Later", async (_, _) =>
            {
                Interlocked.Increment(ref spreads);
                await Task.Yield();
                return new Result.SequenceValue([new Result.Atom(3), new Result.Atom(4)]);
            }),
            HostOperation.CreateAsync("Slow", async (args, _) =>
            {
                Interlocked.Increment(ref arguments);
                await Task.Yield();
                return args[0];
            }, "x"));
        var source = Prelude + "\nR = Capture(Pack(Slow(1 + 1), Later()*))\nV = R.Arguments\na, *rest = V\na, rest[1], V[0], count(rest), a, rest";
        var run = await KatLangEngine.RunAsync(source, new RunOptions { HostOperations = operations });
        var success = Assert.IsType<RunResult.Success>(run);
        Assert.Equal("S[2, 4, 2, 2, 2, L[3, 4]]", SemanticExplorerHarness.Neutral(success.Value));
        Assert.Equal(1, spreads);
        Assert.Equal(1, arguments);
    }

    // Ordinary deconstruction uses the same allocation on complete data.

    [Theory]
    [InlineData("x, *y, z = [1, (2, 3), 4]\nx, y, z", "ok S[1, L[S[2, 3]], 4]")]
    [InlineData("a, *b = 7\na, b", "ok S[7, L[]]")]
    [InlineData("x, y = [(1, 2)]\nx", "err ArityMismatch: 2/1")]
    [InlineData("a, b = [trace(1), 1 / 0]\na", "err DivisionByZero: DivByZero")]
    // A list's collecting target still materializes its whole slice when it is read (NEED-07).
    [InlineData("a, *rest = [1, 1 / 0, 5]\nrest[1]", "err DivisionByZero: DivByZero")]
    [InlineData("R = Capture(Add(10, 20))\nx, y = R\nx", "err ArityMismatch: 2/1")]
    public void SequencesListsScalarsAndReferences_UseOrdinaryUnpacking(string body, string expected)
        => Assert.Equal(expected, Run(body));
}
