using KatLang.Evaluation.Caching;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

/// <summary>
/// FWD-03 alias declaration identities (owner decision of 2026-12-04, option B): a host-built tree in which one
/// declaring level holds two aliases of ONE declaration (<see cref="Algorithm.Declaration"/>) with DIFFERENT
/// written targets is refused before evaluation (<see cref="AliasDeclarationTargets"/>), with a message telling
/// the host author to construct the changed copy as a new alias. The witnesses are the source report's: <c>A</c>
/// points to <c>R.m</c>, and the host builds <c>R</c> by copying <c>A</c> (<c>with</c>) and changing its target to
/// <c>C</c> (SYN_W). Before the rule a bare read of <c>A</c> returned 5 here (the static-end memo took <c>R</c>'s
/// binding for <c>A</c>'s) while Lean reported an alias cycle. Giving <c>R</c> a fresh identity (SYN_C1) admits it.
/// Every variant runs on every prebuilt-AST route — the synchronous entry points (plain, flat, counted generic and
/// optimized, top-level properties, cancellable) and the asynchronous ones (<c>RunAsync</c>, the forced async twin and
/// the suspending twin) — which must agree. Lean: <c>CoreTests/AliasDeclarationIdentity.lean</c>; the
/// differential rows are HP-34.
/// </summary>
public sealed class AliasDeclarationConflictAdmissionTests
{
    private const string SynMessage =
        "callable aliases with targets R.m and C share one declaration identity in one declaring scope; "
        + "give the changed copy a fresh declaration identity (construct a new alias instead of copying one and changing its target)";

    private enum Route { Plain, Flat, Generic, Optimized, TopLevel, Cancellable, Async, ForcedTwin, SuspendingTwin }

    private static readonly Route[] AllRoutes = Enum.GetValues<Route>();

    // ----- witnesses ---------------------------------------------------------------------------

    private static Algorithm.User Block(params Expr[] rows) => new(null, [], [], [], OutputBundle.From(rows));

    /// <summary><c>{ public q = 7 ⏎ 5 }</c>.</summary>
    private static Algorithm.User Five()
        => new(null, [], [], [new Property("q", Block(new Expr.Num(7)), IsPublic: true)], [new Expr.Num(5)]);

    /// <summary><c>C = { public m = … ⏎ 0 }</c>.</summary>
    private static Algorithm.User Holder(Algorithm member, params Property[] more)
        => new(null, [], [], [new Property("m", member, IsPublic: true), .. more], [new Expr.Num(0)]);

    private static Algorithm.User FiveHolder() => Holder(Five());

    /// <summary>A member <c>m</c> that is a structural carrier <c>{ G }</c> of an outputless <c>G</c>.</summary>
    private static Algorithm.User CarrierHolder()
        => Holder(new Algorithm.Alias(null, [], [], new Expr.Resolve("G")) { IsReference = false },
            new Property("G", new Algorithm.User(null, [], [], [new Property("X", Block(new Expr.Num(1)))], []), IsPublic: true));

    private static Expr Tick() => new Expr.Call(new Expr.Resolve("tick"), []);

    private static Algorithm.User TickHolder() => Holder(Block(Tick()));

    /// <summary><c>A = R.m</c>, its SYN_W copy <c>R = C</c> (same declaration) and SYN_C1's fresh <c>R = C</c>.</summary>
    private sealed record Witness(Algorithm.Alias A, Algorithm.Alias Copied, Algorithm.Alias Fresh)
    {
        public static Witness Create()
        {
            var a = new Algorithm.Alias(null, [], [], new Expr.DotCall(new Expr.Resolve("R"), "m"));
            return new(a, a with { Target = new Expr.Resolve("C") }, new Algorithm.Alias(null, [], [], new Expr.Resolve("C")));
        }

        public Algorithm.Alias R(bool fresh) => fresh ? Fresh : Copied;
    }

    private static Expr Root(Algorithm.Alias a, Algorithm r, Algorithm c, params Expr[] rows)
        => new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("A", a), new Property("R", r), new Property("C", c)], OutputBundle.From(rows)));

    /// <summary>The level as the body of <c>F(y)</c>, called once, with a property <c>P = A</c> read detached.</summary>
    private static Expr InF(Algorithm.Alias a, Algorithm r, Expr row)
    {
        var body = new Algorithm.User(null, Algorithm.NormalParameters(["y"]), [],
            [new Property("A", a), new Property("R", r), new Property("C", FiveHolder()),
             new Property("P", Block(new Expr.Resolve("A")))], [row]) { HasExplicitParameterList = true };
        return new Expr.AlgorithmExpr(new Algorithm.User(null, [], [], [new Property("F", body)],
            [new Expr.Call(new Expr.Resolve("F"), [new Expr.Num(1)])]));
    }

    private static Expr ReadA() => new Expr.Resolve("A");

    /// <summary>The SYN variants: the program for a fresh or copied <c>R</c>, and the admitted (fresh) outcome.</summary>
    public static TheoryData<string> Variants => new(VariantTable.Keys);

    private static readonly Dictionary<string, (Func<Witness, bool, Expr> Program, string Fresh)> VariantTable = new()
    {
        // SYN_W / SYN_C1: the bare read.
        ["bare A"] = ((w, fresh) => Root(w.A, w.R(fresh), FiveHolder(), ReadA()), "ok 5"),
        ["A()"] = ((w, fresh) => Root(w.A, w.R(fresh), FiveHolder(), new Expr.Call(ReadA(), [])), "ok 5"),
        ["A.q"] = ((w, fresh) => Root(w.A, w.R(fresh), FiveHolder(), new Expr.DotCall(ReadA(), "q")), "ok 7"),
        ["A + 1"] = ((w, fresh) => Root(w.A, w.R(fresh), FiveHolder(), new Expr.Binary(BinaryOp.Add, ReadA(), new Expr.Num(1))), "ok 6"),
        // The chase ends at a structural carrier: read bare and spread.
        ["carrier A"] = ((w, fresh) => Root(w.A, w.R(fresh), CarrierHolder(), ReadA()), "err missingOutput"),
        ["carrier [A*]"] = ((w, fresh) => Root(w.A, w.R(fresh), CarrierHolder(),
            new Expr.ListLiteral([new Expr.SequenceSpread(ReadA())])), "err missingOutput"),
        // Publication-sensitive: `A(), C.m` over a ticking member publishes one owner when admitted.
        ["tick A(), C.m"] = ((w, fresh) => Root(w.A, w.R(fresh), TickHolder(),
            new Expr.Call(ReadA(), []), new Expr.DotCall(new Expr.Resolve("C"), "m")), "ok S[1, 1]"),
        // Inside an activation: attached (a row reads A) and detached (the property P = A).
        ["F attached"] = ((w, fresh) => InF(w.A, w.R(fresh), ReadA()), "ok 5"),
        ["F detached"] = ((w, fresh) => InF(w.A, w.R(fresh), new Expr.Resolve("P")), "ok 5"),
    };

    // ----- routes ------------------------------------------------------------------------------

    private static string Describe(EvalResult<Result> result)
        => result.IsOk ? "ok " + SemanticExplorerHarness.Neutral(result.Value) : DescribeError(result.Error);

    private static string Describe(EvalResult<Evaluator.CountedResult> result)
        => result.IsOk ? "ok " + SemanticExplorerHarness.Neutral(result.Value.Value) : DescribeError(result.Error);

    private static string DescribeError(EvalError error)
        => error is EvalError.IllegalInEval illegal
            ? "illegal " + illegal.Reason
            : "err " + SemanticExplorerHarness.ErrorCategory(error);

    /// <summary>The outcome on <paramref name="route"/>, and whether the run charged any evaluation step (null: not observed).</summary>
    private static async Task<(string Outcome, long? Steps)> Run(Route route, Expr expr)
    {
        switch (route)
        {
            case Route.Plain:
                return (Describe(Evaluator.Run(expr)), null);
            case Route.Flat:
            {
                var flat = Evaluator.RunFlat(expr);
                return (flat.IsOk ? "ok-flat" : DescribeError(flat.Error), null);
            }
            case Route.Generic or Route.Optimized:
            {
                var (result, budget) = Evaluator.RunCountedObserved(expr, enableOptimizations: route is Route.Optimized);
                return (Describe(result), budget.ConsumedSteps);
            }
            case Route.TopLevel:
            {
                var result = Evaluator.RunCountedWithTopLevelProperties(expr, ["A"], UncachedZeroArgPropertyResultCache.Instance);
                return (result.IsOk ? "ok-top" : DescribeError(result.Error), null);
            }
            case Route.Cancellable:
            {
                using var cancellation = new CancellationTokenSource();
                return (Describe(Evaluator.Run(expr, limits: null, cancellation.Token)), null);
            }
            case Route.Async:
                return (Describe(await Evaluator.RunAsync(expr)), null);
            default:
            {
                IZeroArgPropertyResultCache cache = route is Route.SuspendingTwin
                    ? new SuspendingAsyncZeroArgPropertyResultCache()
                    : new RunScopedAsyncZeroArgPropertyResultCache();
                var (result, budget) = await AsyncEvaluationHarness.Complete(
                    Evaluator.RunCountedObservedAsync(expr, zeroArgPropertyResultCache: cache));
                return (Describe(result), budget.ConsumedSteps);
            }
        }
    }

    private static string Expected(Route route, string outcome)
        => !outcome.StartsWith("ok ", StringComparison.Ordinal) ? outcome
            : route switch { Route.Flat => "ok-flat", Route.TopLevel => "ok-top", _ => outcome };

    // ----- the refusal --------------------------------------------------------------------------

    [Theory]
    [MemberData(nameof(Variants))]
    public async Task CopiedTargetChange_IsRefusedAtAdmissionOnEveryRoute(string variant)
    {
        foreach (var route in AllRoutes)
        {
            var (outcome, steps) = await Run(route, VariantTable[variant].Program(Witness.Create(), false));
            Assert.True("illegal " + SynMessage == outcome, $"{variant} on {route}: {outcome}");
            // Refused before evaluation: nothing was charged, so nothing was evaluated or published.
            if (steps is { } charged)
                Assert.True(charged == 0, $"{variant} on {route} charged {charged} steps");
        }
    }

    [Theory]
    [MemberData(nameof(Variants))]
    public async Task FreshIdentity_IsAdmittedOnEveryRoute(string variant)
    {
        var (program, fresh) = VariantTable[variant];
        foreach (var route in AllRoutes)
        {
            var (outcome, _) = await Run(route, program(Witness.Create(), true));
            Assert.True(Expected(route, fresh) == outcome, $"{variant} on {route}: {outcome}");
        }
    }

    [Fact]
    public void Refusal_IsTheValidationViolationWithBothTargets()
    {
        var witness = Witness.Create();
        var violation = Assert.IsType<PreEvaluationAstViolation.AliasDeclarationConflict>(
            AlgorithmValidation.FindFirstPreEvaluationViolation(Root(witness.A, witness.Copied, FiveHolder(), ReadA())));
        Assert.Same(witness.A.Target, violation.FirstTarget);
        Assert.Same(witness.Copied.Target, violation.ConflictingTarget);
    }

    [Fact]
    public void Refusal_CarriesTheConflictingTargetsSpan()
    {
        var span = new SourceSpan(new SourcePosition(3, 5), new SourcePosition(3, 6));
        var a = new Algorithm.Alias(null, [], [], new Expr.DotCall(new Expr.Resolve("R"), "m"));
        var copied = a with { Target = new Expr.Resolve("C") { Span = span } };
        var result = Evaluator.Run(Root(a, copied, FiveHolder(), ReadA()));
        var error = Assert.IsType<EvalError.IllegalInEval>(result.Error);
        Assert.Equal(SynMessage, error.Reason);
        Assert.Equal(span, error.Span);
        Assert.Equal("Illegal in eval: " + SynMessage, KatLangError.FromEvalError(result.Error).Message);
    }

    [Fact]
    public void Refusal_PrecedesEveryValidationWalkViolation()
    {
        // An earlier explicit-parameter violation and an alias whose target is no static path: the conflict wins.
        var noOutput = new Algorithm.User(null, Algorithm.NormalParameters(["x"]), [], [], []) { HasExplicitParameterList = true };
        var witness = Witness.Create();
        var program = new Expr.ListLiteral([new Expr.AlgorithmExpr(noOutput),
            new Expr.AlgorithmExpr(new Algorithm.User(null, [], [], [new Property("Bad", new Algorithm.Alias(null, [], [], new Expr.Num(1)))], [new Expr.Num(0)])),
            Root(witness.A, witness.Copied, FiveHolder(), ReadA())]);
        Assert.IsType<PreEvaluationAstViolation.AliasDeclarationConflict>(AlgorithmValidation.FindFirstPreEvaluationViolation(program));
        Assert.Equal(SynMessage, Assert.IsType<EvalError.IllegalInEval>(Evaluator.Run(program).Error).Reason);
    }

    [Fact]
    public void FirstConflictInPreorder_IsReported()
    {
        static Expr Level(string first, string second)
        {
            var alias = new Algorithm.Alias(null, [], [], new Expr.Resolve(first));
            return new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
                [new Property("A", alias), new Property("B", alias with { Target = new Expr.Resolve(second) })], [new Expr.Num(0)]));
        }

        static string Message(Expr program) => Assert.IsType<EvalError.IllegalInEval>(Evaluator.Run(program).Error).Reason;

        Assert.StartsWith("callable aliases with targets F and G ", Message(new Expr.ListLiteral([Level("F", "G"), Level("H", "K")])));
        Assert.StartsWith("callable aliases with targets H and K ", Message(new Expr.ListLiteral([Level("H", "K"), Level("F", "G")])));

        // Within a level: the first target recorded for the declaration and the first one disagreeing with it.
        var a = new Algorithm.Alias(null, [], [], new Expr.Resolve("F"));
        var level = new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("A", a), new Property("B", a with { }), new Property("C", a with { Target = new Expr.Resolve("G") }),
             new Property("D", a with { Target = new Expr.Resolve("H") })], [new Expr.Num(0)]));
        Assert.StartsWith("callable aliases with targets F and G ", Message(level));
    }

    [Fact]
    public void InlineAliasesBranchBodiesAndHostParentScopes_AreTheirLevelsAliases()
    {
        static string Message(Expr program) => Assert.IsType<EvalError.IllegalInEval>(Evaluator.Run(program).Error).Reason;
        var expected = "callable aliases with targets C and D ";

        var inline = new Algorithm.Alias(null, [], [], new Expr.Resolve("C"));
        Assert.StartsWith(expected, Message(new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("C", Five()), new Property("D", Block(new Expr.Num(9)))],
            [new Expr.AlgorithmExpr(inline), new Expr.AlgorithmExpr(inline with { Target = new Expr.Resolve("D") })]))));

        var body = new Algorithm.Alias(null, [], [], new Expr.Resolve("C"));
        var family = new Algorithm.Conditional(null, [],
            [new CondBranch(new Pattern.LitInt(0), body), new CondBranch(new Pattern.LitInt(1), body with { Target = new Expr.Resolve("D") })]);
        Assert.StartsWith(expected, Message(new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("C", Five()), new Property("D", Block(new Expr.Num(9))), new Property("K", family)], [new Expr.Num(0)]))));

        var member = new Algorithm.Alias(null, [], [], new Expr.Resolve("C"));
        var scope = new ScopeCtx(null, [], [new Property("A", member), new Property("B", member with { Target = new Expr.Resolve("D") })]);
        Assert.StartsWith(expected, Message(new Expr.AlgorithmExpr(new Algorithm.User(scope, [], [], [], [new Expr.Num(1)]))));
    }

    // ----- positive controls: a repeated identity alone is no conflict --------------------------

    [Fact]
    public async Task ConsistentReuse_IsAdmitted()
    {
        var b = new Algorithm.Alias(null, [], [], new Expr.Resolve("C"));
        Expr Program(Algorithm second) => new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("A", b), new Property("B", second), new Property("C", Five())],
            [new Expr.Binary(BinaryOp.Add, new Expr.Resolve("A"), new Expr.Resolve("B"))]));

        // One object twice, an unchanged copy, and a copy whose new target is written alike.
        foreach (var second in new Algorithm[] { b, b with { }, b with { Target = new Expr.Resolve("C") } })
        {
            foreach (var route in AllRoutes)
                Assert.Equal(Expected(route, "ok 10"), (await Run(route, Program(second))).Outcome);
        }
    }

    [Fact]
    public async Task OneDeclarationUnderTwoLevels_IsAdmitted()
    {
        var b = new Algorithm.Alias(null, [], [], new Expr.Resolve("C"));
        var nested = new Algorithm.User(null, [], [], [new Property("A", b with { Target = new Expr.Resolve("D") })], [new Expr.Resolve("A")]);
        var program = new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("A", b), new Property("C", Five()), new Property("D", Block(new Expr.Num(9))), new Property("L", nested)],
            [new Expr.Binary(BinaryOp.Add, new Expr.Resolve("A"), new Expr.Resolve("L"))]));
        foreach (var route in AllRoutes)
            Assert.Equal(Expected(route, "ok 14"), (await Run(route, program)).Outcome);
    }

    [Fact]
    public async Task OneLevelInTwoActivations_IsAdmitted()
    {
        var b = new Algorithm.Alias(null, [], [], new Expr.Resolve("C"));
        var body = new Algorithm.User(null, Algorithm.NormalParameters(["y"]), [],
            [new Property("A", b), new Property("C", Block(Tick()))],
            [new Expr.Binary(BinaryOp.Add, new Expr.Resolve("A"), new Expr.Resolve("A"))]) { HasExplicitParameterList = true };
        var program = new Expr.AlgorithmExpr(new Algorithm.User(null, [], [], [new Property("F", body)],
            [new Expr.Binary(BinaryOp.Add,
                new Expr.Call(new Expr.Resolve("F"), [new Expr.Num(1)]), new Expr.Call(new Expr.Resolve("F"), [new Expr.Num(2)]))]));
        // Each activation is its own binding: its C ticks once and A + A reads it twice (1 + 1, then 2 + 2).
        foreach (var route in AllRoutes)
            Assert.Equal(Expected(route, "ok 6"), (await Run(route, program)).Outcome);
    }

    [Fact]
    public async Task SharedSourceLocationsAndSpellings_AreNoConflict()
    {
        var span = new SourceSpan(new SourcePosition(1, 5), new SourcePosition(1, 6));
        var other = new SourceSpan(new SourcePosition(7, 1), new SourcePosition(7, 2));
        // Two declarations with one target position and one spelling, different targets.
        var first = new Algorithm.Alias(null, [], [], new Expr.Resolve("C") { Span = span });
        var second = new Algorithm.Alias(null, [], [], new Expr.Resolve("D") { Span = span });
        // One declaration whose copy's target differs only in its position.
        var moved = first with { Target = new Expr.Resolve("C") { Span = other } };
        var program = new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("A", first), new Property("B", second), new Property("E", moved),
             new Property("C", Five()), new Property("D", Block(new Expr.Num(9)))],
            [new Expr.Binary(BinaryOp.Add, new Expr.Binary(BinaryOp.Add, new Expr.Resolve("A"), new Expr.Resolve("B")), new Expr.Resolve("E"))]));
        foreach (var route in AllRoutes)
            Assert.Equal(Expected(route, "ok 19"), (await Run(route, program)).Outcome);
    }

    [Fact]
    public async Task SeparateEvaluations_EachHoldingOneAlias_AreAdmitted()
    {
        var witness = Witness.Create();
        var first = Root(witness.A, witness.Fresh, FiveHolder(), ReadA());
        var second = new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("R", witness.Copied), new Property("C", FiveHolder())], [new Expr.Resolve("R")]));
        foreach (var route in AllRoutes)
        {
            Assert.Equal(Expected(route, "ok 5"), (await Run(route, first)).Outcome);
            Assert.Equal(Expected(route, "ok 0"), (await Run(route, second)).Outcome);
        }
    }

    [Fact]
    public async Task RawExpressionAndCopiesOfOneOwnerUseTheirDeclaringContext()
    {
        var w = Witness.Create();
        var raw = new Expr.ListLiteral([new Expr.AlgorithmExpr(w.A), new Expr.AlgorithmExpr(w.Copied)]);
        var owner = Block(new Expr.AlgorithmExpr(w.A));
        var copy = owner with { Output = [new Expr.AlgorithmExpr(w.Copied)] };
        var siblings = new Expr.ListLiteral([new Expr.AlgorithmExpr(owner), new Expr.AlgorithmExpr(copy)]);
        foreach (var route in AllRoutes)
        {
            Assert.Equal("illegal " + SynMessage, (await Run(route, raw)).Outcome);
            Assert.Equal("illegal " + SynMessage, (await Run(route, siblings)).Outcome);
        }

        // Two separate declarations with identical empty opens and property lists are separate owners.
        var separate = new Expr.ListLiteral([new Expr.AlgorithmExpr(owner),
            new Expr.AlgorithmExpr(Block(new Expr.AlgorithmExpr(w.Copied)))]);
        Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(separate));
    }

    [Fact]
    public void OpenHeadsUseTheirHostParentOrThePreludeAndModulesUseTheChainRoot()
    {
        var w = Witness.Create();
        static Expr HolderOf(Algorithm alias, bool open) => new Expr.AlgorithmExpr(open
            ? new Algorithm.User(null, [], [new Expr.AlgorithmExpr(alias)], [], [new Expr.Num(0)])
            : new Algorithm.User(null, [], [], [new Property("A", alias)], [new Expr.Num(0)]));
        static Expr Pair(Expr a, Expr b) => new Expr.ListLiteral([a, b]);
        static void Refuses(Expr e) =>
            Assert.Equal(SynMessage, Assert.IsType<EvalError.IllegalInEval>(Evaluator.Run(e).Error).Reason);

        // Independent open lists can reach one binding at the prelude or under one host object.
        Refuses(Pair(HolderOf(w.A, true), HolderOf(w.Copied, true)));
        var host = new ScopeCtx(null, [], []);
        Refuses(Pair(HolderOf(w.A with { Parent = host }, true), HolderOf(w.Copied with { Parent = host }, true)));
        var distinct = new Expr.AlgorithmExpr(new Algorithm.User(null, [],
            [new Expr.AlgorithmExpr(w.A with { Parent = host }), new Expr.AlgorithmExpr(w.Copied with { Parent = host with { } })],
            [], [new Expr.Num(0)]));
        Assert.Equal("ok 0", Describe(Evaluator.Run(distinct)));

        var owner = Block(new Expr.Num(1));
        var activation = ParameterActivation.Capture(["x"], Evaluator.EvalCtx.Empty, []);
        var firstScope = new ScopeCtx(null, [], [], ["x"]) { Owner = owner, Activation = activation };
        var secondScope = firstScope with { Activation = ParameterActivation.Capture(["x"], Evaluator.EvalCtx.Empty, []) };
        Expr OpenPair(ScopeCtx second) => Pair(HolderOf(w.A with { Parent = firstScope }, true),
            HolderOf(w.Copied with { Parent = second }, true));
        Refuses(OpenPair(firstScope with { }));
        Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(OpenPair(secondScope)));

        // An open head and a property of the opener bind at different scopes.
        var mixed = new Expr.AlgorithmExpr(new Algorithm.User(null, [], [new Expr.AlgorithmExpr(w.A)],
            [new Property("R", w.Copied)], [new Expr.Num(0)]));
        Assert.Equal("ok 0", Describe(Evaluator.Run(mixed)));

        var module = w.A with { IsModuleElaborated = true };
        Refuses(Pair(HolderOf(module, false), HolderOf(module with { Target = w.Copied.Target }, false)));
    }

    [Fact]
    public void SharedTargetSubexpressionsCompareByTheirWrittenContents()
    {
        static Expr Shared(Expr leaf)
        {
            for (var level = 0; level < 8; level++)
                leaf = new Expr.Binary(BinaryOp.Add, leaf, leaf);
            return leaf;
        }
        Assert.True(AliasDeclarationTargets.SameWrittenTarget(Shared(new Expr.Resolve("n")), Shared(new Expr.Resolve("n"))));
        Assert.False(AliasDeclarationTargets.SameWrittenTarget(Shared(new Expr.Resolve("n")), Shared(new Expr.Resolve("m"))));
    }

    [Fact]
    public void ReachingOneOwnerThroughSharedBranchesDoesNotRepeatItsWholeScan()
    {
        var w = Witness.Create();
        Algorithm shared = Block(new Expr.AlgorithmExpr(w.A));
        for (var level = 0; level < 9; level++)
        {
            var left = Block(new Expr.AlgorithmExpr(shared));
            var right = Block(new Expr.AlgorithmExpr(shared));
            shared = Block(new Expr.AlgorithmExpr(left), new Expr.AlgorithmExpr(right));
        }
        var program = Block(new Expr.AlgorithmExpr(shared),
            new Expr.AlgorithmExpr(Block(new Expr.AlgorithmExpr(w.Copied))));
        using var source = new CancellationTokenSource();
        var observations = new FrontEndTraversalObservations();
        Assert.Null(AliasDeclarationTargets.FindFirstConflict(new Expr.AlgorithmExpr(program),
            new ValidationWork(observations, source.Token)));
        // Fewer than five 1,024-edge blocks suffice for the distinct bodies and their edges.
        Assert.InRange(observations.CancellationCheckpointsOf(FrontEndCancellationCheckpoint.EvaluatorValidationBlock), 0, 4);
    }

    [Fact]
    public void RuntimeTargetDiagnosticUsesTheSameCoreKindsAsLean()
    {
        var first = new Algorithm.Alias(null, [], [], new Expr.Num(1));
        var second = first with { Target = new Expr.StringLiteral("two") };
        var error = Assert.IsType<EvalError.IllegalInEval>(Evaluator.Run(Root(first, second, Five(), new Expr.Num(0))).Error);
        Assert.Equal(SynMessage.Replace("R.m and C", "(num) and (stringLiteral)", StringComparison.Ordinal), error.Reason);
    }

    [Fact]
    public void BlocksInTargets_AreComparedByDeclaration()
    {
        var holder = FiveHolder();
        Algorithm.Alias Through(Algorithm block) => new(null, [], [], new Expr.DotCall(new Expr.AlgorithmExpr(block), "m"));
        var reused = Through(holder);
        Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("A", reused), new Property("B", reused with { Target = new Expr.DotCall(new Expr.AlgorithmExpr(holder with { }), "m") })],
            [new Expr.Num(0)]))));
        Assert.IsType<PreEvaluationAstViolation.AliasDeclarationConflict>(AlgorithmValidation.FindFirstPreEvaluationViolation(
            new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
                [new Property("A", reused), new Property("B", reused with { Target = new Expr.DotCall(new Expr.AlgorithmExpr(FiveHolder()), "m") })],
                [new Expr.Num(0)]))));
    }

    [Fact]
    public void SameWrittenTarget_IsStructuralAndPositionBlind()
    {
        var span = new SourceSpan(new SourcePosition(2, 1), new SourcePosition(2, 4));
        Assert.True(AliasDeclarationTargets.SameWrittenTarget(
            new Expr.DotCall(new Expr.Resolve("R"), "m") { Span = span }, new Expr.DotCall(new Expr.Resolve("R"), "m")));
        Assert.False(AliasDeclarationTargets.SameWrittenTarget(new Expr.DotCall(new Expr.Resolve("R"), "m"), new Expr.Resolve("C")));
        Assert.False(AliasDeclarationTargets.SameWrittenTarget(
            new Expr.DotCall(new Expr.Resolve("R"), "m"), new Expr.DotCall(new Expr.Resolve("R"), "n")));
        Assert.False(AliasDeclarationTargets.SameWrittenTarget(
            new Expr.DotCall(new Expr.Resolve("R"), "m"), new Expr.DotCall(new Expr.Resolve("R"), "m") { LexicalFallback = new Expr.Param("m") }));
        Assert.False(AliasDeclarationTargets.SameWrittenTarget(
            new Expr.DotCall(new Expr.Resolve("R"), "m"), new Expr.DotCall(new Expr.Resolve("R"), "m", [])));
        Assert.True(AliasDeclarationTargets.SameWrittenTarget(
            new Expr.AlgorithmExpr(new Algorithm.Builtin(BuiltinId.@tick)), new Expr.AlgorithmExpr(new Algorithm.Builtin(BuiltinId.@tick))));
    }

    [Fact]
    public void SourcePrograms_AreAdmittedUnchanged()
    {
        var result = KatLangEngine.Run("F() = {\n    public m = 5\n    R = F\n    A = R.m\n    P = A + 0\n    P\n}\nF()");
        var success = Assert.IsType<RunResult.Success>(result);
        Assert.Equal("5", SemanticExplorerHarness.Neutral(success.Value));
    }

    // ----- the admission walk's gate --------------------------------------------------------------

    [Fact]
    public void AdmissionWalk_ProvesAgreementOrSendsTheRunToTheExactScan()
    {
        static bool Agree(Expr program)
        {
            Assert.Null(AstStructuralPreflight.CheckAdmittedProgram(program, EvaluationLimits.MaxSupportedAstDepth,
                AstConsumerProfile.EvaluatorIterativeJoinSpines, out var facts));
            return facts.AliasDeclarationsAgree;
        }

        var witness = Witness.Create();
        Assert.False(Agree(Root(witness.A, witness.Copied, FiveHolder(), ReadA())));
        Assert.True(Agree(Root(witness.A, witness.Fresh, FiveHolder(), ReadA())));
        var b = new Algorithm.Alias(null, [], [], new Expr.Resolve("C"));
        Assert.True(Agree(new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("A", b), new Property("B", b with { }), new Property("C", Five())], [new Expr.Num(0)]))));
        // Conservative across levels: the exact scan then admits the tree.
        var acrossLevels = new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("A", b), new Property("L", new Algorithm.User(null, [], [],
                [new Property("A", b with { Target = new Expr.Resolve("D") })], [new Expr.Num(0)]))], [new Expr.Num(0)]));
        Assert.False(Agree(acrossLevels));
        Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(acrossLevels));
    }
}
