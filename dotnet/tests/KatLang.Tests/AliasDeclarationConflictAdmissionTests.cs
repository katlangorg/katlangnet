using System.Globalization;
using System.Numerics;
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

    internal enum Route { Plain, Flat, Generic, Optimized, TopLevel, Cancellable, Async, ForcedTwin, SuspendingTwin }

    internal static readonly Route[] AllRoutes = Enum.GetValues<Route>();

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

    /// <summary>The outcome on <paramref name="route"/>, and whether the run charged any evaluation step (null: not observed).
    /// Shared with <see cref="AliasDeclarationFieldAdmissionTests"/>.</summary>
    internal static async Task<(string Outcome, long? Steps)> Run(Route route, Expr expr)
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

    internal static string Expected(Route route, string outcome)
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

    // ----- the written-target representation against Lean's ---------------------------------------
    //
    // Lean compares PRINTED written target views (`aliasTargetsAgree`, `Expr.writtenTargetView`) of the ENCODED targets.
    // Three classes of evidence, kept apart: the kernel theorems and interpreter guards of
    // `KatLangArityLaws/AliasDeclarationConverse.lean` (Lean alone), the end-to-end rows HP-36 of the host-parent
    // differential (both engines on one host tree), and the C#-only checks below. Equal Lean encodings make equal views,
    // so Lean agrees with itself on them (`agree_refl`). Block identities are allocated within one encoding,
    // so a block comparison has to encode the two occurrences together (HP-36f/g/h).

    private static SourceSpan Line(int line) => new(new SourcePosition(line, 1), new SourcePosition(line, 2));

    private static void AssertSameWrittenTarget(Expr left, Expr right, bool expected, string label)
    {
        Assert.True(expected == AliasDeclarationTargets.SameWrittenTarget(left, right), $"{label}: left/right");
        Assert.True(expected == AliasDeclarationTargets.SameWrittenTarget(right, left), $"{label}: right/left");
    }

    [Fact]
    public void SameWrittenTarget_IgnoresTheMetadataTheLeanEncodingOmits()
    {
        // Spans everywhere, the member span, an explicit default fallback, the spread marker's span and a recovery
        // literal's provenance: one written target in C#, one encoded Lean target (so one view).
        var pairs = new (string Label, Expr Left, Expr Right)[]
        {
            ("name span", new Expr.Resolve("C") { Span = Line(1) }, new Expr.Resolve("C")),
            ("dot edge spans and default fallback", new Expr.DotCall(new Expr.Resolve("R") { Span = Line(2) }, "m")
                { Span = Line(3), MemberSpan = Line(4), LexicalFallback = new Expr.Resolve("m") { Span = Line(5) } },
                new Expr.DotCall(new Expr.Resolve("R"), "m")),
            ("spread marker", new Expr.SequenceSpread(new Expr.Resolve("X")) { SpreadMarkerSpan = Line(6) },
                new Expr.SequenceSpread(new Expr.Resolve("X"))),
            ("inserted spread", new Expr.SequenceSpread(new Expr.Resolve("X")) { InsertedFor = new("A", Line(6)) },
                new Expr.SequenceSpread(new Expr.Resolve("X"))),
            ("elaborated miss selection", new Expr.DotCall(new Expr.Resolve("R"), "m")
                { ElaboratedMissSelection = LexicalFallbackSelection.Always }, new Expr.DotCall(new Expr.Resolve("R"), "m")),
            ("recovery literal", new Expr.StringLiteral("a") { IsRecoveryLiteral = true }, new Expr.StringLiteral("a")),
            ("operator and call spans", new Expr.Binary(BinaryOp.Add, new Expr.Call(new Expr.Resolve("F") { Span = Line(7) },
                    [new Expr.Num(1) { Span = Line(8) }]) { Span = Line(9) }, new Expr.Param("x")) { Span = Line(10) },
                new Expr.Binary(BinaryOp.Add, new Expr.Call(new Expr.Resolve("F"), [new Expr.Num(1)]), new Expr.Param("x"))),
        };
        foreach (var (label, left, right) in pairs)
        {
            AssertSameWrittenTarget(left, right, expected: true, label);
            Assert.True(LeanAstEncoder.EncodeExpr(left) == LeanAstEncoder.EncodeExpr(right), $"{label}: the Lean encodings differ");
        }
    }

    [Fact]
    public void SameWrittenTarget_ComparesEncodedExpressionFields()
    {
        static Expr R(string name) => new Expr.Resolve(name);
        static Expr N(int value) => new Expr.Num(value);
        static Expr Compare(ComparisonOp op, params Expr[] operands)
            => new Expr.Comparison(operands[0], [.. operands.Skip(1).Select(operand => new ComparisonLink(op, operand))]);

        // Change the constructor, a scalar field, a child or the length of a list. The differences here are in
        // encoder text. AliasDeclarationConverse § 9 and HP-36 exercise the Lean comparison on concrete examples.
        var differing = new (string Label, Expr Left, Expr Right)[]
        {
            ("name", R("C"), R("D")),
            ("name against parameter", R("C"), new Expr.Param("C")),
            ("parameter name", new Expr.Param("x"), new Expr.Param("y")),
            ("number", N(1), N(2)),
            ("literal kind", N(1), new Expr.StringLiteral("1")),
            ("string", new Expr.StringLiteral("a"), new Expr.StringLiteral("b")),
            ("boolean", new Expr.BoolLiteral(true), new Expr.BoolLiteral(false)),
            ("empty sequence depth", new Expr.EmptySequence(0), new Expr.EmptySequence(1)),
            ("unary operator", new Expr.Unary(UnaryOp.Minus, N(1)), new Expr.Unary(UnaryOp.Not, N(1))),
            ("unary operand", new Expr.Unary(UnaryOp.Minus, N(1)), new Expr.Unary(UnaryOp.Minus, N(2))),
            ("binary operator", new Expr.Binary(BinaryOp.Add, N(1), N(2)), new Expr.Binary(BinaryOp.Sub, N(1), N(2))),
            ("binary left", new Expr.Binary(BinaryOp.Add, N(1), N(2)), new Expr.Binary(BinaryOp.Add, N(3), N(2))),
            ("binary right", new Expr.Binary(BinaryOp.Add, N(1), N(2)), new Expr.Binary(BinaryOp.Add, N(1), N(3))),
            ("comparison first", Compare(ComparisonOp.Lt, N(1), N(2)), Compare(ComparisonOp.Lt, N(3), N(2))),
            ("comparison operator", Compare(ComparisonOp.Lt, N(1), N(2)), Compare(ComparisonOp.Le, N(1), N(2))),
            ("comparison operand", Compare(ComparisonOp.Lt, N(1), N(2)), Compare(ComparisonOp.Lt, N(1), N(3))),
            ("comparison links", Compare(ComparisonOp.Lt, N(1), N(2)), Compare(ComparisonOp.Lt, N(1), N(2), N(3))),
            ("index selector", new Expr.Index(R("X"), [N(0)]), new Expr.Index(R("X"), [N(1)])),
            ("index target", new Expr.Index(R("X"), [N(0)]), new Expr.Index(R("Y"), [N(0)])),
            ("index selector count", new Expr.Index(R("X"), [N(0)]), new Expr.Index(R("X"), [N(0), N(1)])),
            ("join left", new Expr.SequenceConstruct(N(1), N(2)), new Expr.SequenceConstruct(N(3), N(2))),
            ("join right", new Expr.SequenceConstruct(N(1), N(2)), new Expr.SequenceConstruct(N(1), N(3))),
            ("spread against operand", new Expr.SequenceSpread(R("X")), R("X")),
            ("spread operand", new Expr.SequenceSpread(R("X")), new Expr.SequenceSpread(R("Y"))),
            ("list against capture", new Expr.ListLiteral([N(1), N(2)]), new Expr.Capture([N(1), N(2)])),
            ("list order", new Expr.ListLiteral([N(1), N(2)]), new Expr.ListLiteral([N(2), N(1)])),
            ("list length", new Expr.ListLiteral([N(1)]), new Expr.ListLiteral([N(1), N(2)])),
            ("capture order", new Expr.Capture([N(1), N(2)]), new Expr.Capture([N(2), N(1)])),
            ("capture length", new Expr.Capture([N(1)]), new Expr.Capture([N(1), N(2)])),
            ("call argument", new Expr.Call(R("F"), [N(1)]), new Expr.Call(R("F"), [N(2)])),
            ("argument count", new Expr.Call(R("F"), []), new Expr.Call(R("F"), [N(1)])),
            ("callee", new Expr.Call(R("F"), [N(1)]), new Expr.Call(R("G"), [N(1)])),
            ("dot member", new Expr.DotCall(R("R"), "m"), new Expr.DotCall(R("R"), "n")),
            ("dot target", new Expr.DotCall(R("R"), "m"), new Expr.DotCall(R("S"), "m")),
            ("dot fallback", new Expr.DotCall(R("R"), "m"), new Expr.DotCall(R("R"), "m") { LexicalFallback = new Expr.Param("m") }),
            ("dot argument bundle", new Expr.DotCall(R("R"), "m"), new Expr.DotCall(R("R"), "m", OutputBundle.Empty)),
            ("dot arguments", new Expr.DotCall(R("R"), "m", [N(1)]), new Expr.DotCall(R("R"), "m", [N(2)])),
            ("dot argument count", new Expr.DotCall(R("R"), "m", []), new Expr.DotCall(R("R"), "m", [N(1)])),
        };
        foreach (var (label, left, right) in differing)
        {
            AssertSameWrittenTarget(left, right, expected: false, label);
            Assert.True(LeanAstEncoder.EncodeExpr(left) != LeanAstEncoder.EncodeExpr(right), $"{label}: the Lean encodings agree");
            // A rebuilt copy of either side is the same written target and the same encoding.
            AssertSameWrittenTarget(left, left with { }, expected: true, label + " (copy)");
            Assert.Equal(LeanAstEncoder.EncodeExpr(left), LeanAstEncoder.EncodeExpr(left with { }));
        }
    }

    [Fact]
    public void SameWrittenTarget_ModuleMarkOnACopy()
    {
        // Only internal code can change the module mark. C# keeps the block declaration on this deliberately
        // inconsistent copy. The encoder emits the tags compared by the module/shared guard in Lean.
        var body = Block(new Expr.Num(1));
        var first = new Expr.AlgorithmExpr(body);
        var copy = new Expr.AlgorithmExpr(body with { IsModuleElaborated = true });
        AssertSameWrittenTarget(first, copy, expected: true, "one declaration");
        var encoding = LeanAstEncoder.EncodeExpr(new Expr.Capture([first, copy]));
        Assert.Contains("(.shared 0)", encoding, StringComparison.Ordinal);
        Assert.Contains("(.module 0)", encoding, StringComparison.Ordinal);
    }

    [Fact]
    public void SameWrittenTarget_DecidesHostInputsThatTheLeanEncoderRefuses()
    {
        // Exercise the standalone C# comparison. Each right-hand input is outside the evaluator encoder's domain.
        // Numbers outside the Lean Int model are the next section's rows.
        var cases = new (string Label, Expr Left, Expr Right, bool Same)[]
        {
            ("grace", new Expr.Grace(new Expr.Resolve("x"), 1), new Expr.Grace(new Expr.Resolve("x"), 1), true),
            ("grace weight", new Expr.Grace(new Expr.Resolve("x"), 1), new Expr.Grace(new Expr.Resolve("x"), 2), false),
            ("native", new Expr.NativeCall("f", ["a"]), new Expr.NativeCall("f", ["a"]), true),
            ("native argument names", new Expr.NativeCall("f", ["a"]), new Expr.NativeCall("f", ["b"]), false),
            ("native name", new Expr.NativeCall("f", ["a"]), new Expr.NativeCall("g", ["a"]), false),
            ("builtin", new Expr.AlgorithmExpr(new Algorithm.Builtin(BuiltinId.count)),
                new Expr.AlgorithmExpr(new Algorithm.Builtin(BuiltinId.count)), true),
            ("builtin id", new Expr.AlgorithmExpr(new Algorithm.Builtin(BuiltinId.count)),
                new Expr.AlgorithmExpr(new Algorithm.Builtin(BuiltinId.sum)), false),
            ("negative depth", new Expr.EmptySequence(-1), new Expr.EmptySequence(-1), true),
            ("invalid unary tag", new Expr.Unary(UnaryOp.Minus, new Expr.Num(1)),
                new Expr.Unary((UnaryOp)(-1), new Expr.Num(1)), false),
            ("lone surrogate", new Expr.StringLiteral("\uD800"), new Expr.StringLiteral("\uD801"), false),
            ("control in a name", new Expr.Resolve("x\0"), new Expr.Resolve("x\0"), true),
        };
        foreach (var (label, left, right, same) in cases)
        {
            AssertSameWrittenTarget(left, right, same, label);
            Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeExpr(right));
        }
    }

    // ----- numeric literals: the stored representation (owner decision of 2026-12-08, option 2) -----------------------
    //
    // A number written in an alias target, at any depth outside a written block, or in an alias's own open target is ONE
    // literal exactly when it stores the same Decimal128 representation, all 128 bits
    // (AliasDeclarationTargets.SameLiteralRepresentation), whatever spelling or rendered text produced it. The rule
    // decides admission only: `==` still evaluates value equality. Lean's literal is an Int, so the encoder prints a
    // number in these positions only in the representation its digits parse to
    // (LeanAstEncoderTests.AliasPositionNumbers_AreEncodedOnlyInTheRepresentationTheirDigitsParseTo). Every row here that
    // tells two representations of one value apart, or holds a NaN, an infinity, a negative zero or a quantum, is
    // C#-only coverage; HP-36u/v run the encodable surface, a number inside a static target, on both engines.

    private static Decimal128 Literal(string text) => Decimal128.Parse(text, NumberStyles.Float, CultureInfo.InvariantCulture);

    private static Decimal128 FromBits(ulong upper, ulong lower = 0)
        => System.Runtime.CompilerServices.Unsafe.BitCast<UInt128, Decimal128>(new UInt128(upper, lower));

    // BID NaNs: the combination field 11111, then the signaling bit; the payload is the trailing significand.
    private static Decimal128 QuietNaN() => FromBits(0x7C00_0000_0000_0000);

    private static Decimal128 NegativeQuietNaN() => FromBits(0xFC00_0000_0000_0000);

    private static Decimal128 QuietNaNWithPayload() => FromBits(0x7C00_0000_0000_0000, 1);

    private static Decimal128 SignalingNaN() => FromBits(0x7E00_0000_0000_0000);

    /// <summary><c>R.m</c> whose dot edge falls back to the literal <paramref name="fallback"/> instead of <c>m</c>: a
    /// static target, so the walk admits it, holding a number.</summary>
    private static Expr.DotCall MemberOr(Decimal128 fallback)
        => new(new Expr.Resolve("R"), "m") { LexicalFallback = new Expr.Num(fallback) };

    private static Algorithm.Alias AliasTo(Expr target) => new(null, [], [], target);

    [Fact]
    public void SameWrittenTarget_ComparesNumbersByTheirStoredRepresentation()
    {
        // OneLiteral is the written-target verdict; ValueEqual is Decimal128 value equality, which it does not follow.
        var rows = new (string Label, Decimal128 Left, Decimal128 Right, bool OneLiteral, bool ValueEqual)[]
        {
            // One representation is one literal, whatever produced it.
            ("one value parsed twice", Literal("1"), Literal("1"), true, true),
            ("an integer conversion and its parsed digits", 1, Literal("1"), true, true),
            ("two spellings of one representation", Literal("1e3"), Literal("1E+3"), true, true),
            ("one quantum", Literal("1.0"), Literal("1.0"), true, true),
            ("negative zero, by constant and by parse", Decimal128.NegativeZero, Literal("-0"), true, true),
            ("identical NaNs", Decimal128.NaN, NegativeQuietNaN(), true, true),
            ("identical NaN payloads", QuietNaNWithPayload(), QuietNaNWithPayload(), true, true),
            ("identical signaling NaNs", SignalingNaN(), SignalingNaN(), true, true),
            ("identical infinities", Decimal128.PositiveInfinity, Decimal128.PositiveInfinity, true, true),
            // One value in two representations is two literals.
            ("quantum", Literal("1"), Literal("1.0"), false, true),
            ("rendered alike: 1000 and 1e3", Literal("1000"), Literal("1e3"), false, true),
            ("rendered alike: 10e2 and 1e3", Literal("10e2"), Literal("1e3"), false, true),
            ("zero and 0.0", Decimal128.Zero, Literal("0.0"), false, true),
            ("zero and 0e5", Decimal128.Zero, Literal("0e5"), false, true),
            ("signed zero", Decimal128.Zero, Decimal128.NegativeZero, false, true),
            ("NaN sign", QuietNaN(), NegativeQuietNaN(), false, true),
            ("NaN payload", QuietNaN(), QuietNaNWithPayload(), false, true),
            ("quiet and signaling NaN", QuietNaN(), SignalingNaN(), false, true),
            // Two values: two literals.
            ("two values", Literal("1"), Literal("2"), false, false),
            ("two fractions", Literal("1.5"), Literal("2.5"), false, false),
            ("two infinities", Decimal128.PositiveInfinity, Decimal128.NegativeInfinity, false, false),
        };
        foreach (var (label, left, right, oneLiteral, valueEqual) in rows)
        {
            AssertSameWrittenTarget(new Expr.Num(left), new Expr.Num(right), oneLiteral, label);
            Assert.True(valueEqual == left.Equals(right), $"{label}: Decimal128 value equality");
        }
    }

    [Fact]
    public void SameWrittenTarget_ComparesRepresentationsAnywhereInTheTargetButInABlock()
    {
        Expr Call(Decimal128 value) => new Expr.Call(new Expr.Resolve("F"), [new Expr.Num(value)]);
        var rows = new (string Label, Expr Left, Expr Right, bool Same)[]
        {
            ("dot edge fallback", MemberOr(1), MemberOr(Literal("1.0")), false),
            ("dot edge fallback rebuilt", MemberOr(1), MemberOr(Literal("1")), true),
            ("dot edge arguments", new Expr.DotCall(new Expr.Resolve("R"), "m", [new Expr.Num(Literal("1000"))]),
                new Expr.DotCall(new Expr.Resolve("R"), "m", [new Expr.Num(Literal("1e3"))]), false),
            ("call argument", Call(Decimal128.Zero), Call(Decimal128.NegativeZero), false),
            ("call argument NaN", Call(QuietNaN()), Call(QuietNaN()), true),
            ("index selector", new Expr.Index(new Expr.Resolve("X"), [new Expr.Num(Literal("1"))]),
                new Expr.Index(new Expr.Resolve("X"), [new Expr.Num(Literal("1.0"))]), false),
            ("nested list", new Expr.ListLiteral([new Expr.Num(1), new Expr.ListLiteral([new Expr.Num(QuietNaN())])]),
                new Expr.ListLiteral([new Expr.Num(1), new Expr.ListLiteral([new Expr.Num(NegativeQuietNaN())])]), false),
        };
        foreach (var (label, left, right, same) in rows)
            AssertSameWrittenTarget(left, right, same, label);

        // A block in a target is its declaration: a copy whose row holds another representation is the same block here.
        // (The algorithm body rule, not FWD-03, compares the copy's rows: AlgorithmDeclarationBodies.)
        var block = Block(new Expr.Num(1));
        AssertSameWrittenTarget(new Expr.DotCall(new Expr.AlgorithmExpr(block), "m"),
            new Expr.DotCall(new Expr.AlgorithmExpr(block with { Output = OutputBundle.From([new Expr.Num(Literal("1.0"))]) }), "m"),
            expected: true, "block row");

        // An alias's own open targets are compared the same way (the declaration fields).
        var opening = new Algorithm.Alias(null, [Call(1)], [], new Expr.Resolve("G"));
        Assert.Equal(AliasDeclarationField.Opens, AliasDeclarationTargets.FieldDifference(opening, opening with { Opens = [Call(Literal("1.0"))] }));
        Assert.Null(AliasDeclarationTargets.FieldDifference(opening, opening with { Opens = [Call(Literal("1"))] }));
    }

    /// <summary>The level holding <c>A</c>, <c>B</c> (a copy of <c>A</c> or a fresh alias) and <c>R = { public m = … }</c>,
    /// reading <c>A + B</c>.</summary>
    private static Expr LiteralLevel(Algorithm.Alias a, Algorithm.Alias b)
        => new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("A", a), new Property("B", b), new Property("R", FiveHolder())],
            [new Expr.Binary(BinaryOp.Add, ReadA(), new Expr.Resolve("B"))]));

    private static string ConflictMessage(string first, string conflicting)
        => SynMessage.Replace("R.m and C", $"{first} and {conflicting}", StringComparison.Ordinal);

    /// <summary>The public cases: a copy <c>B</c> of <c>A</c> (one declaration) or a fresh <c>B</c>, and the outcome.</summary>
    public static TheoryData<string> LiteralCases => new(LiteralTable.Keys);

    private static readonly Dictionary<string, (Func<Expr> Program, string Outcome)> LiteralTable = new()
    {
        // A static target holding a number: the conflict refuses the copy; one representation or a fresh identity runs.
        ["static target, copy's fallback 1 written as 1.0"] = (() =>
        {
            var a = AliasTo(MemberOr(1));
            return LiteralLevel(a, a with { Target = MemberOr(Literal("1.0")) });
        }, "illegal " + ConflictMessage("R.m", "R.m")),
        ["static target, copy's fallback 1000 written as 1e3"] = (() =>
        {
            var a = AliasTo(MemberOr(Literal("1000")));
            return LiteralLevel(a, a with { Target = MemberOr(Literal("1e3")) });
        }, "illegal " + ConflictMessage("R.m", "R.m")),
        ["static target, copy's fallback rebuilt in one representation"] = (() =>
        {
            var a = AliasTo(MemberOr(1));
            return LiteralLevel(a, a with { Target = MemberOr(Literal("1")) });
        }, "ok 10"),
        ["static target, fresh alias with the fallback 1.0"] = (() =>
            LiteralLevel(AliasTo(MemberOr(1)), AliasTo(MemberOr(Literal("1.0")))), "ok 10"),
        // A literal target, which the walk refuses as no static path: the conflict takes precedence; a pair that passes
        // FWD-03 (one representation, or a fresh identity) still reaches the walk, which refuses the program.
        ["literal target, copy's 1 written as 1.0"] = (() =>
        {
            var a = AliasTo(new Expr.Num(1));
            return LiteralLevel(a, a with { Target = new Expr.Num(Literal("1.0")) });
        }, "illegal " + ConflictMessage("(num)", "(num)")),
        ["literal target, copy's 0 written as -0"] = (() =>
        {
            var a = AliasTo(new Expr.Num(Decimal128.Zero));
            return LiteralLevel(a, a with { Target = new Expr.Num(Decimal128.NegativeZero) });
        }, "illegal " + ConflictMessage("(num)", "(num)")),
        ["literal target, copy's NaN with another payload"] = (() =>
        {
            var a = AliasTo(new Expr.Num(QuietNaN()));
            return LiteralLevel(a, a with { Target = new Expr.Num(QuietNaNWithPayload()) });
        }, "illegal " + ConflictMessage("(num)", "(num)")),
        ["literal target, copy's 1 rebuilt in one representation"] = (() =>
        {
            var a = AliasTo(new Expr.Num(1));
            return LiteralLevel(a, a with { Target = new Expr.Num(Literal("1")) });
        }, "illegal " + Evaluator.AliasTargetNotStaticPathMessage(new Expr.Num(1))),
        ["literal target, copy's identical NaN"] = (() =>
        {
            var a = AliasTo(new Expr.Num(QuietNaN()));
            return LiteralLevel(a, a with { Target = new Expr.Num(QuietNaN()) });
        }, "illegal " + Evaluator.AliasTargetNotStaticPathMessage(new Expr.Num(QuietNaN()))),
        ["literal target, fresh alias with 1.0"] = (() =>
            LiteralLevel(AliasTo(new Expr.Num(1)), AliasTo(new Expr.Num(Literal("1.0")))),
            "illegal " + Evaluator.AliasTargetNotStaticPathMessage(new Expr.Num(1))),
    };

    [Theory]
    [MemberData(nameof(LiteralCases))]
    public async Task LiteralRepresentations_DecideTheConflictOnEveryRoute(string name)
    {
        var (program, expected) = LiteralTable[name];
        foreach (var route in AllRoutes)
        {
            var (outcome, steps) = await Run(route, program());
            Assert.True(Expected(route, expected) == outcome, $"{name} on {route}: {outcome}");
            // Every refusal here precedes evaluation: nothing was charged.
            if (!expected.StartsWith("ok ", StringComparison.Ordinal) && steps is { } charged)
                Assert.True(charged == 0, $"{name} on {route} charged {charged} steps");
        }
    }

    [Fact]
    public void LiteralRepresentationRefusals_AreTheConflictOrTheWalksTargetRefusal()
    {
        // The observed diagnostics, pinned as text: the conflict names both targets by their short names, so two
        // representations of one literal print alike in it; the walk names the refused target.
        var a = AliasTo(new Expr.Num(1));
        var conflict = Assert.IsType<PreEvaluationAstViolation.AliasDeclarationConflict>(
            AlgorithmValidation.FindFirstPreEvaluationViolation(LiteralLevel(a, a with { Target = new Expr.Num(Literal("1.0")) })));
        Assert.Same(a.Target, conflict.FirstTarget);
        Assert.Equal(
            "callable aliases with targets (num) and (num) share one declaration identity in one declaring scope; "
            + "give the changed copy a fresh declaration identity (construct a new alias instead of copying one and changing its target)",
            Evaluator.AliasDeclarationConflictMessage(conflict.FirstTarget, conflict.ConflictingTarget));
        Assert.IsType<PreEvaluationAstViolation.AliasTargetNotStaticPath>(
            AlgorithmValidation.FindFirstPreEvaluationViolation(LiteralLevel(a, a with { Target = new Expr.Num(Literal("1")) })));
        Assert.Equal("callable alias target 1 is not a name or a declared member path",
            Evaluator.AliasTargetNotStaticPathMessage(new Expr.Num(1)));
    }

    [Fact]
    public void RuntimeAliasReceiver_UsesStoredLiteralRepresentation()
    {
        // The walk accepts this runtime target shape. The output leaves both aliases unused.
        static Expr Target(Decimal128 value) => new Expr.DotCall(new Expr.Num(value), "Algorithm");
        var alias = AliasTo(Target(1));
        var differentTarget = Target(Literal("1.0"));
        var conflict = Evaluator.Run(Root(alias, alias with { Target = differentTarget }, FiveHolder(), new Expr.Num(7)));
        var error = Assert.IsType<EvalError.IllegalInEval>(conflict.Error);
        Assert.Equal(Evaluator.AliasDeclarationConflictMessage(alias.Target, differentTarget), error.Reason);

        var matching = Evaluator.Run(Root(alias, alias with { Target = Target(Literal("1")) }, FiveHolder(), new Expr.Num(7)));
        Assert.Equal("ok 7", Describe(matching));
    }

    [Fact]
    public void NumericEquality_IsUnchanged()
    {
        // `==` compares values, not written representations: the written-target rule changes no evaluation.
        var source = Assert.IsType<RunResult.Success>(KatLangEngine.Run("1 == 1.0, 1000 == 1e3, 1 != 1.0, 1.0 + 2.0"));
        Assert.Equal("S[true, true, false, 3.0]", SemanticExplorerHarness.Neutral(source.Value));
        static Expr Equal(Decimal128 left, Decimal128 right)
            => new Expr.Comparison(new Expr.Num(left), [new ComparisonLink(ComparisonOp.Eq, new Expr.Num(right))]);
        var host = Evaluator.Run(new Expr.ListLiteral([Equal(Decimal128.Zero, Decimal128.NegativeZero), Equal(Literal("0"), Literal("0e5"))]));
        Assert.Equal("ok L[true, true]", Describe(host));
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
        // A fresh Resolve node with the same spelling triggers preflight. The candidate
        // comparison establishes written agreement before a context comparison is needed.
        var rebuilt = Root(b, b with { Target = new Expr.Resolve("C") }, FiveHolder(), ReadA());
        Assert.False(Agree(rebuilt));
        Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(rebuilt));

        // Conservative across levels: the exact scan then admits the tree.
        var acrossLevels = new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("A", b), new Property("L", new Algorithm.User(null, [], [],
                [new Property("A", b with { Target = new Expr.Resolve("D") })], [new Expr.Num(0)]))], [new Expr.Num(0)]));
        Assert.False(Agree(acrossLevels));
        Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(acrossLevels));
    }
}
