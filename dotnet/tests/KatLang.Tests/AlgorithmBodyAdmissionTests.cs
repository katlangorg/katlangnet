using System.Numerics;
using System.Text.RegularExpressions;
using KatLang.Evaluation.Caching;
using Route = KatLang.Tests.AliasDeclarationConflictAdmissionTests.Route;

namespace KatLang.Tests;

/// <summary>
/// THE DECLARATION STRUCTURE RULES (owner decision of 2026-12-08, option 4) at the public admission of a host-submitted
/// program. The ALGORITHM BODY RULE: within one program, one standalone algorithm declaration
/// (<see cref="Algorithm.Declaration"/>) denotes one written body, so a <c>with</c> copy that keeps the declaration and
/// changes its parameters, its output rows or its branches is refused before evaluation
/// (<see cref="AlgorithmDeclarationBodies"/>), with a message telling the host author to construct the changed copy anew.
/// The witness: <c>A</c> returns 10 and <c>B</c>, a copy of <c>A</c>, returns 20. Before the rule both engines returned
/// <c>(10, 20)</c> while every identity the evaluator builds from <c>B</c>'s declaration named <c>A</c>'s. A fresh
/// <c>B</c> still gives <c>(10, 20)</c>. The OWNER VIEW OPEN RULE needs no C# check: C# distinguishes the views of one
/// declaration by their component lists, and the encoder writes one view token per view, so a copy that opens another
/// target is another view in both engines (HP-42a); Lean refuses a raw tree that claims one view for two open lists
/// (<c>CoreTests/DeclarationStructure.lean</c>). Every variant runs on every prebuilt-AST route of
/// <see cref="AliasDeclarationConflictAdmissionTests"/>. Lean: <c>declarationStructureViolation?</c>; the differential rows
/// are HP-42 and HP-15.
/// </summary>
public sealed class AlgorithmBodyAdmissionTests
{
    /// <summary>The refusal of B's output rows, word for word the Lean <c>algorithmBodyConflictMessage .output</c>
    /// (<c>CoreTests/DeclarationStructure.lean</c> pins the same text).</summary>
    private const string OutputMessage =
        "algorithms that share one declaration identity differ in their output rows; one algorithm declaration must "
        + "denote one written body: give the changed copy a fresh declaration identity (construct a new algorithm "
        + "instead of copying one and changing its output rows)";

    private static readonly Route[] AllRoutes = AliasDeclarationConflictAdmissionTests.AllRoutes;

    // ----- witnesses ---------------------------------------------------------------------------

    private static Expr N(int value) => new Expr.Num(value);
    private static Expr R(string name) => new Expr.Resolve(name);
    private static Expr Call(string name, params Expr[] args) => new Expr.Call(R(name), OutputBundle.From(args));
    private static Algorithm.User Body(params Expr[] rows) => new(null, [], [], [], OutputBundle.From(rows));
    private static Algorithm.User Level(IReadOnlyList<Property> properties, params Expr[] rows)
        => new(null, [], [], properties, OutputBundle.From(rows));
    private static Expr Root(IReadOnlyList<Property> properties, params Expr[] rows) => new Expr.AlgorithmExpr(Level(properties, rows));

    /// <summary><c>A = 10</c> and its record copy <c>B = 20</c> (one declaration), or a newly constructed <c>B</c>.</summary>
    private static (Algorithm.User A, Algorithm.User B) Witness(bool fresh)
    {
        var a = Body(N(10));
        return (a, fresh ? Body(N(20)) : a with { Output = OutputBundle.From([N(20)]) });
    }

    public static TheoryData<string> Variants => new(VariantTable.Keys);

    /// <summary>The program for a copied or fresh <c>B</c>, and the admitted (fresh) outcome.</summary>
    private static readonly Dictionary<string, (Func<bool, Expr> Program, string Fresh)> VariantTable = new()
    {
        ["bare A, B"] = (fresh => { var (a, b) = Witness(fresh); return Root([new("A", a), new("B", b)], R("A"), R("B")); }, "ok S[10, 20]"),
        ["A(), B()"] = (fresh => { var (a, b) = Witness(fresh); return Root([new("A", a), new("B", b)], Call("A"), Call("B")); }, "ok S[10, 20]"),
        // B is declared but only A is read: the rule judges the program, not what a run reads.
        ["A alone"] = (fresh => { var (a, b) = Witness(fresh); return Root([new("A", a), new("B", b)], R("A")); }, "ok 10"),
        // B declared in a nested level.
        ["nested B"] = (fresh =>
        {
            var (a, b) = Witness(fresh);
            return Root([new("A", a), new("L", Level([new("B", b)], R("B")))], R("A"), R("L"));
        }, "ok S[10, 20]"),
        // Inside an activation of F(y).
        ["in F"] = (fresh =>
        {
            var (a, b) = Witness(fresh);
            var body = new Algorithm.User(null, Algorithm.NormalParameters(["y"]), [], [new("A", a), new("B", b)], OutputBundle.From([R("A"), R("B")]))
            {
                HasExplicitParameterList = true,
            };
            return Root([new("A", a), new("F", body)], Call("F", N(1)));
        }, "ok S[10, 20]"),
        // B is a member of the pre-wired host level of an opened block, whose public Run reads it.
        ["host level B"] = (fresh =>
        {
            var (a, b) = Witness(fresh);
            var opened = new Algorithm.User(new ScopeCtx(null, [], [new Property("B", b)]), [], [],
                [new Property("Run", Body(R("B")), IsPublic: true)], OutputBundle.Empty);
            return new Expr.AlgorithmExpr(new Algorithm.User(null, [], [new Expr.AlgorithmExpr(opened)], [new("A", a)],
                OutputBundle.From([R("A"), R("Run")])));
        }, "ok S[10, 20]"),
        // B is a clause family's branch body.
        ["branch body B"] = (fresh =>
        {
            var (a, b) = Witness(fresh);
            var family = new Algorithm.Conditional(null, [], [new CondBranch(new Pattern.LitInt(0), b)]);
            return Root([new("A", a), new("K", family)], R("A"), Call("K", N(0)));
        }, "ok S[10, 20]"),
    };

    // ----- the refusal --------------------------------------------------------------------------

    [Theory]
    [MemberData(nameof(Variants))]
    public async Task CopiedBodyChange_IsRefusedAtAdmissionOnEveryRoute(string variant)
    {
        foreach (var route in AllRoutes)
        {
            var (outcome, steps) = await AliasDeclarationConflictAdmissionTests.Run(route, VariantTable[variant].Program(false));
            Assert.True("illegal " + OutputMessage == outcome, $"{variant} on {route}: {outcome}");
            // Refused before evaluation: nothing was charged, so nothing was evaluated or published.
            if (steps is { } charged)
                Assert.True(charged == 0, $"{variant} on {route} charged {charged} steps");
        }
    }

    [Theory]
    [MemberData(nameof(Variants))]
    public async Task FreshDeclaration_IsAdmittedOnEveryRoute(string variant)
    {
        var (program, fresh) = VariantTable[variant];
        foreach (var route in AllRoutes)
        {
            var (outcome, _) = await AliasDeclarationConflictAdmissionTests.Run(route, program(true));
            Assert.True(AliasDeclarationConflictAdmissionTests.Expected(route, fresh) == outcome, $"{variant} on {route}: {outcome}");
        }
    }

    [Fact]
    public void Refusal_IsTheValidationViolation_WithItsPublicError()
    {
        var program = VariantTable["bare A, B"].Program(false);
        var violation = Assert.IsType<PreEvaluationAstViolation.AlgorithmBodyConflict>(AlgorithmValidation.FindFirstPreEvaluationViolation(program));
        Assert.Equal((AlgorithmBodyField.Output, false), (violation.Field, violation.FirstIsFamily));
        var result = Evaluator.Run(program);
        var error = Assert.IsType<EvalError.IllegalInEval>(result.Error);
        Assert.Equal(OutputMessage, error.Reason);
        Assert.Null(error.Span);
        var publicError = KatLangError.FromEvalError(result.Error);
        Assert.Equal(KatLangErrorCode.IllegalInEval, publicError.Code);
        Assert.Equal("Illegal in eval: " + OutputMessage, publicError.Message);
    }

    [Fact]
    public void Refusal_NamesTheFirstDifferingPart()
    {
        static string Message(Expr program) => Assert.IsType<EvalError.IllegalInEval>(Evaluator.Run(program).Error).Reason;

        // The parameters before the rows: G(y) = y + 1 differs from F(x) = x in both.
        var f = new Algorithm.User(null, Algorithm.NormalParameters(["x"]), [], [], OutputBundle.From([new Expr.Param("x")]));
        var g = f with
        {
            ParameterPatterns = Algorithm.NormalParameters(["y"]),
            Output = OutputBundle.From([new Expr.Binary(BinaryOp.Add, new Expr.Param("y"), N(1))]),
        };
        Assert.StartsWith("algorithms that share one declaration identity differ in their parameters; ",
            Message(Root([new("F", f), new("G", g)], Call("F", N(1)), Call("G", N(1)))));
        Assert.EndsWith("instead of copying one and changing its parameters)",
            Message(Root([new("F", f), new("G", g)], Call("F", N(1)))));

        // A clause family's branches.
        var family = new Algorithm.Conditional(null, [], [new CondBranch(new Pattern.LitInt(0), Body(N(10))), new CondBranch(new Pattern.Bind("x"), Body(N(20)))]);
        var changed = family with { Branches = [new CondBranch(new Pattern.Bind("x"), Body(N(30)))] };
        var branches = Root([new("F", family), new("G", changed)], Call("F", N(0)));
        Assert.Equal(
            "algorithms that share one declaration identity differ in their branches; one algorithm declaration must denote one "
            + "written body: give the changed copy a fresh declaration identity (construct a new algorithm instead of copying "
            + "one and changing its branches)",
            Message(branches));
        var violation = Assert.IsType<PreEvaluationAstViolation.AlgorithmBodyConflict>(AlgorithmValidation.FindFirstPreEvaluationViolation(branches));
        Assert.Equal((AlgorithmBodyField.Branches, true), (violation.Field, violation.FirstIsFamily));

        // A branch whose pattern changed while its body stayed the same declaration.
        var repatterned = family with { Branches = [new CondBranch(new Pattern.LitInt(1), family.Branches[0].Body), family.Branches[1]] };
        Assert.StartsWith("algorithms that share one declaration identity differ in their branches; ",
            Message(Root([new("F", family), new("G", repatterned)], Call("F", N(0)))));
    }

    [Fact]
    public void FirstConflictInTraversalOrder_IsReported()
    {
        static string Message(Expr program) => Assert.IsType<EvalError.IllegalInEval>(Evaluator.Run(program).Error).Reason;
        var f = new Algorithm.User(null, Algorithm.NormalParameters(["x"]), [], [], OutputBundle.From([new Expr.Param("x")]));
        var parameters = f with { ParameterPatterns = Algorithm.NormalParameters(["y"]) };
        var (a, b) = Witness(fresh: false);
        Expr Program(bool rowsFirst) => new Expr.ListLiteral(rowsFirst
            ? [Root([new("A", a), new("B", b)], R("A")), Root([new("F", f), new("G", parameters)], N(0))]
            : [Root([new("F", f), new("G", parameters)], N(0)), Root([new("A", a), new("B", b)], R("A"))]);
        Assert.Equal(OutputMessage, Message(Program(rowsFirst: true)));
        Assert.StartsWith("algorithms that share one declaration identity differ in their parameters; ", Message(Program(rowsFirst: false)));

        // Within one level: the first algorithm of the declaration and the first later one that disagrees with it.
        var level = Root([new("A", a), new("C", a with { }), new("B", b), new("D", a with { Output = OutputBundle.From([N(30)]) })], R("A"));
        Assert.Equal(OutputMessage, Message(level));
    }

    [Fact]
    public void Refusal_FollowsTheAliasDeclarationRule_AndPrecedesTheValidationWalk()
    {
        static EvalError.IllegalInEval Refusal(Expr program) => Assert.IsType<EvalError.IllegalInEval>(Evaluator.Run(program).Error);
        var (a, b) = Witness(fresh: false);

        // FWD-03 first: two aliases of one declaration with different targets in the same program.
        var alias = new Algorithm.Alias(null, [], [], R("A"));
        var aliases = Root([new("A", a), new("B", b), new("P", alias), new("Q", alias with { Target = R("B") })], R("A"));
        Assert.IsType<PreEvaluationAstViolation.AliasDeclarationConflict>(AlgorithmValidation.FindFirstPreEvaluationViolation(aliases));
        Assert.StartsWith("callable aliases with targets A and B ", Refusal(aliases).Reason, StringComparison.Ordinal);

        // The walk after: an explicit parameter list without output and an alias whose target is no static path.
        var noOutput = new Algorithm.User(null, Algorithm.NormalParameters(["x"]), [], [], []) { HasExplicitParameterList = true };
        var walk = new Expr.ListLiteral([new Expr.AlgorithmExpr(noOutput),
            Root([new("Bad", new Algorithm.Alias(null, [], [], N(1)))], N(0)),
            Root([new("A", a), new("B", b)], R("A"))]);
        Assert.IsType<PreEvaluationAstViolation.AlgorithmBodyConflict>(AlgorithmValidation.FindFirstPreEvaluationViolation(walk));
        Assert.Equal(OutputMessage, Refusal(walk).Reason);
    }

    // ----- controls: one body under one declaration ---------------------------------------------

    [Fact]
    public async Task RepeatedBody_IsAdmitted()
    {
        var a = Body(N(10));
        // One object twice, an unchanged copy, and a copy whose rows are rebuilt as written.
        foreach (var second in new Algorithm[] { a, a with { }, a with { Output = OutputBundle.From([N(10)]) } })
        {
            foreach (var route in AllRoutes)
                Assert.Equal(AliasDeclarationConflictAdmissionTests.Expected(route, "ok S[10, 10]"),
                    (await AliasDeclarationConflictAdmissionTests.Run(route, Root([new("A", a), new("B", second)], R("A"), R("B")))).Outcome);
        }
    }

    [Fact]
    public void DecimalLiteralRepresentation_IsPartOfTheWrittenBody()
    {
        var shortLiteral = new Expr.Num(Decimal128.Parse("1.5", System.Globalization.CultureInfo.InvariantCulture));
        var longLiteral = new Expr.Num(Decimal128.Parse("1.50", System.Globalization.CultureInfo.InvariantCulture));
        var a = Body(new Expr.DotCall(shortLiteral, "string", null));
        var b = Body(new Expr.DotCall(longLiteral, "string", null));
        var fresh = Evaluator.Run(Root([new("A", a), new("B", b)], R("A"), R("B")));
        Assert.False(fresh.IsError);
        Assert.Collection(Assert.IsType<Result.SequenceValue>(fresh.Value).Items,
            item => Assert.Equal("1.5", Assert.IsType<Result.Str>(item).Value),
            item => Assert.Equal("1.50", Assert.IsType<Result.Str>(item).Value));
        var refused = Evaluator.Run(Root([new("A", a), new("B", a with { Output = b.Output })], R("A"), R("B")));
        Assert.Equal(OutputMessage, Assert.IsType<EvalError.IllegalInEval>(refused.Error).Reason);
    }

    [Fact]
    public void RebuiltSharedPatternGraphs_AreComparedByDistinctPairs()
    {
        static ParameterPattern Parameters()
        {
            ParameterPattern item = new CaptureParameterPattern("x");
            for (var depth = 0; depth < 16; depth++)
                item = new ListValueParameterPattern([item, item]);
            return item;
        }

        static Pattern Branch()
        {
            Pattern item = new Pattern.LitInt(1);
            for (var depth = 0; depth < 16; depth++)
                item = new Pattern.ListValue([item, item]);
            return item;
        }

        var observations = new FrontEndTraversalObservations();
        using var cancellation = new CancellationTokenSource();
        var work = new ValidationWork(observations, cancellation.Token);
        var f = Body(N(1)) with { ParameterPatterns = [Parameters()] };
        Assert.Null(AlgorithmDeclarationBodies.BodyDifference(f, f with { ParameterPatterns = [Parameters()] }, work));

        var body = Body(N(1));
        var family = new Algorithm.Conditional(null, [], [new CondBranch(Branch(), body)]);
        Assert.Null(AlgorithmDeclarationBodies.BodyDifference(family, family with { Branches = [new CondBranch(Branch(), body)] }, work));
        Assert.Equal(0, observations.CancellationCheckpointsOf(FrontEndCancellationCheckpoint.EvaluatorValidationBlock));
    }

    [Fact]
    public async Task ViewParentAndSourceChanges_KeepTheBody()
    {
        // A reads P and Q from its own declarations or its parent; every copy changes something that is not its body.
        var span = new SourceSpan(new SourcePosition(2, 1), new SourcePosition(2, 3));
        var a = new Algorithm.User(null, [], [], [new Property("P", Body(N(1)))],
            OutputBundle.From([new Expr.Binary(BinaryOp.Add, R("P"), R("Q"))]));
        var copies = new (string Name, Algorithm Copy, string Expected)[]
        {
            ("own declarations", a with { Properties = [new Property("P", Body(N(2)))] }, "ok S[11, 12]"),
            ("opens", a with { Opens = [R("Lib")] }, "ok S[11, 11]"),
            ("pre-wired parent", a with { Parent = new ScopeCtx(null, [], [new Property("Q", Body(N(100)))]) }, "ok S[11, 11]"),
            ("row positions", a with { Output = OutputBundle.From([new Expr.Binary(BinaryOp.Add, new Expr.Resolve("P") { Span = span }, R("Q"))]) }, "ok S[11, 11]"),
        };
        foreach (var (name, copy, expected) in copies)
        {
            var program = Root([new("A", a), new("B", copy), new("Q", Body(N(10))), new("Lib", Level([new("Z", Body(N(0)), IsPublic: true)]))],
                R("A"), R("B"));
            Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(program));
            foreach (var route in AllRoutes)
                Assert.True(AliasDeclarationConflictAdmissionTests.Expected(route, expected)
                    == (await AliasDeclarationConflictAdmissionTests.Run(route, program)).Outcome, $"{name} on {route}");
        }
    }

    [Fact]
    public async Task OneBodyUnderTwoOwners_ReturnsTwoResults()
    {
        // One algorithm runs under different parents and returns different results: S = V under V = 10 and V = 20.
        var s = Body(R("V"));
        var program = Root([new("A", Level([new("V", Body(N(10))), new("S", s)], R("S"))),
            new("B", Level([new("V", Body(N(20))), new("S", s)], R("S")))], R("A"), R("B"));
        foreach (var route in AllRoutes)
            Assert.Equal(AliasDeclarationConflictAdmissionTests.Expected(route, "ok S[10, 20]"),
                (await AliasDeclarationConflictAdmissionTests.Run(route, program)).Outcome);
    }

    [Fact]
    public void ArgumentsAreNoPartOfTheBody()
    {
        // One algorithm called with different arguments returns different results.
        var f = new Algorithm.User(null, Algorithm.NormalParameters(["x"]), [], [], OutputBundle.From([new Expr.Param("x")]));
        var result = Evaluator.RunFlat(Root([new("F", f), new("G", f with { })], Call("F", N(1)), Call("G", N(2))));
        Assert.False(result.IsError, result.IsError ? result.Error.ToString() : null);
        Assert.Equal([(Decimal128)1, (Decimal128)2], result.Value);
    }

    // ----- compiler output -----------------------------------------------------------------------

    /// <summary>
    /// One written body that two binding regions reach (SHARED-GRAPH-1): <c>S = F + 0</c> is shared by Left, where
    /// <c>F(x) = x</c>, and Right, where <c>F(y, z) = y + z</c>, and the rows call S under each.
    /// </summary>
    private static Algorithm.User SharedBodyGraph()
    {
        static Algorithm.User Function(string[] names, Expr row)
            => new(null, Algorithm.NormalParameters(names), [], [], OutputBundle.From([row])) { HasExplicitParameterList = true };
        var shared = Body(new Expr.Binary(BinaryOp.Add, R("F"), N(0)));
        return Level(
        [
            new("Left", Level([new("F", Function(["x"], new Expr.Param("x")), IsPublic: true), new("S", shared, IsPublic: true)], Call("S", N(5))), IsPublic: true),
            new("Right", Level([new("F", Function(["y", "z"], new Expr.Binary(BinaryOp.Add, new Expr.Param("y"), new Expr.Param("z"))), IsPublic: true),
                new("S", shared, IsPublic: true)], Call("S", N(5), N(6))), IsPublic: true),
        ], R("Left"), R("Right"));
    }

    private static Algorithm.User Member(Algorithm owner, string name)
        => Assert.IsType<Algorithm.User>(owner.Properties.Single(p => p.Name == name).Value);

    /// <summary>
    /// One written body reached in two binding regions elaborates to <c>S(x)</c> and <c>S(y, z)</c> under one
    /// declaration. The source engine's internal route accepts these generated differences. The public prebuilt-AST
    /// route checks the submitted tree even when it carries the compiler publication.
    /// </summary>
    [Fact]
    public async Task FrontEndElaboration_IsAdmitted_OnlyOnTheCompilerOutputRoute()
    {
        var diagnostics = new DiagnosticBag();
        var detected = ParameterDetector.DetectPrevalidated(SharedBodyGraph(), diagnostics: diagnostics);
        var elaborated = PropertyExposureResolver.Resolve(ImplicitArgumentResolver.ResolvePrevalidated(detected, diagnostics: diagnostics));
        Assert.Equal(0, diagnostics.ReportedCount);
        var (left, right) = (Member(Member(elaborated, "Left"), "S"), Member(Member(elaborated, "Right"), "S"));
        Assert.Same(left.Declaration, right.Declaration);
        Assert.Equal(AlgorithmBodyField.Parameters, AlgorithmDeclarationBodies.BodyDifference(left, right));

        var program = new Expr.AlgorithmExpr(elaborated);
        var result = Evaluator.RunCountedWithTopLevelProperties(program, [], new RunScopedZeroArgPropertyResultCache(),
            compilerOutput: true);
        var asyncResult = await Evaluator.RunCountedWithTopLevelPropertiesAsync(program, [], new RunScopedAsyncZeroArgPropertyResultCache(),
            compilerOutput: true);
        foreach (var run in new[] { result, asyncResult })
        {
            Assert.False(run.IsError, run.IsError ? run.Error.ToString() : null);
            Assert.Equal([(Decimal128)5, (Decimal128)11], run.Value.Output.Value.ToHostAtoms());
        }

        foreach (var root in new[] { elaborated, ((Algorithm.User)elaborated) with { } })
            Assert.StartsWith("algorithms that share one declaration identity differ in their parameters; ",
                Assert.IsType<EvalError.IllegalInEval>(Evaluator.RunFlat(new Expr.AlgorithmExpr(root)).Error).Reason, StringComparison.Ordinal);
    }

    /// <summary>
    /// Compiler output is the root the front end COMPLETED, the one its completed lookup publication names as the unit's
    /// entry (<see cref="ElaboratedPrograms"/>). Cancellation while exposure seals the publication makes it unusable.
    /// </summary>
    [Fact]
    public void CompilerOutput_IsTheRootAUsableCompletedPublicationNames()
    {
        var diagnostics = new DiagnosticBag();
        var detected = ParameterDetector.DetectPrevalidated(SharedBodyGraph(), diagnostics: diagnostics);
        var resolved = ImplicitArgumentResolver.ResolvePrevalidated(detected, diagnostics: diagnostics);
        Assert.Equal(0, diagnostics.ReportedCount);
        Assert.Equal(AlgorithmBodyField.Parameters,
            AlgorithmDeclarationBodies.BodyDifference(Member(Member(resolved, "Left"), "S"), Member(Member(resolved, "Right"), "S")));
        Assert.True(ElaboratedPrograms.Holds(new Expr.AlgorithmExpr(resolved)));
        Assert.False(ElaboratedPrograms.Holds(new Expr.AlgorithmExpr(((Algorithm.User)resolved) with { })));

        using var cancellation = new CancellationTokenSource();
        var observer = new FrontEndTraversalObservations
        {
            StageObserver = (name, begin) => { if (name == "retarget-and-seal" && begin) cancellation.Cancel(); },
        };
        Assert.Throws<OperationCanceledException>(() => PropertyExposureResolver.Resolve(resolved, observer, cancellationToken: cancellation.Token));
        Assert.True(resolved.CompletedStructure!.Facts.IsFailed);
        Assert.False(ElaboratedPrograms.Holds(new Expr.AlgorithmExpr(resolved)));
    }

    [Fact]
    public void ParsedSource_IsAdmitted_AndAHostBodyChangeOfItIsRefused()
    {
        var parsed = SourceProvenance.ParseValid("F(x) = x + 1\nG = F\nF(1), G(2)").Root;
        var result = Evaluator.RunFlat(new Expr.AlgorithmExpr(parsed));
        Assert.False(result.IsError, result.IsError ? result.Error.ToString() : null);
        Assert.Equal([(Decimal128)2, (Decimal128)3], result.Value);

        // The host adds H, a copy of the parsed F that returns x + 2 under F's declaration.
        var f = Assert.IsType<Algorithm.User>(parsed.Properties.Single(p => p.Name == "F").Value);
        var edited = parsed with
        {
            Properties = [.. parsed.Properties, new Property("H", f with { Output = OutputBundle.From([new Expr.Binary(BinaryOp.Add, new Expr.Param("x"), N(2))]) })],
        };
        Assert.StartsWith("algorithms that share one declaration identity differ in their output rows; ",
            Assert.IsType<EvalError.IllegalInEval>(Evaluator.RunFlat(new Expr.AlgorithmExpr(edited)).Error).Reason, StringComparison.Ordinal);
    }

    [Fact]
    public async Task ParsedSource_WithAnInPlaceHostEdit_IsJudgedAtAdmission()
    {
        var parsed = SourceProvenance.ParseValid("A = 10\nA").Root;
        var properties = Assert.IsAssignableFrom<IList<Property>>(parsed.Properties);
        var a = Assert.IsType<Algorithm.User>(properties.Single(p => p.Name == "A").Value);
        properties.Add(new("B", a with { Output = OutputBundle.From([N(20)]) }));

        foreach (var route in AllRoutes)
        {
            var (outcome, steps) = await AliasDeclarationConflictAdmissionTests.Run(route, new Expr.AlgorithmExpr(parsed));
            Assert.Equal("illegal " + OutputMessage, outcome);
            if (steps is { } charged)
                Assert.Equal(0, charged);
        }
    }

    // ----- the owner view open rule: C# views and the encoder's view tokens ----------------------

    [Fact]
    public void TwoOpenListsOfOneDeclaration_AreTwoViews_InTheEngineAndTheEncoding()
    {
        static Algorithm.User Lib(int value) => Level([new("X", Body(N(value)), IsPublic: true)]);
        var g = new Algorithm.User(null, [], [R("L")], [], OutputBundle.From([R("X")]));
        Expr Program(Algorithm h) => Root([new("L", Lib(10)), new("R", Lib(20)), new("G", g), new("H", h)], R("G"), R("H"));

        // H opens R: a second view of G's declaration, (10, 20), with two view tokens of one declaration.
        var opened = Program(g with { Opens = [R("R")] });
        var result = Evaluator.RunFlat(opened);
        Assert.False(result.IsError, result.IsError ? result.Error.ToString() : null);
        Assert.Equal([(Decimal128)10, (Decimal128)20], result.Value);
        var views = ViewTokens(LeanAstEncoder.EncodeExpr(opened), "L", "R");
        Assert.Equal(views.L.Declaration, views.R.Declaration);
        Assert.NotEqual(views.L.View, views.R.View);

        // H is an unchanged copy: one view, (10, 10), with one identity.
        var same = LeanAstEncoder.EncodeExpr(Program(g with { }));
        var opensOfL = Regex.Matches(same, @"\(Algorithm\.withDeclarationId \(some \(([^()]*)\)\) \(alg \[\] \[\.resolve ""L""\]").Select(m => m.Groups[1].Value).ToArray();
        Assert.Equal(2, opensOfL.Length);
        Assert.Equal(opensOfL[0], opensOfL[1]);
    }

    private static ((string Declaration, string View) L, (string Declaration, string View) R) ViewTokens(string encoded, string first, string second)
    {
        (string, string) Token(string target)
        {
            var match = Regex.Match(encoded, $@"\(some \(\.sharedView (\d+) (\d+)\)\) \(alg \[\] \[\.resolve ""{target}""\]");
            Assert.True(match.Success, $"no view of the owner opening {target} in {encoded}");
            return (match.Groups[1].Value, match.Groups[2].Value);
        }

        return (Token(first), Token(second));
    }

    /// <summary>
    /// The hand-written Lean fixtures of <c>CoreTests/DeclarationStructure.lean</c> are the encoder's output: given the
    /// encoder's identities, <c>opensWitness</c> is the generated <c>hp_42a</c> and <c>bodyWitness</c> the generated
    /// <c>hp_42b</c> (the artifact is current: <c>HostParentDifferentialTests</c>). So the fixture that replaces only the
    /// second view token, and the unmarked one, change nothing else of the C# graph's encoding.
    /// </summary>
    [Fact]
    public void LeanFixtures_AreTheEncodersOutputOfHp42()
    {
        var lean = FindLeanDirectory();
        var generated = File.ReadAllText(Path.Combine(lean, "CoreTests", "HostParentDifferential.lean")).ReplaceLineEndings("\n");
        var fixtures = File.ReadAllText(Path.Combine(lean, "CoreTests", "DeclarationStructure.lean")).ReplaceLineEndings("\n");
        static string Definition(string text, string header)
        {
            var start = text.IndexOf(header + "\n  ", StringComparison.Ordinal);
            Assert.True(start >= 0, header);
            start += header.Length + 3;
            return text[start..text.IndexOf('\n', start)];
        }

        Assert.Equal(Definition(generated, "def hp_42a : Expr :="),
            Definition(fixtures, "def opensWitness (g h : PropertyIdentity) : Expr :=")
                .Replace("(some g)", "(some (.sharedView 4 3))", StringComparison.Ordinal)
                .Replace("(some h)", "(some (.sharedView 4 4))", StringComparison.Ordinal));
        Assert.Equal(Definition(generated, "def hp_42b : Expr :="),
            Definition(fixtures, "def bodyWitness (a b : PropertyIdentity) : Expr :=")
                .Replace("(some a)", "(some (.shared 0))", StringComparison.Ordinal)
                .Replace("(some b)", "(some (.shared 0))", StringComparison.Ordinal));
        Assert.Contains("#guard refusedWith (opensWitness (.sharedView 4 3) (.sharedView 4 3)) (.ownerOpensConflict \"sharedView 4 3\")", fixtures, StringComparison.Ordinal);
        // The refusal text the Lean guard pins, its string concatenations joined, is the C# message.
        Assert.Contains("\"refused: " + OutputMessage + "\"", fixtures.Replace("\" ++\n    \"", "", StringComparison.Ordinal), StringComparison.Ordinal);
    }

    private static string FindLeanDirectory()
    {
        for (var current = new DirectoryInfo(AppContext.BaseDirectory); current is not null; current = current.Parent)
        {
            var candidate = Path.Combine(current.FullName, "lean");
            if (File.Exists(Path.Combine(candidate, "CoreTests.lean")))
                return candidate;
        }

        throw new InvalidOperationException("lean/CoreTests.lean was not found above the test output directory.");
    }
}
