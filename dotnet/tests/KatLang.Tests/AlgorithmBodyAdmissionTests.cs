using System.Numerics;
using KatLang.Evaluation.Caching;
using Route = KatLang.Tests.DeclarationAdmissionTests.Route;

namespace KatLang.Tests;

/// <summary>
/// WHAT IS WRITTEN IN AN ALGORITHM, AND COMPILED PROGRAMS (THE ONE DECLARATION RULE, <see cref="WrittenDeclarations"/>;
/// RUN-07(e)). The comparison of two algorithms of one declaration identity reads their parameter and branch patterns
/// and their rows as one whole, with work linear in what the two hold however they share it. Every program the
/// evaluator receives is compared, the source engine's own compiler output included: the front end gives each
/// elaboration that changed what its source wrote an identity of its own, linked to the written declaration
/// (<see cref="FrontEndElaborations"/>, owner decision of 2026-12-09, option 2), so a compiled program holds one written
/// declaration per identity, and a host's own change of a written body stays one identity and is refused. The refusals
/// and controls of whole host-built programs, on every entry, are the rows of <see cref="DeclarationAdmissionTests"/>.
/// Lean: <c>CoreTests/DeclarationStructure.lean</c>; the differential rows are HP-42 and HP-15.
/// </summary>
public sealed class AlgorithmBodyAdmissionTests
{
    private static readonly string OutputMessage = DeclarationAdmissionTests.OutputMessage;

    private static readonly string ParametersMessage = DeclarationAdmissionTests.ParametersMessage;

    private static readonly Route[] AllRoutes = DeclarationAdmissionTests.AllRoutes;

    // ----- builders ----------------------------------------------------------------------------

    private static Expr N(int value) => new Expr.Num(value);
    private static Expr R(string name) => new Expr.Resolve(name);
    private static Expr Call(string name, params Expr[] args) => new Expr.Call(R(name), OutputBundle.From(args));
    private static Algorithm.User Body(params Expr[] rows) => new(null, [], [], [], OutputBundle.From(rows));
    private static Algorithm.User Level(IReadOnlyList<Property> properties, params Expr[] rows)
        => new(null, [], [], properties, OutputBundle.From(rows));
    private static Expr Root(IReadOnlyList<Property> properties, params Expr[] rows) => new Expr.AlgorithmExpr(Level(properties, rows));

    // ----- what is written in an algorithm ---------------------------------------------------------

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
        Assert.Null(WrittenDeclarations.Difference(f, f with { ParameterPatterns = [Parameters()] }, work));

        var body = Body(N(1));
        var family = new Algorithm.Conditional(null, [], [new CondBranch(Branch(), body)]);
        Assert.Null(WrittenDeclarations.Difference(family, family with { Branches = [new CondBranch(Branch(), body)] }, work));
        Assert.Equal(0, observations.CancellationCheckpointsOf(FrontEndCancellationCheckpoint.EvaluatorValidationBlock));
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
    /// <c>F(x) = x</c>, and Right, where <c>F(y, z) = y + z</c>, and the rows call S under each. <paramref name="right"/>
    /// gives Right its own S instead of the shared one.
    /// </summary>
    private static Algorithm.User SharedBodyGraph(Func<Algorithm.User, Algorithm.User>? right = null)
    {
        static Algorithm.User Function(string[] names, Expr row)
            => new(null, Algorithm.NormalParameters(names), [], [], OutputBundle.From([row])) { HasExplicitParameterList = true };
        var shared = Body(new Expr.Binary(BinaryOp.Add, R("F"), N(0)));
        return Level(
        [
            new("Left", Level([new("F", Function(["x"], new Expr.Param("x")), IsPublic: true), new("S", shared, IsPublic: true)], Call("S", N(5))), IsPublic: true),
            new("Right", Level([new("F", Function(["y", "z"], new Expr.Binary(BinaryOp.Add, new Expr.Param("y"), new Expr.Param("z"))), IsPublic: true),
                new("S", right?.Invoke(shared) ?? shared, IsPublic: true)], Call("S", N(5), N(6))), IsPublic: true),
        ], R("Left"), R("Right"));
    }

    private static Algorithm.User Member(Algorithm owner, string name)
        => Assert.IsType<Algorithm.User>(owner.Properties.Single(p => p.Name == name).Value);

    /// <summary>The front end's passes over <paramref name="root"/>, as the source engine runs them.</summary>
    private static Algorithm.User Compile(Algorithm.User root)
    {
        var diagnostics = new DiagnosticBag();
        var detected = ParameterDetector.DetectPrevalidated(root, diagnostics: diagnostics);
        var elaborated = PropertyExposureResolver.Resolve(ImplicitArgumentResolver.ResolvePrevalidated(detected, diagnostics: diagnostics));
        Assert.Equal(0, diagnostics.ReportedCount);
        return Assert.IsType<Algorithm.User>(elaborated);
    }

    private static void AssertHoldsTheRule(Algorithm root)
        => Assert.Null(WrittenDeclarations.FindConflict(new Expr.AlgorithmExpr(root)));

    /// <summary>
    /// The front end's passes over <paramref name="root"/>, as the source engine runs them, with the one declaration rule
    /// asserted of the program it receives and of what EVERY pass publishes: a program that holds the rule compiles to
    /// one that holds it, whichever of its occurrences a pass elaborates.
    /// </summary>
    private static Algorithm.User CompileHoldingTheRule(Algorithm.User root)
    {
        AssertHoldsTheRule(root);
        var diagnostics = new DiagnosticBag();
        var detected = ParameterDetector.DetectPrevalidated(root, diagnostics: diagnostics);
        AssertHoldsTheRule(detected.Root);
        var resolved = ImplicitArgumentResolver.ResolvePrevalidated(detected, diagnostics: diagnostics);
        AssertHoldsTheRule(resolved);
        var elaborated = Assert.IsType<Algorithm.User>(PropertyExposureResolver.Resolve(resolved));
        AssertHoldsTheRule(elaborated);
        Assert.Equal(0, diagnostics.ReportedCount);
        return elaborated;
    }

    /// <summary>
    /// <paramref name="root"/> on every public prebuilt-AST route, and on the source engine's own evaluation entries,
    /// synchronous and asynchronous, as <see cref="KatLangEngine"/> calls them: the outcome of each.
    /// </summary>
    private static async Task<List<(string Entry, string Outcome)>> RunEverywhere(Algorithm.User root)
    {
        var program = new Expr.AlgorithmExpr(root);
        var outcomes = new List<(string, string)>();
        foreach (var route in AllRoutes)
            outcomes.Add((route.ToString(), (await DeclarationAdmissionTests.Run(route, program)).Outcome));
        var engineRuns = new (string Entry, EvalResult<Evaluator.CountedRootProgramResult> Run)[]
        {
            ("engine", Evaluator.RunCountedWithTopLevelProperties(program, [], new RunScopedZeroArgPropertyResultCache())),
            ("engine async", await Evaluator.RunCountedWithTopLevelPropertiesAsync(program, [], new RunScopedAsyncZeroArgPropertyResultCache())),
        };
        foreach (var (entry, run) in engineRuns)
            outcomes.Add((entry, run.IsError ? "error " + run.Error : "atoms " + string.Join(", ", run.Value.Output.Value.ToHostAtoms())));
        return outcomes;
    }

    /// <summary>The program is admitted everywhere (<see cref="RunEverywhere"/>) and gives <paramref name="atoms"/>.</summary>
    private static async Task AssertAdmittedEverywhere(string name, Algorithm.User root, string outcome, params int[] atoms)
    {
        foreach (var (entry, actual) in await RunEverywhere(root))
        {
            var expected = Enum.TryParse<Route>(entry, out var route)
                ? DeclarationAdmissionTests.Expected(route, outcome)
                : "atoms " + string.Join(", ", atoms.Select(atom => (Decimal128)atom));
            Assert.True(expected == actual, $"{name} on {entry}: expected '{expected}', got '{actual}'");
        }
    }

    /// <summary>
    /// ONE DECLARATION, ONE WRITTEN BODY IN COMPILED PROGRAMS (owner decision of 2026-12-09, option 2): the shared body
    /// elaborates to <c>S(x)</c> under Left and <c>S(y, z)</c> under Right. Detection leaves <c>F + 0</c> as written in
    /// both regions, so both keep the written declaration there; implicit-argument resolution changes the body in each,
    /// so each elaboration receives a declaration identity of its own, linked to the one written declaration
    /// (<see cref="DeclarationIdentity.Written"/>), which the static structure reads, and every intermediate holds the
    /// one declaration rule.
    /// </summary>
    [Fact]
    public void DifferingElaborations_OfASharedBody_HoldTheirOwnIdentities_OfOneWrittenDeclaration()
    {
        var input = SharedBodyGraph();
        var written = Member(Member(input, "Left"), "S").Declaration!;
        Assert.False(written.IsElaboration);
        var diagnostics = new DiagnosticBag();
        var detected = ParameterDetector.DetectPrevalidated(input, diagnostics: diagnostics);
        var (detectedLeft, detectedRight) = (Member(Member(detected.Root, "Left"), "S"), Member(Member(detected.Root, "Right"), "S"));
        Assert.NotSame(detectedLeft, detectedRight);
        Assert.Same(written, detectedLeft.Declaration);
        Assert.Same(written, detectedRight.Declaration);
        AssertHoldsTheRule(detected.Root);

        var resolved = ImplicitArgumentResolver.ResolvePrevalidated(detected, diagnostics: diagnostics);
        var elaborated = PropertyExposureResolver.Resolve(resolved);
        Assert.Equal(0, diagnostics.ReportedCount);
        foreach (var root in new[] { resolved, elaborated })
        {
            var (left, right) = (Member(Member(root, "Left"), "S"), Member(Member(root, "Right"), "S"));
            Assert.Equal(DeclarationField.Parameters, WrittenDeclarations.Difference(left, right));
            Assert.NotSame(left.Declaration, right.Declaration);
            foreach (var elaboration in new[] { left, right })
            {
                Assert.True(elaboration.Declaration!.IsElaboration);
                Assert.Same(written, elaboration.Declaration.Written);
            }

            Assert.Same(OpenProviderIdentity.DeclarationOf(left), OpenProviderIdentity.DeclarationOf(right));
            AssertHoldsTheRule(root);
        }

        // The input is the host's own and keeps its one written declaration.
        Assert.Same(written, Member(Member(input, "Right"), "S").Declaration);
        Assert.Same(written, Member(Member(input, "Left"), "S").Declaration);
    }

    /// <summary>
    /// Elaborations whose written bodies agree share one identity: under two levels whose <c>F</c> takes one argument
    /// <c>x</c>, the shared <c>S = F + 0</c> becomes <c>S(x) = F(x) + 0</c> in both, so the two elaborations, distinct
    /// objects of distinct regions, hold ONE elaboration identity of the written declaration.
    /// </summary>
    [Fact]
    public async Task AgreeingElaborations_OfASharedBody_ShareOneIdentity()
    {
        static Algorithm.User Unary(Expr row)
            => new(null, Algorithm.NormalParameters(["x"]), [], [], OutputBundle.From([row])) { HasExplicitParameterList = true };
        var shared = Body(new Expr.Binary(BinaryOp.Add, R("F"), N(0)));
        var input = Level(
        [
            new("Left", Level([new("F", Unary(new Expr.Param("x")), IsPublic: true), new("S", shared, IsPublic: true)], Call("S", N(5))), IsPublic: true),
            new("Right", Level([new("F", Unary(new Expr.Binary(BinaryOp.Mul, new Expr.Param("x"), N(2))), IsPublic: true),
                new("S", shared, IsPublic: true)], Call("S", N(5))), IsPublic: true),
        ], R("Left"), R("Right"));

        var compiled = CompileHoldingTheRule(input);
        var (left, right) = (Member(Member(compiled, "Left"), "S"), Member(Member(compiled, "Right"), "S"));
        Assert.NotSame(left, right);
        Assert.Null(WrittenDeclarations.Difference(left, right));
        Assert.Same(left.Declaration, right.Declaration);
        Assert.True(left.Declaration!.IsElaboration);
        Assert.Same(shared.Declaration, left.Declaration.Written);
        await AssertAdmittedEverywhere("agreeing", compiled, "ok S[5, 10]", 5, 10);
    }

    /// <summary>
    /// What a pass does not elaborate stays as written beside its elaboration of the same algorithm. One body, the row
    /// <c>x</c>, is the root's property <c>S</c> and a declaration of the root's host-supplied parent scope: the passes
    /// elaborate the root's occurrence to <c>S(x) = x</c> and never the parent's. The elaboration changed its source's
    /// written body, so it receives an identity of its own and the parent's occurrence keeps the written one. The root
    /// returns 5, as it did before compiled programs were judged.
    /// </summary>
    [Fact]
    public async Task BodyKeptAsWrittenByAHostParent_AndElaboratedUnderTheRoot_HoldsOneBodyPerIdentity()
    {
        var shared = Body(R("x"));
        var parent = new ScopeCtx(null, [], [new Property("Original", shared)]);
        var input = new Algorithm.User(parent, [], [], [new Property("S", shared)], OutputBundle.From([N(5)]));

        var compiled = CompileHoldingTheRule(input);
        var elaboration = Member(compiled, "S");
        Assert.Same(shared, Assert.Single(compiled.Parent!.Properties).Value);
        Assert.Equal(DeclarationField.Parameters, WrittenDeclarations.Difference(shared, elaboration));
        Assert.False(shared.Declaration!.IsElaboration);
        Assert.True(elaboration.Declaration!.IsElaboration);
        Assert.Same(shared.Declaration, elaboration.Declaration.Written);
        await AssertAdmittedEverywhere("host parent", compiled, "ok 5", 5);
    }

    /// <summary>
    /// The root is identified like every other elaboration. The body <c>F + 0</c> is the root, under a host-supplied
    /// parent scope whose <c>F</c> takes one argument, and that scope keeps the same body as written beside it: the
    /// ROOT is the occurrence whose body changes (its formula needs an input), so the root receives the identity and
    /// the parent's occurrence keeps the written one. The run reports the root's missing input (Q-42), never a
    /// declaration conflict.
    /// </summary>
    [Fact]
    public async Task RootKeptAsWrittenByItsHostParent_IsIdentifiedLikeEveryOtherElaboration()
    {
        static Algorithm.User Unary()
            => new(null, Algorithm.NormalParameters(["x"]), [], [], OutputBundle.From([new Expr.Param("x")])) { HasExplicitParameterList = true };
        var body = Body(new Expr.Binary(BinaryOp.Add, R("F"), N(0)));
        var parent = new ScopeCtx(null, [], [new Property("F", Unary()), new Property("Original", body)]);

        var compiled = CompileHoldingTheRule(body with { Parent = parent });
        Assert.Same(body, compiled.Parent!.Properties.Single(p => p.Name == "Original").Value);
        Assert.Equal(DeclarationField.Parameters, WrittenDeclarations.Difference(body, compiled));
        Assert.False(body.Declaration!.IsElaboration);
        Assert.True(compiled.Declaration!.IsElaboration);
        Assert.Same(body.Declaration, compiled.Declaration.Written);
        foreach (var (entry, outcome) in await RunEverywhere(compiled))
            Assert.True(outcome.Contains("unresolvedImplicitParams", StringComparison.OrdinalIgnoreCase), $"root on {entry}: {outcome}");
    }

    /// <summary>
    /// A root held again below itself with OTHER own declarations is the host's own change, not an elaboration: the
    /// body <c>F + 0</c> whose <c>F</c> takes one argument is copied into a root whose <c>F</c> is 3 and which declares
    /// the original as <c>S</c>. The two are one identity with different own declarations, so the front end keeps the
    /// one identity and every route refuses the program, compiled or not, before evaluation.
    /// </summary>
    [Fact]
    public async Task RootHeldAgainBelowItself_WithOtherDeclarations_IsTheHostsChange_AndIsRefused()
    {
        static Algorithm.User Unary()
            => new(null, Algorithm.NormalParameters(["x"]), [], [], OutputBundle.From([new Expr.Param("x")])) { HasExplicitParameterList = true };
        var body = new Algorithm.User(null, [], [], [new Property("F", Unary())], OutputBundle.From([new Expr.Binary(BinaryOp.Add, R("F"), N(0))]));
        var input = body with { Properties = [new Property("F", Body(N(3))), new Property("S", body)] };
        Assert.Equal(DeclarationField.Declarations, WrittenDeclarations.Difference(input, body));

        var compiled = Compile(input);
        Assert.Same(body.Declaration, compiled.Declaration);
        Assert.Same(body.Declaration, Member(compiled, "S").Declaration);
        foreach (var root in new[] { input, compiled })
        {
            Assert.IsType<PreEvaluationAstViolation.DeclarationConflict>(
                AlgorithmValidation.FindFirstPreEvaluationViolation(new Expr.AlgorithmExpr(root)));
            foreach (var route in AllRoutes)
            {
                var (outcome, steps) = await DeclarationAdmissionTests.Run(route, new Expr.AlgorithmExpr(root));
                Assert.StartsWith("illegal algorithms that share one declaration identity differ in ", outcome, StringComparison.Ordinal);
                if (steps is { } charged)
                    Assert.Equal(0, charged);
            }
        }
    }

    /// <summary>
    /// The synthetic helpers of an assignment deconstruction are elaborations too. In <c>a, b = 1, 2</c> the target
    /// <c>a</c> is a body whose one row calls a helper block, and detection rewrites the helper's output row. With the
    /// raw body kept as written by a host parent beside its elaboration under the root, the helper receives an identity
    /// of its own, and so does <c>a</c>, whose row now holds another block: a body that holds a block the pass gave
    /// another identity is a changed body.
    /// </summary>
    [Fact]
    public async Task DeconstructionHelpers_KeptAsWrittenByAHostParent_AreIdentifiedWhenElaborated()
    {
        static Algorithm.User Helper(Algorithm.User target)
            => Assert.IsType<Algorithm.User>(Assert.IsType<Expr.AlgorithmExpr>(Assert.IsType<Expr.Call>(Assert.Single(target.Output)).Function).Algorithm);
        var raw = Parser.ParseSyntax("a, b = 1, 2\na + b");
        Assert.False(raw.HasErrors);
        var shared = Assert.IsType<Algorithm.User>(raw.Root);
        var (target, helper) = (Member(shared, "a"), Helper(Member(shared, "a")));
        Assert.NotNull(helper.AssignmentDeconstructionTarget);
        var parent = new ScopeCtx(null, [], [new Property("Original", shared)]);
        var input = new Algorithm.User(parent, [], [], [new Property("S", shared)], OutputBundle.From([R("S")]));

        var compiled = CompileHoldingTheRule(input);
        var elaboratedTarget = Member(Member(compiled, "S"), "a");
        var elaboratedHelper = Helper(elaboratedTarget);
        Assert.Equal(DeclarationField.Output, WrittenDeclarations.Difference(helper, elaboratedHelper));
        Assert.True(elaboratedHelper.Declaration!.IsElaboration);
        Assert.Same(helper.Declaration, elaboratedHelper.Declaration.Written);
        Assert.Equal(DeclarationField.Output, WrittenDeclarations.Difference(target, elaboratedTarget));
        Assert.True(elaboratedTarget.Declaration!.IsElaboration);
        Assert.Same(target.Declaration, elaboratedTarget.Declaration.Written);
        await AssertAdmittedEverywhere("deconstruction helper", compiled, "ok 3", 3);
    }

    /// <summary>
    /// A parsed program without a deferred branch holds each declaration once and each pass elaborates it once, so the
    /// passes give no identity and compare nothing, however much they change its bodies (inferred and lifted parameters,
    /// forwarding, an assignment deconstruction, a clause family, an inline block) and whether or not it loads one module
    /// at two sites: the module's root is then reached by two paths, and each pass still elaborates the module once. A
    /// deferred branch's body is elaborated twice, and only what is changed there receives one
    /// (<c>DeclarationAdmissionTests.EveryBlockTheViewChanged_HoldsAnElaborationIdentity_SharedWithAnAgreeingMaterialization</c>).
    /// </summary>
    [Fact]
    public async Task ParsedProgramsWithoutADeferredBranch_ReceiveNoElaborationIdentity()
    {
        static void AssertWrittenIdentitiesOnly(string source, Algorithm.User root)
        {
            var seen = new HashSet<object>(ReferenceEqualityComparer.Instance) { root };
            var pending = new Stack<object>([root]);
            var algorithms = 0;
            while (pending.TryPop(out var node))
            {
                if (node is Algorithm { Declaration: { } declaration })
                {
                    algorithms++;
                    Assert.False(declaration.IsElaboration, source);
                }

                for (var index = 0; AstStructuralPreflight.TryGetChild(node, index, out var child); index++)
                    if (seen.Add(child)) pending.Push(child);
            }

            Assert.True(algorithms > 0, source);
            AssertHoldsTheRule(root);
        }

        foreach (var source in new[]
                 {
                     "S = a + b\nS(1, 2)",
                     "F(x) = x\nS = F + 0\nS(5)",
                     "G(p, q) = p * q\nA(p, q) = G\nA(2, 3)",
                     "a, *rest = 1, 2, 3\na + rest.count",
                     "F(0) = 1\nF(n) = n * F(n - 1)\nF(5)",
                     "Outer(v) = {\n    Inner = v + 1\n    Inner * 2\n}\nOuter(3)",
                     "Twice(f, x) = f(f(x))\nTwice({ y + 1 }, 5)",
                 })
        {
            var compiled = FrontEndPipeline.Process(source);
            Assert.Empty(compiled.Diagnostics);
            AssertWrittenIdentitiesOnly(source, compiled.ElaboratedRoot);
        }

        const string twice = "M1 = load('https://katlang.org/lib.kat')\nM2 = load('https://katlang.org/lib.kat')\nM1.Inc(1) + M2.Inc(2)";
        var loaded = await FrontEndPipeline.ProcessAsync(twice, new RunOptions
        {
            DownloadCode = (_, _) => ValueTask.FromResult("public Inc(x) = x + Step\nStep = 1\n"),
        });
        Assert.Empty(loaded.Diagnostics);
        AssertWrittenIdentitiesOnly(twice, loaded.ElaboratedRoot);
    }

    /// <summary>A list of comparison links that counts its position reads: the unit of a body comparison's work.</summary>
    private sealed class CountedLinks(int width) : IReadOnlyList<ComparisonLink>
    {
        private readonly ComparisonLink _link = new(ComparisonOp.Eq, new Expr.Num(1));

        public int Reads { get; private set; }
        public int Count => width;
        public ComparisonLink this[int index]
        {
            get
            {
                Reads++;
                return _link;
            }
        }

        public IEnumerator<ComparisonLink> GetEnumerator() => Enumerable.Repeat(_link, width).GetEnumerator();
        System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();
    }

    /// <summary>
    /// Identifying an elaboration costs work linear in its body, however the body shares its rows (the SHARED-DAG
    /// guarantee): a shared body of N rows that are ONE row object, a comparison chain of N links, is elaborated under two
    /// regions. Comparing the two bodies row by row would read the N links once per row, N * N reads per comparison; the
    /// body is compared as one whole instead (<see cref="WrittenDeclarations.Difference"/>), by the front end
    /// and by admission alike, so the reads of the whole detection, and of the admission scan of what it publishes, grow
    /// by the same amount each time N doubles.
    /// </summary>
    [Fact]
    public void IdentifyingElaborations_OfRowsThatShareOneComparison_IsLinearInTheBody()
    {
        static (int Detection, int Admission) Reads(int rows)
        {
            var links = new CountedLinks(rows);
            var row = new Expr.Comparison(R("V"), links);
            var shared = Body([.. Enumerable.Repeat<Expr>(row, rows)]);
            Algorithm.User Holder(int value) => Level([new("V", Body(N(value))), new("S", shared)], N(0));
            var root = Level([new("Left", Holder(1)), new("Right", Holder(2))], N(5));
            var diagnostics = new DiagnosticBag();
            var detected = ParameterDetector.DetectPrevalidated(root, diagnostics: diagnostics);
            Assert.Equal(0, diagnostics.ReportedCount);
            var detection = links.Reads;
            // The two regions' elaborations are two algorithms of one declaration, which the admission scan compares.
            Assert.NotSame(Member(Member(detected.Root, "Left"), "S"), Member(Member(detected.Root, "Right"), "S"));
            AssertHoldsTheRule(detected.Root);
            return (detection, links.Reads - detection);
        }

        var (small, medium, large) = (Reads(8), Reads(16), Reads(32));
        foreach (var (name, a, b, c) in new[]
                 {
                     ("detection", small.Detection, medium.Detection, large.Detection),
                     ("admission", small.Admission, medium.Admission, large.Admission),
                 })
        {
            Assert.True(b - a > 0, $"{name}: {a}, {b}, {c}");
            Assert.True(c - b == 2 * (b - a), $"{name}: reads grow linearly with the rows: {a}, {b}, {c}");
            Assert.True(c <= 16 * 32, $"{name}: at most a few reads per link: {c}");
        }

        // The comparison itself, two bodies of N rows over one N-link row each: each side reads its links for ONE row.
        foreach (var rows in new[] { 8, 16, 32 })
        {
            var (one, other) = (new CountedLinks(rows), new CountedLinks(rows));
            var source = Body([.. Enumerable.Repeat<Expr>(new Expr.Comparison(N(0), one), rows)]);
            var copy = source with { Output = OutputBundle.From([.. Enumerable.Repeat<Expr>(new Expr.Comparison(N(0), other), rows)]) };
            Assert.True(WrittenDeclarations.Same(source, copy));
            Assert.InRange(one.Reads + other.Reads, 2 * rows, 4 * rows);
        }
    }

    [Theory]
    [InlineData(8)]
    [InlineData(32)]
    public void DetectionComparesARebuiltRowOnceAcrossHostParentViews(int size)
    {
        var originalLinks = new CountedLinks(size);
        var rebuiltLinks = new CountedLinks(size);
        var original = Body(new Expr.Comparison(N(0), originalLinks));
        var rebuilt = new Expr.Comparison(N(0), rebuiltLinks);
        var members = new List<Property> { new("Original", original) };
        for (var index = 0; index < size; index++)
            members.Add(new($"View{index}", original with { Output = [rebuilt] }));
        var root = Body(N(5)) with { Parent = new ScopeCtx(null, [], members) };

        var diagnostics = new DiagnosticBag();
        _ = ParameterDetector.DetectPrevalidated(root, diagnostics: diagnostics);
        Assert.Equal(0, diagnostics.ReportedCount);
        // Only two comparison nodes exist. Rechecking both nodes for each host view costs 4 * size² reads.
        Assert.InRange(originalLinks.Reads + rebuiltLinks.Reads, 2 * size, 16 * size);
    }

    [Fact]
    public void CollectingBodyConflictsChecksSharedUnequalRowsForEachDeclaration()
    {
        var firstRow = N(1);
        var otherRow = N(2);
        var a = Body(firstRow);
        var b = Body(firstRow);
        var root = Level([
            new("A", a), new("ChangedA", a with { Output = [otherRow] }),
            new("B", b), new("ChangedB", b with { Output = [otherRow] }),
        ], N(5));

        var conflicts = WrittenDeclarations.ConflictingDeclarations(root);
        Assert.NotNull(conflicts);
        Assert.True(conflicts.SetEquals([a.Declaration!, b.Declaration!]));
    }

    /// <summary>
    /// The compiled witness is admitted on every route and gives (5, 11): the source engine's evaluation entry
    /// (<see cref="DeclarationAdmissionTests.Route.TopLevel"/>, the funnel <see cref="KatLangEngine.Run"/>
    /// evaluates through) and every public prebuilt-AST route, synchronous and asynchronous. So are a copy of its root
    /// and a re-rooted copy, a new host root that holds the compiled program as a declaration: admission reads the
    /// identities the front end gave, never where a root came from.
    /// </summary>
    [Fact]
    public async Task CompiledSharedBody_IsAdmittedOnEveryRoute_AsAreItsCopies()
    {
        var elaborated = CompileHoldingTheRule(SharedBodyGraph());
        var programs = new (string Name, Algorithm.User Root)[]
        {
            ("compiled", elaborated),
            ("copy", elaborated with { }),
            ("re-rooted", Level([new("P", elaborated, IsPublic: true)], R("P"))),
        };
        foreach (var (name, root) in programs)
            await AssertAdmittedEverywhere(name, root, "ok S[5, 11]", 5, 11);
    }

    /// <summary>
    /// A host change of a written body is no elaboration. When Right holds a <c>with</c> copy of S that writes
    /// <c>F + 1</c> under S's declaration, the front end keeps the one identity, and every route refuses the compiled
    /// program as it refuses the input (HP-15). Its fresh-declaration twin, a newly constructed S, gives (5, 12).
    /// </summary>
    [Fact]
    public async Task HostBodyChange_ThroughTheFrontEnd_IsStillRefused_AndItsFreshTwinIsAdmitted()
    {
        var plusOne = OutputBundle.From([new Expr.Binary(BinaryOp.Add, R("F"), N(1))]);
        var copied = Compile(SharedBodyGraph(shared => shared with { Output = plusOne }));
        var (left, right) = (Member(Member(copied, "Left"), "S"), Member(Member(copied, "Right"), "S"));
        Assert.Same(left.Declaration, right.Declaration);
        Assert.False(left.Declaration!.IsElaboration);
        var fresh = Compile(SharedBodyGraph(_ => new Algorithm.User(null, [], [], [], plusOne)));
        foreach (var route in AllRoutes)
        {
            Assert.Equal("illegal " + ParametersMessage, (await DeclarationAdmissionTests.Run(route, new Expr.AlgorithmExpr(copied))).Outcome);
            Assert.Equal(DeclarationAdmissionTests.Expected(route, "ok S[5, 12]"),
                (await DeclarationAdmissionTests.Run(route, new Expr.AlgorithmExpr(fresh))).Outcome);
        }
    }

    /// <summary>
    /// A host change that a pass computes anew does not survive the passes. The exposure pass classifies every member
    /// itself (its exposure kind and the ancestor parameters it requires) and keeps no classification a host wrote, so
    /// two forms of one declaration whose member M differs only in its classification are refused as submitted, and
    /// compile to ONE written declaration, which every route admits.
    /// </summary>
    [Fact]
    public async Task AHostChangeOfAMembersClassification_IsComputedAnewByTheExposurePass()
    {
        var member = Body(N(1));
        var owner = Level([new("M", member)], new Expr.Binary(BinaryOp.Add, R("M"), N(0)));
        var reclassified = owner with { Properties = [new("M", member, IsPublic: false, PropertyExposure.LocalOnlyConditionalAlgorithm)] };
        var submitted = Level([new("A", owner), new("B", reclassified)], R("A"), R("B"));
        Assert.StartsWith("algorithms that share one declaration identity differ in their own declarations; ",
            Assert.IsType<EvalError.IllegalInEval>(Evaluator.Run(new Expr.AlgorithmExpr(submitted)).Error).Reason, StringComparison.Ordinal);

        var compiled = Compile(submitted);
        var (a, b) = (Member(compiled, "A"), Member(compiled, "B"));
        Assert.Same(a.Declaration, b.Declaration);
        Assert.Equal(PropertyExposure.Exported, a.Properties.Single().Exposure);
        Assert.Equal(PropertyExposure.Exported, b.Properties.Single().Exposure);
        AssertHoldsTheRule(compiled);
        foreach (var route in AllRoutes)
            Assert.Equal(DeclarationAdmissionTests.Expected(route, "ok S[1, 1]"),
                (await DeclarationAdmissionTests.Run(route, new Expr.AlgorithmExpr(compiled))).Outcome);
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
            var (outcome, steps) = await DeclarationAdmissionTests.Run(route, new Expr.AlgorithmExpr(parsed));
            Assert.Equal("illegal " + OutputMessage, outcome);
            if (steps is { } charged)
                Assert.Equal(0, charged);
        }
    }

    /// <summary>
    /// The hand-written Lean fixtures of <c>CoreTests/DeclarationStructure.lean</c> are the encoder's output: given the
    /// encoder's identities, <c>opensWitness</c> is the generated <c>hp_42a</c> and <c>bodyWitness</c> the generated
    /// <c>hp_42b</c> (the artifact is current: <c>HostParentDifferentialTests</c>). So the fixtures that replace only the
    /// two identities change nothing else of the C# graph's encoding.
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
        // The encoder's own identities are refused for the open lists, as HP-42a is in C#; so is every other marking.
        Assert.Contains("#guard refusedWith (opensWitness (.sharedView 4 3) (.sharedView 4 4)) (.declarationConflict .opens)", fixtures, StringComparison.Ordinal);
        Assert.Contains("#guard refusedWith (opensWitness (.sharedView 4 3) (.sharedView 4 3)) (.declarationConflict .opens)", fixtures, StringComparison.Ordinal);
        Assert.Contains("\"refused: " + DeclarationAdmissionTests.OpensMessage + "\"", fixtures.Replace("\" ++\n    \"", "", StringComparison.Ordinal), StringComparison.Ordinal);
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
