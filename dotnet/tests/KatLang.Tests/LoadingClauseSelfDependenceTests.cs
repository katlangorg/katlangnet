using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using KatLang.Semantics;

namespace KatLang.Tests;

/// <summary>
/// A LOADING CLAUSE WHOSE OWN TEXT LEAVES AN INFERENCE UNDECIDED (PAR-03, MOD-10). A1 admission refuses every body whose
/// implicit parameters are statically self-dependent, so in an admitted unit every structural fact is conclusive. The
/// provisional body of a loading clause is resolved without being admitted: its refusal waits with every other verdict of
/// the clause, because the clause may never be selected and its module may declare the very name that decides the
/// inference. So such a program parses and loads nothing; the clause runs when its module supplies the name, and is
/// refused with the diagnostics eager compilation reports when it does not. While the clause waits, an undecided fact is
/// the answer an unresolved name gives (<c>StaticStructureOperation.UndecidedIsAnAnswer</c>), and the rest of its body is
/// resolved and charged as usual.
/// <para>The clauses are the reported program and the smallest forms of the four programs of the test-literal corpus whose
/// replay as the body of a loading clause made <see cref="Parser.ParseAsync(string, RunOptions?)"/> throw an internal
/// exception (numbers 399, 21490, 22959 and 26549).</para>
/// </summary>
public class LoadingClauseSelfDependenceTests
{
    private const string ModuleUrl = "https://mods.test/a.kat";
    private const string InnerUrl = "https://mods.test/b.kat";
    private const string Directive = "open '" + ModuleUrl + "'";

    /// <summary>A module that declares none of the names the clauses leave open.</summary>
    private const string Unrelated = "public Other = 1";

    /// <summary>A body A1 refuses: its definition, its undecided names, and the definition's position, if it has one.</summary>
    private readonly record struct Refused(string Definition, string Names, SourceSpan? Span = null)
    {
        public (DiagnosticCode Code, string Message, SourceSpan? Span) Report => (DiagnosticCode.SelfDependentInferredParameters,
            $"Cannot infer parameters for '{Definition}' because their classification is circular ({Names}). "
            + "Declare the parameters explicitly or remove the circular dependency.", Span);
    }

    /// <summary>
    /// The body of <c>H(h)</c> below its <c>open</c> line; what A1 refuses in it; where its error is positioned; a module
    /// that decides the inference, if one can; and the value the clause then has (none where the decided clause fails).
    /// </summary>
    private sealed record Clause(string Body, Refused[] Refusals, SourceSpan Position, string? DecidingModule = null, string? Value = null);

    private static readonly Dictionary<string, Clause> Clauses = new()
    {
        ["reported"] = new("""
                P1 = { K = x.Algorithm
                    K.x }
                P1
            """,
            [new("P1", "x", new SourceSpan(4, 5, 4, 7)), new("K", "x", new SourceSpan(4, 12, 4, 13))], new SourceSpan(4, 5, 4, 7),
            DecidingModule: "public x = 5"),
        ["corpus 399"] = new("""
                L2 = { public n = { m = 1 } }
                {
                    R = C
                    C = {
                        n = 1
                        m
                    }
                    N = {
                        open L2
                        S = n
                    }
                    R.n + N.S.m
                }
            """,
            [new("<anonymous>", "n, m"), new("C", "m", new SourceSpan(7, 9, 7, 10))], new SourceSpan(18, 1, 18, 5),
            "public m = 4", "2"),
        ["corpus 21490"] = new("""
                X = { public e = { e = 1 } }
                {
                    N = {
                        open X
                        A = e
                    }
                    Cp
                    Cp = e
                    N.A.e
                }
            """,
            [new("<anonymous>", "e"), new("Cp", "e", new SourceSpan(11, 9, 11, 11))], new SourceSpan(15, 1, 15, 5),
            "public e = 4", "(4, 1)"),
        ["corpus 22959"] = new("""
                Lib2 = { y = 1 }
                {
                    R = C
                    C = {
                        T = Lib2
                        y
                    }
                    R.T.y
                }
            """,
            [new("<anonymous>", "T, y"), new("C", "y", new SourceSpan(7, 9, 7, 10))], new SourceSpan(14, 1, 14, 5),
            "public y = 4", "1"),
        ["corpus 26549"] = new("""
                {
                    R = C1
                    C1 = {
                        b = 1
                        Cb
                    }
                    Cb = b
                    R.b
                }
            """,
            [new("<anonymous>", "b"), new("Cb", "b", new SourceSpan(10, 9, 10, 11))], new SourceSpan(14, 1, 14, 5),
            "public b = 4", "1"),
        // Every name this body infers is decided, and only their ORDER is not: W's, behind P's self-dependence.
        ["undecided order"] = new("""
                L = { public m = P.R }
                L2 = { public n = { public m = 1
                        public w = 2
                        0 } }
                P = {
                    public R = C
                    C = {
                        open L
                        public n = 1
                        m
                    }
                    N = {
                        open L2
                        public S = n
                        0
                    }
                    W = { w + N.S.w }
                    R.n + N.S.m
                }
                5
            """,
            [new("P", "n, m", new SourceSpan(8, 5, 8, 6))], new SourceSpan(8, 5, 8, 6)),
    };

    public static TheoryData<string> Names => [.. Clauses.Keys];

    public static TheoryData<string> DecidableNames => [.. Clauses.Where(static clause => clause.Value.DecidingModule is not null).Select(static clause => clause.Key)];

    private static string Program(string body, int argument, string directive = Directive)
        => $"H(0) = 42\nH(h) = {{\n    {directive}\n{body}\n}}\nH({argument})";

    /// <summary>Serves one text per URL and counts the fetches.</summary>
    private sealed class ModuleHost(string module, string inner = Unrelated, HostOperations? operations = null)
    {
        private int _fetches;

        public int Fetches => Volatile.Read(ref _fetches);

        public RunOptions Options => new()
        {
            AllowedHosts = ["mods.test"],
            HostOperations = operations,
            DownloadCode = (url, _) =>
            {
                Interlocked.Increment(ref _fetches);
                return ValueTask.FromResult(url == ModuleUrl ? module : inner);
            },
        };
    }

    private static (DiagnosticCode Code, string Message, SourceSpan? Span)[] Reports(IEnumerable<Diagnostic> diagnostics)
        => [.. diagnostics.Select(static diagnostic => (diagnostic.Code, diagnostic.Message, diagnostic.Span))];

    /// <summary>A parsed tree on the asynchronous route, or on the async twin an async-capable property cache forces.</summary>
    private static async Task<EvalResult<Result>> Run(Algorithm.User root, bool forcedTwin)
    {
        var tree = new Expr.AlgorithmExpr(root);
        if (!forcedTwin) return await Evaluator.RunAsync(tree);
        var (result, budget) = await Evaluator.RunCountedObservedAsync(tree, zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache());
        Assert.True(budget.IsAsynchronousRun);
        return result.IsError ? EvalResult<Result>.Err(result.Error) : EvalResult<Result>.Ok(result.Value.Value);
    }

    /// <summary>The synchronous evaluator cannot await a module: it refuses the tree before evaluating anything.</summary>
    private static void AssertSynchronousRouteRefuses(Algorithm.User root, ModuleHost host)
    {
        var refused = Assert.Throws<InvalidOperationException>(() => Evaluator.Run(new Expr.AlgorithmExpr(root)));
        Assert.StartsWith("The program contains conditional branches whose module dependencies load on demand", refused.Message, StringComparison.Ordinal);
        Assert.Equal(0, host.Fetches);
    }

    /// <summary>The refusal of a selected clause, which names every refused body and is positioned like any materialization's.</summary>
    private static void AssertRefused(EvalResult<Result> result, IEnumerable<Refused> refusals, SourceSpan position, string? module = null)
    {
        Assert.True(result.IsError);
        var failure = Assert.IsType<EvalError.ModuleRegionMaterializationFailed>(result.Error.UnwrapContext());
        var prefix = module is null ? "" : $"[while loading {module}] ";
        Assert.Equal(refusals.Select(r => (r.Report.Code, prefix + r.Report.Message, r.Report.Span)), Reports(failure.Diagnostics));
        var origin = module is null ? null : new RelatedModuleLocation(module, null, null);
        Assert.All(failure.Diagnostics, d => Assert.Equal(origin, d.RelatedModule));
        var error = KatLangError.FromEvalError(result.Error);
        Assert.Equal((KatLangErrorCode.SelfDependentInferredParameters, position), (error.Code, error.Span));
    }

    private static string Display(EvalResult<Result> result)
    {
        Assert.False(result.IsError, result.IsError ? KatLangError.FromEvalError(result.Error).Message : null);
        return SixRouteAgreement.Neutral(result.Value);
    }

    /// <summary>
    /// A clause nothing selects: the program parses, its editor model is built, and it runs to the other clause's value on
    /// every route, with nothing loaded and nothing reported.
    /// </summary>
    [Theory]
    [MemberData(nameof(Names))]
    public async Task NeverSelected_ParsesAndRunsWithoutLoadingAnything(string name)
    {
        var source = Program(Clauses[name].Body, argument: 0);
        var host = new ModuleHost(Unrelated);

        var parsed = await SourceProvenance.ParseValidAsync(source, host.Options);
        Assert.NotNull(SemanticModelBuilder.Build(await Parser.ParseAsync(source, host.Options)));
        AssertSynchronousRouteRefuses(parsed.Root, host);
        foreach (var forcedTwin in new[] { false, true })
            Assert.Equal("42", Display(await Run(parsed.Root, forcedTwin)));
        Assert.Equal("42", Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(source, host.Options)).ToDisplayString());

        Assert.Equal(0, host.Fetches);
    }

    /// <summary>
    /// Selected, with a module that decides nothing: the clause is refused, on every route and at every selection, with the
    /// diagnostics the same text reports before anything runs when it loads no module. One fetch serves every selection.
    /// </summary>
    [Theory]
    [MemberData(nameof(Names))]
    public async Task Selected_ReportsWhatEagerCompilationReports(string name)
    {
        var clause = Clauses[name];
        var eager = Parser.Parse(Program(clause.Body, argument: 1, directive: ""));
        Assert.Equal(clause.Refusals.Select(static refused => refused.Report), Reports(eager.Diagnostics));

        var source = Program(clause.Body, argument: 1);
        foreach (var forcedTwin in new[] { false, true })
        {
            var host = new ModuleHost(Unrelated);
            var parsed = await SourceProvenance.ParseValidAsync(source, host.Options);
            AssertSynchronousRouteRefuses(parsed.Root, host);
            for (var selection = 0; selection < 3; selection++)
            {
                AssertRefused(await Run(parsed.Root, forcedTwin), clause.Refusals, clause.Position);
                Assert.Equal(1, host.Fetches);
            }
        }

        var engine = new ModuleHost(Unrelated);
        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(source, engine.Options)).Errors);
        Assert.Equal((KatLangErrorCode.SelfDependentInferredParameters, clause.Position), (error.Code, error.Span));
        Assert.Equal(1, engine.Fetches);
    }

    /// <summary>
    /// Selected, with a module that declares the name the inference waits for: the clause is admitted and runs, with the
    /// outcome of the same text over a local library. This is why nothing may be reported before the module is loaded.
    /// </summary>
    [Theory]
    [MemberData(nameof(DecidableNames))]
    public async Task Selected_WithAModuleThatDecidesTheInference_RunsTheClause(string name)
    {
        var clause = Clauses[name];
        var local = KatLangEngine.Run(Program(clause.Body, argument: 1, directive: "open Decides") + "\nDecides = { " + clause.DecidingModule + " }");
        var host = new ModuleHost(clause.DecidingModule!);
        var source = Program(clause.Body, argument: 1);

        var loaded = await KatLangEngine.RunAsync(source, host.Options);

        Assert.Equal(1, host.Fetches);
        if (clause.Value is null)
        {
            // This module's `x` is a number, which `x.Algorithm` refuses: the decided clause runs, and fails as it does over the library.
            var expected = Assert.Single(Assert.IsType<RunResult.EvalFailure>(local).Errors);
            var actual = Assert.Single(Assert.IsType<RunResult.EvalFailure>(loaded).Errors);
            Assert.Equal(KatLangErrorCode.TypeMismatch, actual.Code);
            Assert.Equal((expected.Code, expected.Span, expected.Message), (actual.Code, actual.Span, actual.Message));
        }
        else
        {
            Assert.Equal(clause.Value, Assert.IsType<RunResult.Success>(local).ToDisplayString());
            Assert.Equal(clause.Value, Assert.IsType<RunResult.Success>(loaded).ToDisplayString());
        }

        foreach (var forcedTwin in new[] { false, true })
        {
            var route = new ModuleHost(clause.DecidingModule!);
            var parsed = await SourceProvenance.ParseValidAsync(source, route.Options);
            AssertSynchronousRouteRefuses(parsed.Root, route);
            var result = await Run(parsed.Root, forcedTwin);
            Assert.Equal(1, route.Fetches);
            if (loaded is RunResult.Success success)
                Assert.Equal(SixRouteAgreement.Neutral(success.Value), Display(result));
            else
            {
                Assert.True(result.IsError);
                Assert.IsType<EvalError.TypeMismatch>(result.Error.UnwrapContext());
                var expected = Assert.Single(Assert.IsType<RunResult.EvalFailure>(loaded).Errors);
                var actual = KatLangError.FromEvalError(result.Error);
                Assert.Equal((expected.Code, expected.Span), (actual.Code, actual.Span));
            }
        }
    }

    /// <summary>
    /// The reported text itself writes its <c>open</c> below a declaration. It reports that and nothing else, as any other
    /// clause does, and on the synchronous entry also that it can load no module; without the directive it is an ordinary
    /// eager program whose two bodies A1 refuses.
    /// </summary>
    [Fact]
    public async Task ReportedText_ReportsItsMisplacedDirective()
    {
        const string source = "H(0) = 42\nH(n) = { P1 = { K = x.Algorithm\nK.x }\n" + Directive + "\nP1 }\nH(0)";
        var host = new ModuleHost(Unrelated);

        var misplaced = Assert.Single((await Parser.ParseAsync(source, host.Options)).Diagnostics);
        Assert.Equal((DiagnosticCode.InvalidOpenDeclaration, new SourceSpan(4, 1, 4, 5)), (misplaced.Code, misplaced.Span));
        var error = Assert.Single(Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(source, host.Options)).Errors);
        Assert.Equal((KatLangErrorCode.InvalidOpenDeclaration, new SourceSpan(4, 1, 4, 5)), (error.Code, error.Span));
        Assert.Equal(0, host.Fetches);
        // Even with a host that forces the async evaluator, the syntax error blocks entry. Never evaluate the recovery tree.
        var twin = new ModuleHost(Unrelated, operations: HostOperations.Create(
            HostOperation.CreateAsync("unused", (_, _) => throw new InvalidOperationException())));
        var blocked = Assert.Single(Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(source, twin.Options)).Errors);
        Assert.Equal((error.Code, error.Span, error.Message), (blocked.Code, blocked.Span, blocked.Message));
        Assert.Equal(0, twin.Fetches);
        (KatLangErrorCode, SourceSpan?)[] synchronous =
            [(KatLangErrorCode.InvalidOpenDeclaration, new SourceSpan(4, 1, 4, 5)), (KatLangErrorCode.LoadElaborationUnavailable, new SourceSpan(4, 6, 4, 31))];
        Assert.Equal(synchronous, Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source)).Errors.Select(static error => (error.Code, error.Span)));

        Refused[] refusals = [new("P1", "x", new SourceSpan(2, 10, 2, 12)), new("K", "x", new SourceSpan(2, 17, 2, 18))];
        Assert.Equal(refusals.Select(static refused => refused.Report), Reports(Parser.Parse(source.Replace(Directive + "\n", "", StringComparison.Ordinal)).Diagnostics));
    }

    /// <summary>
    /// The undecided ORDER needs no module: a body whose names are decided, while the place of one of them waits for another
    /// body's self-dependence, has no name to report. A1 refuses the other body alone, on every front-end entry.
    /// </summary>
    [Fact]
    public async Task UndecidedOrder_InAProgramWithoutModules_ReportsTheSelfDependentBodyAlone()
    {
        var source = string.Join('\n', Clauses["undecided order"].Body.ReplaceLineEndings("\n").Split('\n').Select(static line => line[4..]));
        (DiagnosticCode, string, SourceSpan?)[] expected = [new Refused("P", "n, m", new SourceSpan(5, 1, 5, 2)).Report];

        Assert.Equal(expected, Reports(Parser.Parse(source).Diagnostics));
        Assert.Equal(expected, Reports((await Parser.ParseAsync(source)).Diagnostics));
        foreach (var run in new[] { KatLangEngine.Run(source), await KatLangEngine.RunAsync(source) })
        {
            var error = Assert.Single(Assert.IsType<RunResult.ParseFailure>(run).Errors);
            Assert.Equal((KatLangErrorCode.SelfDependentInferredParameters, new SourceSpan(5, 1, 5, 2)), (error.Code, error.Span));
        }
    }

    /// <summary>
    /// A name declared twice has two readings here, the names a reference selects keeping the last declaration and the
    /// structural members the first, so the target of <c>A = B</c> is decided and its structure is not. The program
    /// reports the second declaration, and nothing of the clause's inference.
    /// </summary>
    [Fact]
    public async Task UndecidedStructure_OfANameDeclaredTwice_ReportsTheSecondDeclaration()
    {
        const string body = "    A = B\n    B = C.Algorithm\n    C = B.y\n    B = 2\n    1";
        var host = new ModuleHost(Unrelated);

        var duplicate = Assert.Single((await Parser.ParseAsync(Program(body, argument: 0), host.Options)).Diagnostics);

        Assert.Equal((DiagnosticCode.DuplicateProperty, new SourceSpan(7, 5, 7, 6)), (duplicate.Code, duplicate.Span));
        Assert.Equal(0, host.Fetches);
    }

    /// <summary>
    /// The REST of such a body is resolved and charged: <c>Add</c>, used bare, forwards the <c>n</c> of <c>Outer</c> beside
    /// the undecided block, and the classification made before the module is loaded knows it. So the loaded body is not refused
    /// as one whose module brought in a dependency on <c>n</c>; it runs, or reports its own self-dependence.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task ForwardingBesideAnUndecidedBody_IsChargedBeforeTheModuleIsLoaded(bool forcedTwin)
    {
        const string source = "Outer(n) = {\n    Add(n) = n + 1\n    H(0) = 0\n    H(h) = {\n        " + Directive + "\n"
            + "        {\n            R = C1\n            C1 = {\n                b = 1\n                Cb\n            }\n            Cb = b\n            R.b\n        } + Add\n"
            + "    }\n    H(1)\n}\nOuter(5)";
        var deciding = new ModuleHost("public b = 4");
        var decided = await SourceProvenance.ParseValidAsync(source, deciding.Options);
        Assert.Equal("7", Display(await Run(decided.Root, forcedTwin)));
        Assert.Equal(1, deciding.Fetches);

        var unrelated = new ModuleHost(Unrelated);
        var undecided = await SourceProvenance.ParseValidAsync(source, unrelated.Options);
        AssertRefused(await Run(undecided.Root, forcedTwin), [new("<anonymous>", "b"), new("Cb", "b", new SourceSpan(12, 13, 12, 15))], new SourceSpan(16, 5, 16, 9));
        Assert.Equal(1, unrelated.Fetches);
    }

    /// <summary>
    /// A forwarding THROUGH an undecided body cannot be charged: until the module is loaded nothing says that <c>R.b</c> is
    /// the <c>b</c> whose <c>W</c> needs <c>q</c>. The loaded clause needs it and is refused, as one whose implicit arguments
    /// could not be resolved in time: the report names the undecided bodies and the explicit form, which runs, and does not
    /// blame the module, which declares no <c>R</c>. Over a local library the text has the values.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task ForwardingThroughAnUndecidedBody_IsRefusedForTheBodiesThatLeftItOpen(bool forcedTwin)
    {
        static string Source(string directive, string read)
            => "W = q + 1\nG(q) = {\n    H(0) = 0\n    H(h) = {\n        " + directive + "\n"
                + "        {\n            R = C1\n            C1 = {\n                b = W\n                Cb\n            }\n            Cb = b\n"
                + "            " + read + " + 0\n        }\n    }\n    T = H(1)\n    T\n}\nG(1), G(2)";
        var host = new ModuleHost("public b = 4");
        var parsed = await SourceProvenance.ParseValidAsync(Source(Directive, "R.b"), host.Options);
        var family = parsed.Root.Properties.Single(static property => property.Name == "G").Value.Properties.Single(static property => property.Name == "H").Value;
        var recorded = Assert.IsType<Algorithm.Conditional>(family).Branches[1].Body.DeferredRegion!.Structure!;
        Assert.Equal(["<anonymous>", "Cb"], recorded.UndecidedProvisionalBodies);
        Assert.Null(recorded.UnresolvedProvisionalBodies);

        var refused = await Run(parsed.Root, forcedTwin);

        Assert.True(refused.IsError);
        var report = Assert.Single(Reports(Assert.IsType<EvalError.ModuleRegionMaterializationFailed>(refused.Error.UnwrapContext()).Diagnostics));
        Assert.Equal(
            (DiagnosticCode.DeferredBranchForwardsEnclosingParameter,
                "'R.b' would receive the enclosing parameter 'q' implicitly. This branch's implicit arguments could not be resolved before its module "
                + "was loaded (the parameters of '<anonymous>' and 'Cb' cannot be decided without it), so it passes enclosing parameters only explicitly: write R.b(q).",
                new SourceSpan(13, 13, 13, 16)),
            report);
        Assert.Equal(1, host.Fetches);

        var written = await SourceProvenance.ParseValidAsync(Source(Directive, "R.b(q)"), host.Options);
        Assert.Equal("S[2, 3]", Display(await Run(written.Root, forcedTwin)));
        Assert.Equal(2, host.Fetches);
        var library = await SourceProvenance.ParseValidAsync(Source("open Decides", "R.b") + "\nDecides = { public b = 4 }", host.Options);
        Assert.Equal("S[2, 3]", Display(await Run(library.Root, forcedTwin)));
        Assert.Equal(2, host.Fetches);
    }

    /// <summary>
    /// THE JUDGMENT BEFORE SELECTION, beside an undecided body (MOD-10). <c>S.Fixed</c> reads <c>Two</c>, which the program
    /// declares, and needs <c>x</c> whatever the module declares, so its read outside every call of <c>S</c> is refused before
    /// anything runs or loads. What <c>S.Waits</c> needs rests on the module: its read waits, and a selected clause reports
    /// what the same text over a local library reports, or its own self-dependence where the module decides nothing.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task ReadOfAnUndecidedMember_WaitsForTheModule(bool forcedTwin)
    {
        static string Source(string member, int argument, string directive = Directive)
            => "Two = 2\nZa = a + 1\nH(0) = 42\nH(h) = {\n    " + directive + "\n    S(a, x) = {\n        public Fixed = Two + x\n        public Waits = {\n"
                + "            R = C1\n            C1 = {\n                b = Za\n                Cb\n            }\n            Cb = b\n            R.b + x\n        }\n"
                + "        0\n    }\n    S." + member + "\n}\nH(" + argument + ")";
        static (DiagnosticCode, string, SourceSpan?) NeverPasses(string member, string parameter) => (DiagnosticCode.LocalOnlyProperty,
            $"Property '{member}' on `S` is local-only because it depends on parameter '{parameter}' of `S`, and no call of `S` can be active where this read is written.",
            new SourceSpan(19, 5, 19, 12));
        var host = new ModuleHost("public b = 4");
        Assert.Equal([NeverPasses("Fixed", "x")], Reports((await Parser.ParseAsync(Source("Fixed", 0), host.Options)).Diagnostics));
        Assert.Equal("42", Display(await Run((await SourceProvenance.ParseValidAsync(Source("Waits", 0), host.Options)).Root, forcedTwin)));
        Assert.Equal(0, host.Fetches);

        var judged = await Run((await SourceProvenance.ParseValidAsync(Source("Waits", 1), host.Options)).Root, forcedTwin);

        Assert.True(judged.IsError);
        Assert.Equal([NeverPasses("Waits", "a")], Reports(Assert.IsType<EvalError.ModuleRegionMaterializationFailed>(judged.Error.UnwrapContext()).Diagnostics));
        Assert.Equal(1, host.Fetches);
        Assert.Equal([NeverPasses("Waits", "a")], Reports(Parser.Parse(Source("Waits", 1, "open Decides") + "\nDecides = { public b = 4 }").Diagnostics));

        var unrelated = new ModuleHost(Unrelated);
        var undecided = await SourceProvenance.ParseValidAsync(Source("Waits", 1), unrelated.Options);
        AssertRefused(await Run(undecided.Root, forcedTwin),
            [new("Waits", "b", new SourceSpan(8, 16, 8, 21)), new("Cb", "b", new SourceSpan(14, 13, 14, 15))], new SourceSpan(8, 16, 8, 21));
        Assert.Equal(1, unrelated.Fetches);
    }

    /// <summary>
    /// A loading clause WITHIN a loading clause is provisional twice: while the program is compiled, and while the outer
    /// clause materializes. Neither judges it. Never selected, its module is not loaded; selected, it is refused like any other.
    /// </summary>
    [Theory]
    [InlineData(0, false)]
    [InlineData(0, true)]
    [InlineData(1, false)]
    [InlineData(1, true)]
    public async Task NestedLoadingClause_IsJudgedWhenItIsItselfSelected(int inner, bool forcedTwin)
    {
        var source = "H(0) = 42\nH(h) = {\n    " + Directive + "\n    J(0) = 7\n    J(j) = {\n        open '" + InnerUrl + "'\n"
            + "        {\n            R = C1\n            C1 = {\n                b = 1\n                Cb\n            }\n            Cb = b\n            R.b\n        }\n"
            + "    }\n    J(" + inner + ")\n}\nH(1)";
        var host = new ModuleHost(Unrelated);
        var parsed = await SourceProvenance.ParseValidAsync(source, host.Options);
        AssertSynchronousRouteRefuses(parsed.Root, host);

        var result = await Run(parsed.Root, forcedTwin);

        Assert.Equal(1 + inner, host.Fetches);
        if (inner == 0)
        {
            Assert.Equal("7", Display(result));
            return;
        }

        AssertRefused(result, [new("<anonymous>", "b"), new("Cb", "b", new SourceSpan(13, 13, 13, 15))], new SourceSpan(17, 5, 17, 9));
        // The module the inner clause loads may decide its inference, too.
        var deciding = new ModuleHost(Unrelated, inner: "public b = 4");
        Assert.Equal("1", Display(await Run((await SourceProvenance.ParseValidAsync(source, deciding.Options)).Root, forcedTwin)));
        Assert.Equal(2, deciding.Fetches);
    }

    /// <summary>
    /// The same family declared in a MODULE, whose text has no positions in the program: its selected clause is refused at
    /// the directive that imported it.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task ModuleDeclaredFamily_IsJudgedAtItsSelection(bool forcedTwin)
    {
        var family = "H(0) = 42\nH(h) = {\n    open '" + InnerUrl + "'\n" + Clauses["corpus 26549"].Body + "\n}\n";
        var unselected = new ModuleHost(family);
        var parsed = await SourceProvenance.ParseValidAsync("M = load('" + ModuleUrl + "')\nM.H(0)", unselected.Options);
        Assert.Equal("42", Display(await Run(parsed.Root, forcedTwin)));
        Assert.Equal(1, unselected.Fetches);

        var selected = new ModuleHost(family);
        parsed = await SourceProvenance.ParseValidAsync("M = load('" + ModuleUrl + "')\nM.H(1)", selected.Options);
        var result = await Run(parsed.Root, forcedTwin);
        var directive = new SourceSpan(1, 5, 1, 36);
        AssertRefused(result, [new("<anonymous>", "b", directive), new("Cb", "b", directive)], directive, ModuleUrl);
        Assert.Equal(2, selected.Fetches);
    }
}
