using KatLang.Semantics;

namespace KatLang.Tests;

/// <summary>
/// Q-62 (decided November 2026): <c>load</c> is reserved for the module directive, so a source
/// declaration that introduces a binding named exactly <c>load</c> is the front-end error
/// <see cref="DiagnosticCode.ReservedLoadBinding"/> at the declared name — a property or alias, an
/// algorithm or clause name, a public or nested member, a parameter at any pattern depth, a
/// collecting or <c>meta</c> parameter, and an assignment-deconstruction target — whether or not
/// anything reads it. The rule is the parser's (<c>Parser.ReportReservedBindingName</c>), so it
/// holds at every source entry point with and without loading capability, in a downloaded module
/// (reported at the load site when that source is processed) and in a branch that loads its module
/// on demand (only when selected), while a host-built tree is not judged. Uses of the spelling that
/// declare nothing are unchanged: the directive call, a bare reference
/// (<see cref="UnboundLoadReferenceTests"/>), a dot member, and literal text.
/// Module acquisition uses deterministic in-memory downloaders — no network.
/// </summary>
public class ReservedLoadBindingTests
{
    private const string Catalog = "https://modules.example/catalog.kat";
    private const string Plain = "https://modules.example/plain.kat";
    private const string MentionsOnly = "https://modules.example/mentions-only.kat";
    private const string DeclaresProperty = "https://modules.example/declares-property.kat";
    private const string DeclaresClause = "https://modules.example/declares-clause.kat";
    private const string DeclaresParameter = "https://modules.example/declares-parameter.kat";
    private const string DeclaresPrivate = "https://modules.example/declares-private.kat";
    private const string DeclaresNested = "https://modules.example/declares-nested.kat";
    private const string DeclaresThrice = "https://modules.example/declares-thrice.kat";
    private const string OpensDeclaring = "https://modules.example/opens-declaring.kat";

    private sealed class CountingModules
    {
        private readonly Dictionary<string, string> _files = new(StringComparer.Ordinal)
        {
            [Catalog] = "10",
            [Plain] = "public A = 1",
            [MentionsOnly] = "# load = 5\npublic Tag = 'load = 5'\npublic Read(x) = x.load\npublic Loader = 3",
            [DeclaresProperty] = "public load = 5",
            [DeclaresClause] = "public load(x) = x + 1\npublic Other = 2",
            [DeclaresParameter] = "public Apply(load) = 1",
            [DeclaresPrivate] = "load = 5\npublic Ok = 1",
            [DeclaresNested] = "public Box = {\n  first, *load = [1, 2]\n  first\n}",
            [DeclaresThrice] = "load = 1\npublic F(load) = 2\npublic G([a, *load]) = a",
            [OpensDeclaring] = $"open '{DeclaresProperty}'\npublic N = 1",
        };

        public Dictionary<string, int> Fetches { get; } = new(StringComparer.Ordinal);

        public int this[string url] => Fetches.GetValueOrDefault(url);

        public int Total => Fetches.Values.Sum();

        public ValueTask<string> Download(string url, CancellationToken cancellationToken)
        {
            Fetches[url] = this[url] + 1;
            return _files.TryGetValue(url, out var source)
                ? ValueTask.FromResult(source)
                : throw new Exception($"404: {url}");
        }

        public RunOptions Options => new() { DownloadCode = Download, AllowedHosts = ["modules.example"] };
    }

    private static string Display(RunResult result) => result.ToDisplayString().ReplaceLineEndings("\n");

    /// <summary>The structured error over exactly the four characters of the declared name.</summary>
    private static void AssertReserved(KatLangError error, int line, int column)
    {
        Assert.Equal(KatLangErrorCode.ReservedLoadBinding, error.Code);
        Assert.Equal(Parser.ReservedBindingNameDiagnostic, error.Message);
        Assert.False(error.IsResourceLimit);
        Assert.Equal(new SourceSpan(line, column, line, column + 4), Assert.NotNull(error.Span));
    }

    private static void AssertReserved(Diagnostic diagnostic, int line, int column)
    {
        Assert.Equal(DiagnosticCode.ReservedLoadBinding, diagnostic.Code);
        Assert.Equal(DiagnosticSeverity.Error, diagnostic.Severity);
        Assert.Equal(Parser.ReservedBindingNameDiagnostic, diagnostic.Message);
        Assert.Equal(new SourceSpan(line, column, line, column + 4), Assert.NotNull(diagnostic.Span));
    }

    private static IReadOnlyList<KatLangError> ParseFailureErrors(RunResult result)
        => Assert.IsType<RunResult.ParseFailure>(result).Errors;

    private static (int Line, int Column) Start(KatLangError error)
    {
        var span = Assert.NotNull(error.Span);
        return (span.Start.Line, span.Start.Column);
    }

    // ── The decision's acceptance examples ──────────────────────────────────

    [Fact]
    public void TheDiagnostic_HasTheDecidedWording()
        => Assert.Equal("`load` is reserved for module imports. Choose another name.", Parser.ReservedBindingNameDiagnostic);

    [Theory]
    // Formerly [2, 3]: the bare name selected the user's callback, while `load(2)` was a directive.
    [InlineData("load(x) = x + 1\nmap([1, 2], load)")]
    // The declaration is the error even when nothing reads it.
    [InlineData("load(x) = x + 1\n42")]
    public void AlgorithmNamedLoad_IsRejectedAtTheDeclaration_UsedOrNot(string source)
    {
        AssertReserved(Assert.Single(ParseFailureErrors(KatLangEngine.Run(source))), line: 1, column: 1);

        var parsed = Parser.Parse(source);
        Assert.True(parsed.HasErrors);
        AssertReserved(Assert.Single(parsed.Diagnostics), line: 1, column: 1);
    }

    [Fact]
    public async Task ParameterNamedLoad_IsRejectedAtTheParameter_AtEverySourceEntryPoint()
    {
        // The body's `load(2)` is the directive, so each configuration also reports the directive
        // in its own way. The declaration error is reported first in all of them and is never
        // withheld behind the directive's report.
        const string source = "Apply(load) = load(2)\nApply({ x + 1 })";

        void AssertWithoutLoading(IReadOnlyList<KatLangError> errors)
        {
            Assert.Equal(2, errors.Count);
            AssertReserved(errors[0], line: 1, column: 7);
            Assert.Equal(KatLangErrorCode.LoadElaborationUnavailable, errors[1].Code);
            Assert.Equal((1, 15), Start(errors[1]));
        }

        void AssertWithLoading(IReadOnlyList<KatLangError> errors)
        {
            Assert.Equal(2, errors.Count);
            AssertReserved(errors[0], line: 1, column: 7);
            Assert.Equal(KatLangErrorCode.InvalidLoadDirective, errors[1].Code);
            Assert.Equal((1, 15), Start(errors[1]));
        }

        static IReadOnlyList<KatLangError> Errors(ParseResult parsed)
            => parsed.Diagnostics.Select(KatLangError.FromDiagnostic).ToList();

        // Without loading capability: both synchronous entries, both asynchronous ones.
        AssertWithoutLoading(ParseFailureErrors(KatLangEngine.Run(source)));
        AssertWithoutLoading(ParseFailureErrors(KatLangEngine.Run(source, new RunOptions())));
        AssertWithoutLoading(Errors(Parser.Parse(source)));
        AssertWithoutLoading(Errors(Parser.Parse(source, new RunOptions())));
        AssertWithoutLoading(ParseFailureErrors(await KatLangEngine.RunAsync(source)));
        AssertWithoutLoading(Errors(await Parser.ParseAsync(source)));

        // With loading capability: nothing is fetched for a computed URL.
        var modules = new CountingModules();
        AssertWithLoading(ParseFailureErrors(await KatLangEngine.RunAsync(source, modules.Options)));
        AssertWithLoading(Errors(await Parser.ParseAsync(source, modules.Options)));
        Assert.Equal(0, modules.Total);
    }

    [Fact]
    public void PublicMemberNamedLoad_IsRejectedAtTheMemberName()
    {
        const string source = "Meter = {\n    public load(x) = x + 1\n}\nMeter.load(2)";
        AssertReserved(Assert.Single(ParseFailureErrors(KatLangEngine.Run(source))), line: 2, column: 12);
    }

    // ── Every position that introduces a binding ────────────────────────────

    [Theory]
    // The decision's focused cases.
    [InlineData("load = 5", 1, 1)]
    [InlineData("Read([load]) = 1", 1, 7)]
    [InlineData("Read(*load) = 1", 1, 7)]
    [InlineData("Capture(meta load) = 1", 1, 14)]
    [InlineData("first, *load = [1, 2]", 1, 9)]
    // Ordinary properties and aliases.
    [InlineData("Other = 1\nload = Other\n2", 2, 1)]
    [InlineData("load = { 1 }\n2", 1, 1)]
    [InlineData("load* = 1, 2\n3", 1, 1)]
    // Algorithm names, public and private.
    [InlineData("load(x) = x\n1", 1, 1)]
    [InlineData("load() = 1\n2", 1, 1)]
    [InlineData("public load = 5", 1, 8)]
    [InlineData("public load(x) = x\n1", 1, 8)]
    // Nested members and locals.
    [InlineData("A = {\n  B = {\n    load = 1\n    load\n  }\n  B\n}\nA", 3, 5)]
    [InlineData("F(x) = {\n  load = x\n  load\n}\nF(1)", 2, 3)]
    [InlineData("Box = { public load = 1 }\n2", 1, 16)]
    // Parameters: plain, at every pattern depth, collecting and META.
    [InlineData("F(load) = 1\n2", 1, 3)]
    [InlineData("F(a, load) = a\n2", 1, 6)]
    [InlineData("Read((load, b)) = b\n2", 1, 7)]
    [InlineData("Read([a, [b, *load]]) = a\n2", 1, 15)]
    [InlineData("F(a, *load, c) = a\n2", 1, 7)]
    [InlineData("F(x, meta load) = x\n2", 1, 11)]
    // A conditional clause's binder.
    [InlineData("F(0) = 1\nF(load) = 2\n3", 2, 3)]
    [InlineData("F(0, b) = b\nF([load], b) = b\n3", 2, 4)]
    // Assignment-deconstruction targets, fixed and collecting, in every place.
    [InlineData("load, b = [1, 2]\nb", 1, 1)]
    [InlineData("a, load = [1, 2]\na", 1, 4)]
    [InlineData("*load = [1, 2]\n3", 1, 2)]
    [InlineData("*load, last = [1, 2]\nlast", 1, 2)]
    public void DeclarationOfTheName_IsTheStructuredErrorOverTheIdentifier(string source, int line, int column)
    {
        AssertReserved(Assert.Single(ParseFailureErrors(KatLangEngine.Run(source))), line, column);

        // The rule is the raw parse's own: the boundary the main document and every module share.
        AssertReserved(Assert.Single(Parser.ParseSyntax(source).Diagnostics), line, column);
    }

    [Fact]
    public void EveryClauseHeadOfAFamily_IsRejected()
    {
        var errors = ParseFailureErrors(KatLangEngine.Run("load(0) = 1\nload(n) = n\n2"));
        Assert.Equal(2, errors.Count);
        AssertReserved(errors[0], line: 1, column: 1);
        AssertReserved(errors[1], line: 2, column: 1);
    }

    [Fact]
    public void EveryWrittenDeclaration_IsReported_InSourceOrder()
    {
        const string source = "F(load) = 1\nG(load, load) = 2\nH = {\n  load = 3\n  K(a, *load) = a\n}\nload(x) = x\n7";
        var errors = ParseFailureErrors(KatLangEngine.Run(source));
        Assert.All(errors, error => Assert.Equal(KatLangErrorCode.ReservedLoadBinding, error.Code));
        Assert.Equal([(1, 3), (2, 3), (2, 9), (4, 3), (5, 9), (7, 1)], errors.Select(Start));
    }

    // ── Controls: what the rule does not reach ──────────────────────────────

    [Fact]
    public void TheComparisonIsCaseSensitive()
    {
        Assert.Equal("3", Display(Assert.IsType<RunResult.Success>(KatLangEngine.Run("Load(x) = x + 1\nLoad(2)"))));
    }

    [Theory]
    [InlineData("LOAD = 1\nLOAD", "1")]
    [InlineData("loads = 2\nloads", "2")]
    [InlineData("load1 = 3\nload1", "3")]
    [InlineData("_load = 4\n_load", "4")]
    [InlineData("reload(load2) = load2 + 1\nreload(5)", "6")]
    [InlineData("first, *loads = [1, 2]\nloads", "[2]")]
    public void OtherSpellings_AreOrdinaryNames(string source, string expected)
        => Assert.Equal(expected, Display(Assert.IsType<RunResult.Success>(KatLangEngine.Run(source))));

    [Fact]
    public void ABareUse_KeepsUnboundLoadReference()
    {
        var error = Assert.Single(ParseFailureErrors(KatLangEngine.Run("X = load\nX")));
        Assert.Equal(KatLangErrorCode.UnboundLoadReference, error.Code);
        Assert.Equal(ParameterDetector.UnboundLoadReferenceMessage, error.Message);
        Assert.Equal((1, 5), Start(error));
    }

    [Fact]
    public async Task AValidDirective_StillLoadsItsModule()
    {
        var modules = new CountingModules();
        var result = await KatLangEngine.RunAsync($"Catalog = load('{Catalog}')\nCatalog", modules.Options);
        Assert.Equal("10", Display(Assert.IsType<RunResult.Success>(result)));
        Assert.Equal(1, modules[Catalog]);

        modules = new CountingModules();
        result = await KatLangEngine.RunAsync($"open '{Plain}'\nM = load('{Plain}')\nA + M.A", modules.Options);
        Assert.Equal("2", Display(Assert.IsType<RunResult.Success>(result)));
        Assert.Equal(1, modules[Plain]);
    }

    [Theory]
    [InlineData("X = load(1 + 1)\n1", KatLangErrorCode.InvalidLoadDirective)]
    [InlineData("X = load('https://modules.example/plain.kat', 2)\n1", KatLangErrorCode.InvalidLoadDirective)]
    [InlineData("X = 1 + load('https://modules.example/plain.kat')\nX", KatLangErrorCode.InvalidLoadDirective)]
    [InlineData("X = load('https://elsewhere.example/plain.kat')\n1", KatLangErrorCode.InvalidLoadUrl)]
    public async Task AMalformedDirective_InOtherwiseValidSource_KeepsItsOwnDiagnostic(string source, KatLangErrorCode code)
    {
        var modules = new CountingModules();
        var error = Assert.Single(ParseFailureErrors(await KatLangEngine.RunAsync(source, modules.Options)));
        Assert.Equal(code, error.Code);
        Assert.Equal(0, modules.Total);
    }

    [Theory]
    // Literal text and comments are ordinary text.
    [InlineData("X = 'load'\n# load = 5\nX", "load")]
    [InlineData("X = 'load = 5'\nX", "load = 5")]
    [InlineData("F('load') = 1\nF(x) = 2\nF('load')", "1")]
    // A dotted reference is a member USE: nothing is declared, and the ordinary dot route decides.
    [InlineData("G(x) = x.load\n1", "1")]
    [InlineData("G(x) = x.load(2)\n1", "1")]
    public void TextAndMemberUses_DeclareNothing(string source, string expected)
        => Assert.Equal(expected, Display(Assert.IsType<RunResult.Success>(KatLangEngine.Run(source))));

    [Fact]
    public void ADottedReference_KeepsTheOrdinaryDotRoute()
    {
        // The receiver decides at run time: a value without the member takes the extension
        // fallback, whose name nothing binds — the same evaluation error as before the decision.
        var failure = Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run("G(x) = x.load\nG(5)"));
        Assert.Equal(KatLangErrorCode.UnknownName, Assert.Single(failure.Errors).Code);

        // A receiver that declares the member structurally (a host-built tree: source cannot
        // declare it) is read by the first step of the dot route.
        var member = new Algorithm.User(null, [], [],
            [new Property("load", new Algorithm.User(null, [], [], [], [new Expr.Num(7)]), IsPublic: true)], []);
        var root = new Algorithm.User(null, [], [], [],
            [new Expr.DotCall(new Expr.AlgorithmExpr(member), "load", null) { LexicalFallback = new Expr.Resolve("load") }]);
        var result = Evaluator.Run(new Expr.AlgorithmExpr(root));
        Assert.True(result.IsOk, result.IsError ? result.Error.ToString() : null);
        Assert.True(Result.ValueComparer.Equals(new Result.Atom(7), result.Value));
    }

    // ── Recovery: the declaration is kept, and nothing else changes ─────────

    [Fact]
    public void Recovery_KeepsTheDeclaration_SoItsUsesReportNothingMore()
    {
        var parsed = Parser.Parse("load(x) = x + 1\nmap([1, 2], load)");
        AssertReserved(Assert.Single(parsed.Diagnostics), line: 1, column: 1);

        var declared = Assert.Single(parsed.Root.Properties, property => property.Name == "load");
        Assert.Equal(["x"], declared.Value.Params);
        Assert.Empty(parsed.Root.Params);

        // Editor tooling models the recovered tree: the declaration is a definition site and the
        // callback argument resolves to it.
        var model = SemanticModelBuilder.Build(parsed);
        Assert.Equal(
            [IdentifierClassification.PropertyDefinition, IdentifierClassification.PropertyReference],
            model.FindResolutions("load").Select(resolution => resolution.Classification));
    }

    // The other name is the same program with the reserved spelling replaced by an ordinary one of
    // the same length. The reserved name adds its own reports and changes nothing else: every
    // other diagnostic — duplicate heads, arity, the singleton rule, marker and Grace errors, a
    // recovered head — is the one the ordinary name gets, at the same place.
    [Theory]
    [InlineData("load(0) = 1\nload(0) = 2")]
    [InlineData("load(0) = 1\nload(a, b) = 2")]
    [InlineData("F(0) = 1\nF(load, b) = 2")]
    [InlineData("F(0) = 1\nF(load) = 2\nF(load) = 3")]
    [InlineData("F(load) = 1\nF(0) = 2")]
    [InlineData("F((load)) = 1")]
    [InlineData("F([(load)], b) = b")]
    [InlineData("load = 1\nload = 2")]
    [InlineData("load = 1\nload(x) = x")]
    [InlineData("F(load x) = 1")]
    [InlineData("F(load, ) = 1")]
    [InlineData("F(load {a}) = 1")]
    [InlineData("F(-load) = 1")]
    [InlineData("F(*load, *b) = 1")]
    [InlineData("F(a, *load) = 1\nF(0, 1) = 2")]
    [InlineData("F(meta load, meta load) = 1")]
    [InlineData("F(meta load) = 1\nF(0) = 2")]
    [InlineData("F(meta *load) = 1")]
    [InlineData("F(~load) = 1")]
    [InlineData("F(load~) = 1")]
    [InlineData("F(*load~) = 1")]
    [InlineData("F(**load) = 1")]
    [InlineData("F(* load) = 1")]
    [InlineData("F(load*) = 1")]
    [InlineData("(load = 5)")]
    [InlineData("(load, b = [1, 2])")]
    [InlineData("~load = 1")]
    [InlineData("load ** = 1, 2")]
    [InlineData("load, load = [1, 2]")]
    [InlineData("a*, load = [1, 2]")]
    [InlineData("*load, *b = [1, 2]")]
    [InlineData("* load, b = [1, 2]")]
    [InlineData("public load(x) = x\nload(y) = y")]
    [InlineData("F(x) =\n  load = 1")]
    [InlineData("load(x) = missing + x\nload")]
    [InlineData("load(x) = x\nload = load")]
    public void TheReservedName_AddsItsReports_AndChangesNoOtherDiagnostic(string source)
    {
        const string ordinary = "lode";
        var reserved = Parser.Parse(source).Diagnostics;
        var control = Parser.Parse(source.Replace("load", ordinary, StringComparison.Ordinal)).Diagnostics;

        Assert.Contains(reserved, diagnostic => diagnostic.Code == DiagnosticCode.ReservedLoadBinding);
        Assert.DoesNotContain(control, diagnostic => diagnostic.Code == DiagnosticCode.ReservedLoadBinding);
        Assert.Equal(
            control.Select(diagnostic => (diagnostic.Code, diagnostic.Severity, diagnostic.Span,
                diagnostic.Message.Replace(ordinary, "load", StringComparison.Ordinal))),
            reserved.Where(diagnostic => diagnostic.Code != DiagnosticCode.ReservedLoadBinding)
                .Select(diagnostic => (diagnostic.Code, diagnostic.Severity, diagnostic.Span, diagnostic.Message)));
    }

    [Fact]
    public void DiagnosticCapacity_KeepsTheSameOrderedPrefix()
    {
        // Recovery decisions read counters, never the stored list, so a full bag changes neither
        // the later reports nor their order: the singleton rule and the arity check below both
        // depend on a head that reported only its reserved name.
        const string source = "load = 1\nG((load)) = 1\nF(0) = 1\nF(load, b) = 2\n3";
        var complete = Parser.Parse(source).Diagnostics;
        Assert.Equal(
            [
                DiagnosticCode.ReservedLoadBinding, DiagnosticCode.ReservedLoadBinding, DiagnosticCode.SingletonSequencePattern,
                DiagnosticCode.ReservedLoadBinding, DiagnosticCode.BranchArityMismatch,
            ],
            complete.Select(diagnostic => diagnostic.Code));

        for (var capacity = 1; capacity < complete.Count; capacity++)
        {
            var bounded = Parser.Parse(source, new RunOptions
            {
                SourceProcessingLimits = new SourceProcessingLimits { MaxDiagnosticCount = capacity },
            }).Diagnostics;
            Assert.Equal(capacity + 1, bounded.Count);
            Assert.Equal(complete.Take(capacity), bounded.Take(capacity));
            Assert.Equal(DiagnosticCode.DiagnosticCountExceeded, bounded[^1].Code);
            Assert.Equal(DiagnosticSeverity.Error, bounded[^1].Severity);
        }
    }

    [Fact]
    public void ARejectedProgram_HasNoRuntimeEffects()
    {
        // Rejected before evaluator entry: no output, no random draw, no observation.
        var result = KatLangEngine.Run(
            "load = 5\nP = randomInt(0, 1000)\nP",
            new RunOptions { RandomSeed = 7, ObservePropertyValues = true });
        AssertReserved(Assert.Single(ParseFailureErrors(result)), line: 1, column: 1);
        Assert.Null(result.PropertyObservations);
    }

    [Fact]
    public void TheDiagnostic_MapsToItsPublicCode()
    {
        var diagnostic = Assert.Single(SourceProvenance.ExpectFrontEndError("load = 5"));
        Assert.Equal(DiagnosticCode.ReservedLoadBinding, diagnostic.Code);

        var error = KatLangError.FromDiagnostic(diagnostic);
        Assert.Equal(KatLangErrorCode.ReservedLoadBinding, error.Code);
        Assert.Equal(nameof(DiagnosticCode.ReservedLoadBinding), error.Code.ToString());
        Assert.Equal(diagnostic.Message, error.Message);
        Assert.Equal(diagnostic.Span, error.Span);
        Assert.False(error.IsResourceLimit);
    }

    // ── Imported source ─────────────────────────────────────────────────────

    public static TheoryData<string, string, int> DeclaringModules()
    {
        var cases = new TheoryData<string, string, int>();
        foreach (var url in new[] { DeclaresProperty, DeclaresClause, DeclaresParameter, DeclaresPrivate, DeclaresNested, DeclaresThrice })
        {
            cases.Add(url, $"M = load('{url}')\n1", 5);
            cases.Add(url, $"open '{url}'\n1", 6);
        }

        return cases;
    }

    [Theory]
    [MemberData(nameof(DeclaringModules))]
    public async Task ADownloadedModuleThatDeclaresTheName_IsRefusedAtTheLoadSite_EvenWhenUnused(string url, string source, int column)
    {
        // Nothing reads the module's declaration — or the module at all. Its source is judged when
        // it is processed: one report for this failed parse, at the site this document wrote.
        var modules = new CountingModules();
        var error = Assert.Single(ParseFailureErrors(await KatLangEngine.RunAsync(source, modules.Options)));
        Assert.Equal(KatLangErrorCode.ReservedLoadBinding, error.Code);
        Assert.Contains($"'{url}'", error.Message, StringComparison.Ordinal);
        Assert.Contains("reserved for module imports", error.Message, StringComparison.Ordinal);
        Assert.Equal((1, column), Start(error));
        Assert.Equal(1, modules[url]);
        Assert.Equal(1, modules.Total);
    }

    [Fact]
    public async Task TheModuleReport_DoesNotDependOnTheDiagnosticBudget()
    {
        // Three declarations and room for one stored diagnostic: the classification reads the
        // first declaration directly from the parser, so the report identifies it.
        var modules = new CountingModules();
        var options = new RunOptions
        {
            DownloadCode = modules.Download,
            AllowedHosts = ["modules.example"],
            SourceProcessingLimits = new SourceProcessingLimits { MaxDiagnosticCount = 1 },
        };
        var error = Assert.Single(ParseFailureErrors(await KatLangEngine.RunAsync($"M = load('{DeclaresThrice}')\n1", options)));
        Assert.Equal(KatLangErrorCode.ReservedLoadBinding, error.Code);
        Assert.Contains("declares `load` at line 1, column 1", error.Message, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(false, KatLangErrorCode.ReservedLoadBinding)]
    [InlineData(true, KatLangErrorCode.ModuleNestingTooDeep)]
    public async Task AModuleWithAnotherError_IdentifiesTheReservedDeclaration(bool exceedsNesting, KatLangErrorCode expectedCode)
    {
        // The lexical error fills the module's bag before the parser reaches the declaration.
        // The long URL must still leave room for the location and the repair in the load-site message.
        var url = "https://modules.example/" + new string('x', 4500) + ".kat";
        var source = "@\npublic load = 5\n";
        if (exceedsNesting)
            source += "Deep = " + new string('(', 600) + "1" + new string(')', 600);

        var fetches = 0;
        var options = new RunOptions
        {
            DownloadCode = (requested, token) =>
            {
                Assert.Equal(url, requested);
                fetches++;
                return ValueTask.FromResult(source);
            },
            AllowedHosts = ["modules.example"],
            SourceProcessingLimits = new SourceProcessingLimits { MaxDiagnosticCount = 1 },
        };
        var error = Assert.Single(ParseFailureErrors(
            await KatLangEngine.RunAsync($"1\nM = load('{url}')", options)));
        Assert.Equal(expectedCode, error.Code);
        Assert.Equal((2, 5), Start(error));
        Assert.Contains("declares `load` at line 2, column 8", error.Message, StringComparison.Ordinal);
        Assert.Contains("Rename that declaration and its uses", error.Message, StringComparison.Ordinal);
        Assert.Equal(1, fetches);
    }

    [Fact]
    public async Task AModuleReachedThroughAnotherModule_IsNamedAtTheDocumentsLoadSite()
    {
        var modules = new CountingModules();
        var error = Assert.Single(ParseFailureErrors(
            await KatLangEngine.RunAsync($"M = load('{OpensDeclaring}')\nM.N", modules.Options)));
        Assert.Equal(KatLangErrorCode.ReservedLoadBinding, error.Code);
        Assert.Contains($"'{DeclaresProperty}'", error.Message, StringComparison.Ordinal);
        Assert.Contains("declares `load` at line 1, column 8", error.Message, StringComparison.Ordinal);
        Assert.Equal((1, 5), Start(error));
        Assert.Equal(1, modules[OpensDeclaring]);
        Assert.Equal(1, modules[DeclaresProperty]);
    }

    [Fact]
    public async Task AModuleThatOnlyMentionsTheSpelling_LoadsNormally()
    {
        var modules = new CountingModules();
        var result = await KatLangEngine.RunAsync($"M = load('{MentionsOnly}')\nM.Tag, M.Loader", modules.Options);
        Assert.Equal("load = 5\n3", Display(Assert.IsType<RunResult.Success>(result)));
        Assert.Equal(1, modules[MentionsOnly]);
    }

    // ── Branches that load their module on demand ───────────────────────────

    [Fact]
    public async Task ADeferredModule_IsFetchedAndJudgedOnlyWhenItsBranchIsSelected()
    {
        var branch = $"F(0) = 42\nF(n) = {{\n  M = load('{DeclaresClause}')\n  M.Other + n\n}}\n";

        // Not selected: no fetch, so no module declaration is inspected, and the program runs.
        var modules = new CountingModules();
        Assert.Equal("42", Display(Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(branch + "F(0)", modules.Options))));
        Assert.Equal(0, modules.Total);

        // Selected: fetched once and refused, through the deferred unit's evaluation failure.
        modules = new CountingModules();
        var failure = Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(branch + "F(1)", modules.Options));
        var error = Assert.Single(failure.Errors);
        Assert.Equal(KatLangErrorCode.ReservedLoadBinding, error.Code);
        Assert.StartsWith($"while evaluating call to F: load: cannot load '{DeclaresClause}'", error.Message, StringComparison.Ordinal);
        Assert.Contains("declares `load` at line 1, column 8", error.Message, StringComparison.Ordinal);
        Assert.Equal((3, 7), Start(error));
        Assert.Equal(1, modules[DeclaresClause]);
    }

    [Fact]
    public async Task ADeclarationWrittenInADeferredBranch_IsRejectedByTheParse_WithoutAnyFetch()
    {
        // The branch's own declaration is written in THIS document, so the parse reports it
        // whether or not the branch is ever selected, and no module is fetched to do so.
        var source = $"F(0) = 42\nF(n) = {{\n  open '{Plain}'\n  load = 3\n  A + load\n}}\nF(0)";
        var modules = new CountingModules();
        AssertReserved(Assert.Single(ParseFailureErrors(await KatLangEngine.RunAsync(source, modules.Options))), line: 4, column: 3);
        Assert.Equal(0, modules.Total);
    }

    // ── A tree no parser saw ────────────────────────────────────────────────

    [Fact]
    public void AHostBuiltTree_IsNotJudged()
    {
        // The reservation is a rule about written source. The low-level evaluator runs a
        // host-built tree as it is: here `load = 7`, `Apply(load) = load + 1` and `Apply(load)`,
        // with a property and a parameter of the spelling.
        var apply = new Algorithm.User(null, [], [], [], [new Expr.Binary(BinaryOp.Add, new Expr.Param("load"), new Expr.Num(1))])
            .WithParams(["load"]);
        var root = new Algorithm.User(null, [], [],
            [
                new Property("load", new Algorithm.User(null, [], [], [], [new Expr.Num(7)])),
                new Property("Apply", apply),
            ],
            [new Expr.Call(new Expr.Resolve("Apply"), new OutputBundle([new Expr.Resolve("load")]))]);

        var result = Evaluator.Run(new Expr.AlgorithmExpr(root));
        Assert.True(result.IsOk, result.IsError ? result.Error.ToString() : null);
        Assert.True(Result.ValueComparer.Equals(new Result.Atom(8), result.Value));
    }
}
