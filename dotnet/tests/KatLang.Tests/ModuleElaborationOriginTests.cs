using System.Collections.Concurrent;

namespace KatLang.Tests;

/// <summary>
/// Current behavior behind <c>docs/design/module-elaboration-origin-assessment-2026-12.md</c>: a module
/// that PARSES but fails ELABORATION (its closed list names an undeclared identifier). The syntax-error
/// path is <see cref="MalformedSourceLoadingDecisionTests"/>; its direct holder case,
/// <c>AModuleElaborationError_KeepsItsOwnCode_AtTheDeclaringName</c>, is repeated here only as the first
/// row of the comparison. The public examples go through <see cref="Parser.ParseAsync"/> and
/// <see cref="KatLangEngine.RunAsync"/> with a deterministic in-memory downloader that records each
/// request in order, and a host operation <c>Probe()</c> that records whether evaluation started. The
/// remaining facts read the loader's cache and the module views through friend access, to show where
/// the association to the originating module is still known. RUN-04 keeps the caller site
/// while naming the innermost imported unit.
/// </summary>
public sealed class ModuleElaborationOriginTests
{
    private const string Host = "modules.example";
    private const string Prefix = "https://" + Host + "/";

    private const string ElabUrl = Prefix + "elab.kat";
    private const string ValidUrl = Prefix + "valid.kat";
    private const string SharedUrl = Prefix + "shared.kat";
    private const string TwinUrl = Prefix + "twin.kat";
    private const string FaultyUrl = Prefix + "faulty.kat";

    private static string Load(string url) => "load('" + url + "')";

    /// <summary>The one declaration four of the modules write; it is valid exactly where the module declares <c>rate</c>.</summary>
    private const string Scaled = "Scaled() = rate * 10";
    private const string SharedImport = "Lib = load('" + ValidUrl + "')\nS = load('" + SharedUrl + "')\nLib.Value + S.Value + Probe()";

    private static readonly Dictionary<string, string> Texts = new(StringComparer.Ordinal)
    {
        // The module of MalformedSourceLoadingDecisionTests: parses; its closed list names `missing`.
        [ElabUrl] = "F() = missing\npublic Value = 10\nValue",
        // Valid: declares `rate`, and imports the faulty shared module.
        [ValidUrl] = "public Shared = " + Load(SharedUrl) + "\nrate = 3\n" + Scaled + "\npublic Value = Scaled()",
        // Faulty: the same declaration, with nothing named `rate` in scope.
        [SharedUrl] = Scaled + "\npublic Value = 1",
        // A valid and a faulty sibling of the same pair, without the nested import.
        [TwinUrl] = "rate = 3\n" + Scaled + "\npublic Value = Scaled()",
        [FaultyUrl] = Scaled + "\npublic Value = 2",
    };

    /// <summary>The deterministic downloader: serves <see cref="Texts"/>, records every request in order, and counts <c>Probe()</c> calls.</summary>
    private sealed class Library(IReadOnlyDictionary<string, string>? modules = null)
    {
        private readonly ConcurrentQueue<string> _requests = new();
        private int _probeCalls;

        public string[] Fetched => [.. _requests.Select(static url => url[Prefix.Length..^".kat".Length])];

        public int ProbeCalls => Volatile.Read(ref _probeCalls);

        public RunOptions Options() => new()
        {
            DownloadCode = Download,
            AllowedHosts = [Host],
            HostOperations = HostOperations.Create(HostOperation.Create("Probe", (_, _) =>
            {
                Interlocked.Increment(ref _probeCalls);
                return new Result.Atom(1);
            })),
        };

        public ValueTask<string> Download(string url, CancellationToken cancellationToken)
        {
            _requests.Enqueue(url);
            return (modules ?? Texts).TryGetValue(url, out var text)
                ? ValueTask.FromResult(text)
                : throw new InvalidOperationException("404 Not Found");
        }
    }

    private static string Show(SourceSpan? span)
        => span is { } s ? $"{s.Start.Line}:{s.Start.Column}-{s.End.Line}:{s.End.Column}" : "-";

    private static string Show(Diagnostic diagnostic) => $"{diagnostic.Code} @ {Show(diagnostic.Span)}";

    private static string Show(KatLangError error) => $"{error.Code} @ {Show(error.Span)}";

    private static string[] Words(string list) => list.Split(' ', StringSplitOptions.RemoveEmptyEntries);

    private static Property Member(Algorithm algorithm, string name) => Assert.Single(algorithm.Properties, p => p.Name == name);

    private static string ClosedListReport(string identifier)
        => $"Identifier '{identifier}' is used in an explicitly parameterized algorithm, but it is not declared in the parameter list."
            + Environment.NewLine + "Explicit parameter lists are closed. Declare the parameter explicitly or define a visible property/opened name.";

    /// <summary>A family whose second clause loads its modules on demand; the body starts on line 3, column 3.</summary>
    private static string Branch(string body) => "F(0) = 42\nF(n) = {\n" + body + "\n}\n";

    // ── The public examples: one report, at the first import site the passes reach ──────────────

    [Theory]
    // The direct holder (MalformedSourceLoadingDecisionTests) and the same module opened.
    [InlineData("M = load('" + ElabUrl + "')\nProbe()", "elab", "1:1-1:2", "missing")]
    [InlineData("open '" + ElabUrl + "'\nProbe()", "elab", "1:6-1:40", "missing")]
    // Two siblings write the same declaration; the site is the faulty module's own import.
    [InlineData("Twin = load('" + TwinUrl + "')\nFaulty = load('" + FaultyUrl + "')\nTwin.Value + Faulty.Value + Probe()",
        "twin faulty", "2:1-2:7", "rate")]
    // THE DISTINGUISHING CASE: the faulty module is first reached through the valid one, so the report
    // is at `Lib`, the valid module's holder; the document's own import of the faulty module, `S` on
    // line 2, gets nothing.
    [InlineData(SharedImport, "valid shared", "1:1-1:4", "rate")]
    // Move the rate declaration to shared.kat. The fault is now in valid.kat with identical
    // source, requests and primary site. Only the module named in the report changes.
    [InlineData(SharedImport, "valid shared", "1:1-1:4", "rate", true)]
    // The same two imports in the other order: now the report is at `S`.
    [InlineData("S = load('" + SharedUrl + "')\nLib = load('" + ValidUrl + "')\nLib.Value + S.Value + Probe()",
        "shared valid", "1:1-1:2", "rate")]
    // Only the valid module is imported: its holder carries the faulty module's report.
    [InlineData("Lib = load('" + ValidUrl + "')\nLib.Value + Probe()", "valid shared", "1:1-1:4", "rate")]
    public async Task AModuleElaborationError_IsOneReport_AtTheFirstImportSiteReached_NamingTheFaultyModule(
        string source, string fetched, string site, string identifier, bool moveRateToShared = false)
    {
        var modules = moveRateToShared ? new Dictionary<string, string>(Texts)
        {
            [ValidUrl] = "public Shared = " + Load(SharedUrl) + "\n" + Scaled + "\npublic Value = Scaled()",
            [SharedUrl] = "rate = 3\n" + Scaled + "\npublic Value = 1",
        } : Texts;
        var parseLibrary = new Library(modules);
        var parse = await Parser.ParseAsync(source, parseLibrary.Options());
        Assert.Equal(Words(fetched), parseLibrary.Fetched);
        var diagnostic = Assert.Single(parse.Diagnostics);
        Assert.Equal($"UndeclaredIdentifier @ {site}", Show(diagnostic));
        Assert.Equal(DiagnosticSeverity.Error, diagnostic.Severity);
        var origin = moveRateToShared ? ValidUrl : identifier == "missing" ? ElabUrl
            : fetched == "twin faulty" ? FaultyUrl : SharedUrl;
        Assert.Equal(new RelatedModuleLocation(origin, null, null), diagnostic.RelatedModule);
        Assert.Equal($"[while loading {origin}] " + ClosedListReport(identifier), diagnostic.Message);

        var runLibrary = new Library(modules);
        var run = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(source, runLibrary.Options()));
        Assert.Equal(Words(fetched), runLibrary.Fetched);
        var error = Assert.Single(run.Errors);
        Assert.Equal((Show(diagnostic), diagnostic.Message), (Show(error), error.Message));
        Assert.Equal(diagnostic.RelatedModule, error.RelatedModule);
        Assert.Contains(Environment.NewLine + "Explicit parameter lists", error.ToTerminalSafeString(), StringComparison.Ordinal);
        Assert.Equal(0, runLibrary.ProbeCalls);
    }

    [Fact]
    public async Task TheSameDeclarationText_IsValidInOneModuleAndFaultyInTheOther_AndOnlyTheModulesOwnParseHasAPosition()
    {
        // Parsed as their own documents: the declaration is accepted beside `rate`, and rejected at the
        // module's own coordinates without it.
        Assert.Empty(Parser.Parse(Texts[TwinUrl]).Diagnostics);
        Assert.Equal(["UndeclaredIdentifier @ 1:12-1:16"], SourceProvenance.ExpectFrontEndError(Texts[SharedUrl]).Select(Show));
        Assert.Equal(["UndeclaredIdentifier @ 1:12-1:16"], SourceProvenance.ExpectFrontEndError(Texts[FaultyUrl]).Select(Show));

        // The reports name the faulty sibling and the nested module respectively.
        var sibling = await Parser.ParseAsync(
            "Twin = load('" + TwinUrl + "')\nFaulty = load('" + FaultyUrl + "')\n1", new Library().Options());
        var nested = await Parser.ParseAsync("Lib = load('" + ValidUrl + "')\n1", new Library().Options());
        Assert.Equal(FaultyUrl, Assert.Single(sibling.Diagnostics).RelatedModule?.CanonicalUrl);
        Assert.Equal(SharedUrl, Assert.Single(nested.Diagnostics).RelatedModule?.CanonicalUrl);
        Assert.Equal(["UndeclaredIdentifier @ 2:1-2:7"], sibling.Diagnostics.Select(Show));
        Assert.Equal(["UndeclaredIdentifier @ 1:1-1:4"], nested.Diagnostics.Select(Show));
    }

    [Theory]
    // A selected branch holds the module directly, or imports the valid module and then the shared one.
    [InlineData("  M = load('" + ElabUrl + "')\n  M.Value + n", "Probe() + F(1)", "elab", "UndeclaredIdentifier @ 3:3-3:4", "missing")]
    [InlineData("  Lib = load('" + ValidUrl + "')\n  S = load('" + SharedUrl + "')\n  Lib.Value + S.Value + n", "Probe() + F(1)",
        "valid shared", "UndeclaredIdentifier @ 3:3-3:6", "rate")]
    // Not selected: nothing is fetched, and the program runs.
    [InlineData("  Lib = load('" + ValidUrl + "')\n  S = load('" + SharedUrl + "')\n  Lib.Value + S.Value + n", "Probe() + F(0)",
        "", "ok 43", null)]
    public async Task ASelectedDeferredImport_FailsThatEvaluation_AtTheBranchsHolder_NamingTheFaultyModule(
        string body, string row, string fetched, string expected, string? identifier)
    {
        var source = Branch(body) + row;
        var parseLibrary = new Library();
        var parse = await Parser.ParseAsync(source, parseLibrary.Options());
        Assert.Empty(parse.Diagnostics);
        Assert.Empty(parseLibrary.Fetched);

        var runLibrary = new Library();
        var run = await KatLangEngine.RunAsync(source, runLibrary.Options());
        Assert.Equal(Words(fetched), runLibrary.Fetched);
        Assert.Equal(1, runLibrary.ProbeCalls);
        if (identifier is null)
        {
            Assert.Equal(expected, "ok " + Assert.IsType<RunResult.Success>(run).ToDisplayString());
            return;
        }

        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
        Assert.Equal(expected, Show(error));
        var origin = identifier == "missing" ? ElabUrl : SharedUrl;
        Assert.Equal(new RelatedModuleLocation(origin, null, null), error.RelatedModule);
        Assert.Equal($"while evaluating call to F: [while loading {origin}] " + ClosedListReport(identifier), error.Message);
    }

    [Fact]
    public async Task EqualRowsInDistinctUnits_KeepTheirOrigins_AndRepeatedImportsReportOnce()
    {
        const string source = "A = load('" + SharedUrl + "')\nB = load('" + FaultyUrl + "')\nC = load('" + SharedUrl + "')\nF() = rate\n1";
        var analysis = new Library();
        var parsed = await Parser.ParseAsync(source, analysis.Options());
        Assert.Equal(["shared", "faulty"], analysis.Fetched);
        Assert.Equal(["UndeclaredIdentifier @ 1:1-1:2", "UndeclaredIdentifier @ 2:1-2:2", "UndeclaredIdentifier @ 4:7-4:11"],
            parsed.Diagnostics.Select(Show));
        Assert.Equal([SharedUrl, FaultyUrl, null], parsed.Diagnostics.Select(d => d.RelatedModule?.CanonicalUrl));
        Assert.Equal(ClosedListReport("rate"), parsed.Diagnostics[2].Message);

        var execution = new Library();
        var failed = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(source, execution.Options()));
        Assert.Equal(analysis.Fetched, execution.Fetched);
        Assert.Equal(parsed.Diagnostics.Select(d => (Show(d), d.RelatedModule, d.Message)),
            failed.Errors.Select(e => (Show(e), e.RelatedModule, e.Message)));
    }

    [Fact]
    public async Task IdenticalModuleTexts_AtTwoUrls_EachNameTheirOwnUrl()
    {
        // Whole value-equal module roots, not only equal rows: the origin follows each root's declaration token.
        var modules = new Dictionary<string, string>(Texts) { [TwinUrl] = Texts[SharedUrl], [FaultyUrl] = Texts[SharedUrl] };
        const string source = "A = load('" + TwinUrl + "')\nB = load('" + FaultyUrl + "')\n1";
        var analysis = new Library(modules);
        var parsed = await Parser.ParseAsync(source, analysis.Options());
        Assert.Equal(["twin", "faulty"], analysis.Fetched);
        Assert.Equal(["UndeclaredIdentifier @ 1:1-1:2", "UndeclaredIdentifier @ 2:1-2:2"], parsed.Diagnostics.Select(Show));
        Assert.Equal([TwinUrl, FaultyUrl], parsed.Diagnostics.Select(d => d.RelatedModule?.CanonicalUrl));
        Assert.Equal(new[] { TwinUrl, FaultyUrl }.Select(url => $"[while loading {url}] " + ClosedListReport("rate")),
            parsed.Diagnostics.Select(d => d.Message));

        var execution = new Library(modules);
        var failed = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(source, execution.Options()));
        Assert.Equal(analysis.Fetched, execution.Fetched);
        Assert.Equal(parsed.Diagnostics.Select(d => (Show(d), d.RelatedModule, d.Message)),
            failed.Errors.Select(e => (Show(e), e.RelatedModule, e.Message)));
    }

    [Fact]
    public async Task DisplayBoundsTheUrl_WhileBothSurfacesKeepTheWholeCanonicalTarget()
    {
        var url = Prefix + new string('a', 211) + ".kat";
        var source = "M = load('" + url.Replace(Host, "MODULES.EXAMPLE", StringComparison.Ordinal) + "#part')\n1";
        var library = new Dictionary<string, string> { [url] = Texts[ElabUrl] };
        var analysis = new Library(library);
        var diagnostic = Assert.Single((await Parser.ParseAsync(source, analysis.Options())).Diagnostics);
        Assert.Equal($"[while loading {url[..200]}...] " + ClosedListReport("missing"), diagnostic.Message);
        Assert.Equal(new RelatedModuleLocation(url, null, null), diagnostic.RelatedModule);
        var execution = new Library(library);
        var error = Assert.Single(Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(source, execution.Options())).Errors);
        Assert.Equal((Show(diagnostic), diagnostic.Message, diagnostic.RelatedModule), (Show(error), error.Message, error.RelatedModule));
        Assert.Equal([new string('a', 211)], analysis.Fetched);
        Assert.Equal(analysis.Fetched, execution.Fetched);
    }

    [Theory]
    [InlineData("F(x) = { x = 1\nx }\nabs", DiagnosticCode.ParameterPropertyCollision)]
    [InlineData("open Missing\nabs", DiagnosticCode.UnresolvedOpenTarget)]
    [InlineData("open count\nabs", DiagnosticCode.IllegalInOpen)]
    [InlineData("G = { a, b = x, 1 }\n1", DiagnosticCode.ExplicitParametersRequireOutput)]
    [InlineData("F(x) = x\nG(y) = F\n1", DiagnosticCode.UnforwardableParameter)]
    [InlineData("F(x) = ~x + 1\n1", DiagnosticCode.InvalidGraceMarker)]
    [InlineData("G(x) = { public F(z) = z + x\n0 }\nG.F(1)", DiagnosticCode.LocalOnlyProperty)]
    // A provisional dot miss becomes certain only when the resolver settles A.
    [InlineData("Mk(n) = n + 1\nA = Mk(x).Algorithm\nPick(0) = 0\nPick(n) = A.bar + n\nPick(1)", DiagnosticCode.UndeclaredIdentifier)]
    [InlineData(null, DiagnosticCode.SelfDependentInferredParameters)]
    public async Task EachPassNamesTheInnerUnit(string? text, DiagnosticCode code)
    {
        const string source = "Lib = load('" + ValidUrl + "')\n1";
        var modules = new Dictionary<string, string>(Texts) { [SharedUrl] = text ?? StaticStructureWitnessSources.Cases["A.3.2"] };
        var analysis = new Library(modules);
        var parse = await Parser.ParseAsync(source, analysis.Options());
        Assert.Equal(["valid", "shared"], analysis.Fetched);
        Assert.NotEmpty(parse.Diagnostics);
        Assert.All(parse.Diagnostics, d =>
        {
            Assert.Equal(code, d.Code);
            Assert.Equal("1:1-1:4", Show(d.Span));
            Assert.Equal(new RelatedModuleLocation(SharedUrl, null, null), d.RelatedModule);
            Assert.StartsWith($"[while loading {SharedUrl}] ", d.Message, StringComparison.Ordinal);
        });
        var execution = new Library(modules);
        var failed = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(source, execution.Options()));
        Assert.Equal(analysis.Fetched, execution.Fetched);
        Assert.Equal(parse.Diagnostics.Select(d => (Show(d), d.RelatedModule, d.Message)),
            failed.Errors.Select(e => (Show(e), e.RelatedModule, e.Message)));
    }

    [Theory]
    [InlineData("public X = y * 10", KatLangErrorCode.DeferredBranchForwardsEnclosingParameter, ValidUrl)]
    [InlineData("F() = missing\npublic X = 1", KatLangErrorCode.UndeclaredIdentifier, SharedUrl)]
    public async Task AFamilyWrittenInAModule_StartsInItsOwnUnit_AndMayEnterAnother(
        string inner, KatLangErrorCode code, string origin)
    {
        const string source = "open '" + ValidUrl + "'\nOuter(1)";
        var modules = new Dictionary<string, string>
        {
            [ValidUrl] = "public Outer(y) = {\n  F(0) = 0\n  F(n) = { open '" + SharedUrl + "'\n    X }\n  F(1)\n}\n",
            [SharedUrl] = inner,
        };
        var analysis = new Library(modules);
        Assert.Empty((await Parser.ParseAsync(source, analysis.Options())).Diagnostics);
        Assert.Equal(["valid"], analysis.Fetched);
        var execution = new Library(modules);
        var failure = Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(source, execution.Options()));
        var error = Assert.Single(failure.Errors);
        Assert.Equal(["valid", "shared"], execution.Fetched);
        Assert.Equal(code, error.Code);
        Assert.Equal("1:6-1:41", Show(error.Span));
        Assert.Equal(new RelatedModuleLocation(origin, null, null), error.RelatedModule);
        Assert.Contains($"[while loading {origin}] ", error.Message, StringComparison.Ordinal);
    }

    // ── Where the association to the originating module is still known (friend access) ───────────

    [Fact]
    public async Task TheLoaderCachesTheFaultyView_AndEveryImportSharesThatOneLocationlessInstance()
    {
        // The loader alone: elaboration errors are not its errors, so the faulty module is cached by
        // its canonical URL like any valid one, and that view is the value of every holder.
        var library = new Library();
        var loaderDiagnostics = new DiagnosticBag();
        var loader = new ModuleLoader(loaderDiagnostics, library.Download, [Host]);
        var raw = Parser.ParseSyntax("Lib = load('" + ValidUrl + "')\nS = load('" + SharedUrl + "')\nLib.Value + S.Value");
        Assert.False(raw.HasErrors);
        var elaborated = await loader.ElaborateAsync(raw.SyntaxRoot);
        Assert.Empty(loaderDiagnostics);
        Assert.Equal(["valid", "shared"], library.Fetched);

        var valid = Assert.IsType<Algorithm.User>(loader.CachedViewOf(ValidUrl));
        var shared = Assert.IsType<Algorithm.User>(loader.CachedViewOf(SharedUrl));
        Assert.True(shared.IsModuleRoot);
        Assert.Same(valid, Member(elaborated, "Lib").Value);
        Assert.Same(shared, Member(elaborated, "S").Value);
        Assert.Same(shared, Member(valid, "Shared").Value);

        // Only the document's own holders carry a site; the nested holder and the whole view carry none.
        Assert.Equal(new SourceSpan(1, 1, 1, 4), Member(elaborated, "Lib").FirstDeclarationSpan);
        Assert.Equal(new SourceSpan(2, 1, 2, 2), Member(elaborated, "S").FirstDeclarationSpan);
        Assert.Null(Member(valid, "Shared").FirstDeclarationSpan);
        LocationlessAssertion.AssertLocationless(valid);

        // The published tree keeps the sharing: one module declaration per URL, which the passes
        // elaborate (and report) once.
        var parse = await Parser.ParseAsync("Lib = load('" + ValidUrl + "')\nS = load('" + SharedUrl + "')\nLib.Value + S.Value", new Library().Options());
        Assert.Equal(["UndeclaredIdentifier @ 1:1-1:4"], parse.Diagnostics.Select(Show));
        Assert.Same(Member(parse.Root, "S").Value, Member(Member(parse.Root, "Lib").Value, "Shared").Value);
    }

    [Fact]
    public async Task ValueEqualityConfusesTheTwoModules_ButTheModuleRootsDeclarationTokenTellsThemApart()
    {
        var library = new Library();
        var loader = new ModuleLoader(new DiagnosticBag(), library.Download, [Host]);
        var importer = Parser.ParseSyntax("Lib = load('" + ValidUrl + "')\n1");
        Assert.False(importer.HasErrors);
        await loader.ElaborateAsync(importer.SyntaxRoot);
        var valid = Assert.IsType<Algorithm.User>(loader.CachedViewOf(ValidUrl));
        var shared = Assert.IsType<Algorithm.User>(loader.CachedViewOf(SharedUrl));

        // The same spelling gives equal locationless rows, so a table keyed by value names the module
        // registered first for the other one's `rate`; keyed by reference, it cannot be confused.
        var validRow = Assert.Single(Member(valid, "Scaled").Value.Output);
        var sharedRow = Assert.Single(Member(shared, "Scaled").Value.Output);
        Assert.Equal(validRow, sharedRow);
        Assert.NotSame(validRow, sharedRow);
        var byValue = new Dictionary<Expr, string> { [validRow] = ValidUrl };
        Assert.Equal(ValidUrl, byValue[sharedRow]);
        var byReference = new Dictionary<Expr, string>(ReferenceEqualityComparer.Instance) { [validRow] = ValidUrl };
        Assert.False(byReference.ContainsKey(sharedRow));

        // Each module root has its own declaration token, distinct from a fresh parse of the same text.
        Assert.NotNull(shared.Declaration);
        Assert.NotSame(valid.Declaration, shared.Declaration);
        Assert.Equal(ValidUrl, loader.ModuleUnits.OriginOf(valid));
        Assert.Equal(SharedUrl, loader.ModuleUnits.OriginOf(shared));
        var reparsed = Parser.ParseSyntax(Texts[SharedUrl]);
        Assert.False(reparsed.HasErrors);
        Assert.NotSame(shared.Declaration, reparsed.SyntaxRoot.Declaration);

        // The token survives every pass: a selected branch publishes a new instance of its module
        // declaration that keeps the cached view's token.
        var deferred = await Parser.ParseAsync(Branch("  T = load('" + TwinUrl + "')\n  T.Value + n") + "F(1)", new Library().Options());
        Assert.Empty(deferred.Diagnostics);
        var family = Assert.IsType<Algorithm.Conditional>(Member(deferred.Root, "F").Value);
        var region = Assert.IsType<DeferredModuleRegion>(family.Branches[1].Body.DeferredRegion);
        var materialized = await region.MaterializeAsync(default);
        Assert.False(materialized.IsError);
        var view = Assert.IsType<Algorithm.User>(region.Loader.CachedViewOf(TwinUrl));
        var published = Member(materialized.Value, "T").Value;
        Assert.NotSame(view, published);
        Assert.NotNull(view.Declaration);
        Assert.Same(view.Declaration, published.Declaration);
        Assert.Equal(TwinUrl, region.Loader.ModuleUnits.OriginOf(published));
    }
}
