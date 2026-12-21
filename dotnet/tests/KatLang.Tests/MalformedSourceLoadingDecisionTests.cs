using System.Collections.Concurrent;
using KatLang.Semantics;

namespace KatLang.Tests;

/// <summary>
/// Current behavior behind <c>docs/design/malformed-source-loading-owner-decision-brief-2026-12.md</c>:
/// what a document whose own parse reported an error fetches, and what a module whose parse fails
/// reports. Every observation goes through the public parse and run surfaces
/// (<see cref="Parser.ParseAsync"/>, <see cref="KatLangEngine.RunAsync"/>, and the synchronous
/// <see cref="Parser.Parse(string, RunOptions?)"/> / <see cref="KatLangEngine.Run"/>) with a
/// deterministic in-memory downloader that records each request in order and a host operation
/// <c>Probe()</c> that records whether evaluation started. RUN-04 settles acquisition (F-B).
/// RUN-04 also identifies the innermost faulty module and separates the two coordinate spaces.
/// </summary>
public sealed class MalformedSourceLoadingDecisionTests
{
    private const string Host = "modules.example";
    private const string Prefix = "https://" + Host + "/";

    private const string GoodUrl = Prefix + "good.kat";
    private const string ChainUrl = Prefix + "chain.kat";
    private const string TypoUrl = Prefix + "typo.kat";
    private const string LexicalUrl = Prefix + "lexical.kat";
    private const string TwoErrorsUrl = Prefix + "twoerrors.kat";
    private const string HtmlUrl = Prefix + "html.kat";
    private const string ReservedUrl = Prefix + "reserved.kat";
    private const string MixedFirstUrl = Prefix + "mixedfirst.kat";
    private const string MixedLaterUrl = Prefix + "mixedlater.kat";
    private const string DeepUrl = Prefix + "deep.kat";
    private const string DeepReservedUrl = Prefix + "deepreserved.kat";
    private const string ElabUrl = Prefix + "elab.kat";
    private const string WarnUrl = Prefix + "warn.kat";
    private const string NestedBadUrl = Prefix + "nestedbad.kat";
    private const string BrokenLoaderUrl = Prefix + "brokenloader.kat";
    private const string BigUrl = Prefix + "big.kat";
    private const string AbsentUrl = Prefix + "absent.kat";
    private const string TruncatedUrl = Prefix + "truncated.kat";
    private const string LexerFirstUrl = Prefix + "lexerfirst.kat";
    private static readonly string LongUrl = Prefix + new string('b', 211) + ".kat";
    private const string CancelUrl = Prefix + "cancel.kat";

    private const string LoadGood = "load('" + GoodUrl + "')";
    private const string LoadChain = "load('" + ChainUrl + "')";
    private const string LoadTypo = "load('" + TypoUrl + "')";
    private const string LoadLexical = "load('" + LexicalUrl + "')";
    private const string LoadTwoErrors = "load('" + TwoErrorsUrl + "')";
    private const string LoadHtml = "load('" + HtmlUrl + "')";
    private const string LoadReserved = "load('" + ReservedUrl + "')";
    private const string LoadMixedFirst = "load('" + MixedFirstUrl + "')";
    private const string LoadMixedLater = "load('" + MixedLaterUrl + "')";
    private const string LoadDeep = "load('" + DeepUrl + "')";
    private const string LoadDeepReserved = "load('" + DeepReservedUrl + "')";
    private const string LoadElab = "load('" + ElabUrl + "')";
    private const string LoadWarn = "load('" + WarnUrl + "')";
    private const string LoadNestedBad = "load('" + NestedBadUrl + "')";
    private const string LoadBrokenLoader = "load('" + BrokenLoaderUrl + "')";
    private const string LoadBig = "load('" + BigUrl + "')";
    private const string LoadAbsent = "load('" + AbsentUrl + "')";
    private const string LoadCancel = "load('" + CancelUrl + "')";

    /// <summary>A family whose second clause loads its module on demand, at line 3, column 7.</summary>
    private const string BranchPrefix = "F(0) = 42\nF(n) = {\n  M = ";
    private const string BranchSuffix = "\n  M.Value + n\n}\n";

    /// <summary>Six hundred nested groups: more than the parser accepts in any document.</summary>
    private static readonly string Deep = "Deep = " + new string('(', 600) + "1" + new string(')', 600);

    private static readonly Dictionary<string, string> Texts = new(StringComparer.Ordinal)
    {
        [TruncatedUrl] = "F(x) = 1\nF(0) = 2\nX = [1)",
        [LexerFirstUrl] = "X = [1)\n@",
        [LongUrl] = "@",
        [GoodUrl] = "public Value = 10\nValue",
        [ChainUrl] = "public Inner = " + LoadGood + "\nInner",
        // The group opened on line 3 is reported at the end of the text (line 4, column 2).
        [TypoUrl] = "public A = 1\npublic B = 2\npublic C = (1, 2\nA",
        [LexicalUrl] = "public A = 1\n@\nA",
        [TwoErrorsUrl] = "public A = [1)\npublic B = (2\nA",
        [HtmlUrl] = "<!doctype html>\n<html><body>Not found</body></html>",
        [ReservedUrl] = "public A = 1\npublic load = 5\nA",
        // A lexical error on line 1 precedes the reserved declaration on line 2.
        [MixedFirstUrl] = "@\npublic load = 5\n1",
        [MixedLaterUrl] = "public load = 5\nX = (1, 2\n1",
        [DeepUrl] = Deep + "\n1",
        [DeepReservedUrl] = "public load = 5\n" + Deep + "\n1",
        // Parses; its closed list names an undeclared identifier.
        [ElabUrl] = "F() = missing\npublic Value = 10\nValue",
        // Parses with one warning (Q-49).
        [WarnUrl] = "F(x) = 1\nF(0) = 2\npublic Value = F(0)\nValue",
        [NestedBadUrl] = "public Inner = " + LoadTypo + "\nInner",
        [BrokenLoaderUrl] = "public A = [1)\npublic B = " + LoadGood + "\nA",
        // 225 UTF-16 code units.
        [BigUrl] = "public Value = 10\n#" + new string('x', 200) + "\nValue",
    };

    private const string InvalidSourceAdvice =
        "the downloaded content is not valid KatLang source. Check that the URL is correct and points directly to a KatLang .kat file.";

    private const string Unreachable = "This clause is unreachable because the earlier 'F(x)' clause on line 1 matches every argument.";

    /// <summary>
    /// The deterministic downloader: serves <see cref="Texts"/>, fails an unknown address like a missing
    /// file, and cancels the run's source-processing token when asked for <see cref="CancelUrl"/>. It
    /// records every request in order, and <c>Probe()</c> counts the evaluations that reach it.
    /// </summary>
    private sealed class Library : IDisposable
    {
        private readonly CancellationTokenSource _cancel = new();
        private readonly ConcurrentQueue<string> _requests = new();
        private int _probeCalls;

        public CancellationToken Token => _cancel.Token;

        public string[] Fetched => [.. _requests.Select(static url => url[Prefix.Length..^".kat".Length])];

        public int ProbeCalls => Volatile.Read(ref _probeCalls);

        public CancellationToken EvaluationToken { get; init; }

        public RunOptions Options(SourceProcessingLimits? limits = null) => new()
        {
            DownloadCode = Download,
            AllowedHosts = [Host],
            HostOperations = ProbeOperation(),
            SourceProcessingCancellationToken = _cancel.Token,
            EvaluationCancellationToken = EvaluationToken,
            SourceProcessingLimits = limits,
        };

        public RunOptions WithoutDownloader() => new() { HostOperations = ProbeOperation() };

        public void Dispose() => _cancel.Dispose();

        private HostOperations ProbeOperation() => HostOperations.Create(HostOperation.Create("Probe", (_, _) =>
        {
            Interlocked.Increment(ref _probeCalls);
            return new Result.Atom(1);
        }));

        private ValueTask<string> Download(string url, CancellationToken cancellationToken)
        {
            _requests.Enqueue(url);
            if (url == CancelUrl)
            {
                _cancel.Cancel();
                throw new OperationCanceledException(_cancel.Token);
            }

            return Texts.TryGetValue(url, out var text)
                ? ValueTask.FromResult(text)
                : throw new InvalidOperationException("404 Not Found");
        }
    }

    private static string Show(SourceSpan? span)
        => span is { } s ? $"{s.Start.Line}:{s.Start.Column}-{s.End.Line}:{s.End.Column}" : "-";

    private static string Show(Diagnostic diagnostic)
        => (diagnostic.Severity == DiagnosticSeverity.Warning ? "warning " : "") + $"{diagnostic.Code} @ {Show(diagnostic.Span)}";

    private static string Show(KatLangError error) => $"{error.Code} @ {Show(error.Span)}";

    private static SourceProcessingLimits? Limits(string? limit)
    {
        if (limit is null)
            return null;
        var parts = limit.Split(' ');
        var value = int.Parse(parts[1], System.Globalization.CultureInfo.InvariantCulture);
        return parts[0] switch
        {
            "source" => new SourceProcessingLimits { MaxSourceLength = value },
            "aggregate" => new SourceProcessingLimits { MaxAggregateSourceLength = value },
            "modules" => new SourceProcessingLimits { MaxModuleCount = value },
            "diagnostics" => new SourceProcessingLimits { MaxDiagnosticCount = value },
            _ => throw new ArgumentOutOfRangeException(nameof(limit), limit, null),
        };
    }

    /// <summary>
    /// <see cref="Parser.ParseAsync"/> and then <see cref="KatLangEngine.RunAsync"/>, each with a fresh
    /// downloader: both fetch <paramref name="fetched"/> in that order, the parse lists exactly
    /// <paramref name="diagnostics"/>, the run is a <see cref="RunResult.ParseFailure"/> holding the
    /// error-severity entries of that list, and nothing is evaluated.
    /// </summary>
    private static async Task<(ParseResult Parse, RunResult.ParseFailure Run)> ExpectRefusal(
        string source, string? limit, string fetched, params string[] diagnostics)
    {
        using var parseLibrary = new Library();
        var parse = await Parser.ParseAsync(source, parseLibrary.Options(Limits(limit)));
        Assert.Equal(fetched.Split(' ', StringSplitOptions.RemoveEmptyEntries), parseLibrary.Fetched);
        Assert.Equal(0, parseLibrary.ProbeCalls);
        Assert.Equal(diagnostics, parse.Diagnostics.Select(Show));

        using var runLibrary = new Library();
        var run = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(source, runLibrary.Options(Limits(limit))));
        Assert.Equal(fetched.Split(' ', StringSplitOptions.RemoveEmptyEntries), runLibrary.Fetched);
        Assert.Equal(
            parse.Diagnostics.Where(static d => d.Severity == DiagnosticSeverity.Error).Select(static d => (Show(d), d.Message, d.RelatedModule)),
            run.Errors.Select(static e => (Show(e), e.Message, e.RelatedModule)));
        Assert.Equal(0, runLibrary.ProbeCalls);
        return (parse, run);
    }

    // RUN-04 (F-B). The initial syntax pass alone decides whether downloads can start.

    [Theory]
    // The unclosed group swallows the next line, directive included.
    [InlineData("X = (1, 2\nM = " + LoadGood + "\nM.Value + Probe()", null,
        "DeclarationInParentheses @ 2:1-2:2", "UnexpectedToken @ 3:18-3:18")]
    [InlineData("M = " + LoadGood + "\nX = [1)\nM.Value + Probe()", null, "UnexpectedToken @ 2:7-2:8")]
    [InlineData("@\nM = " + LoadGood + "\nM.Value + Probe()", null, "UnexpectedCharacter @ 1:1-1:2")]
    [InlineData("M = (" + LoadGood + ", 2\nM", null, "UnexpectedToken @ 2:2-2:2")]
    [InlineData("load(x) = x + 1\nAnswer = " + LoadGood + "\nAnswer", null, "ReservedLoadBinding @ 1:1-1:5")]
    [InlineData("open '" + GoodUrl + "'\nX = [1)\nValue + Probe()", null, "UnexpectedToken @ 2:7-2:8")]
    [InlineData("X = [1)\nA = " + LoadChain + "\nB = " + LoadChain + "\nA.Inner", "modules 1", "UnexpectedToken @ 1:7-1:8")]
    [InlineData("X = [1)\nM = " + LoadCancel + "\nM", null, "UnexpectedToken @ 1:7-1:8")]
    [InlineData("X = [1)\nM = " + LoadAbsent + "\nM", null, "UnexpectedToken @ 1:7-1:8")]
    [InlineData("X = [1)\nM = " + LoadWarn + "\nM.Value", null, "UnexpectedToken @ 1:7-1:8")]
    [InlineData("X = [1)\nM = " + LoadElab + "\nM.Value", null, "UnexpectedToken @ 1:7-1:8")]
    [InlineData("X = [1)\nM = " + LoadBig + "\nM", "aggregate 150", "UnexpectedToken @ 1:7-1:8")]
    // The skipped eager import makes the whole elaboration provisional, even for this local error.
    [InlineData("X = [1)\nF() = missing\nM = " + LoadGood + "\nM.Value", null, "UnexpectedToken @ 1:7-1:8")]
    // No extra report for a skipped import. An error dropped behind a warning still stops acquisition.
    [InlineData("M = " + LoadTypo + "\nX = [1)\nM", "diagnostics 1", "UnexpectedToken @ 2:7-2:8")]
    [InlineData("F(x) = 1\nF(0) = 2\nload = 1\nM = " + LoadGood + "\nM", "diagnostics 1",
        "warning UnreachableClauseAfterCatchAll @ 2:1-2:5", "DiagnosticCountExceeded @ -")]
    // Local checks still run, including admission of a different target.
    [InlineData("X = [1)\nM = " + LoadGood + "\nN = load('https://denied.example/a')\nM", null,
        "UnexpectedToken @ 1:7-1:8", "InvalidLoadUrl @ 3:5-3:37")]
    // With no eager import missing, ordinary eager elaboration still reports the closed-list error.
    [InlineData(BranchPrefix + LoadGood + BranchSuffix + "X = [1)\nG() = missing\nF(1)", null,
        "UnexpectedToken @ 6:7-6:8", "UndeclaredIdentifier @ 7:7-7:14")]
    public Task RootSyntaxErrors_PreventAllRequestsAndEvaluation(string source, string? limit, params string[] diagnostics)
        => ExpectRefusal(source, limit, "", diagnostics);

    [Theory]
    [InlineData("M = " + LoadBig + "\nM", "source 120", "big", "SourceLengthExceeded @ 1:5-1:44")]
    [InlineData("M = " + LoadBig + "\nM", "aggregate 150", "big", "AggregateSourceLengthExceeded @ 1:5-1:44")]
    [InlineData("M = " + LoadChain + "\nM", "modules 1", "chain", "ModuleCountExceeded @ 1:5-1:46")]
    [InlineData("M = " + LoadDeep + "\nM", null, "deep", "ModuleNestingTooDeep @ 1:5-1:45")]
    [InlineData("F() = missing\nM = " + LoadGood + "\nM.Value", null, "good", "UndeclaredIdentifier @ 1:7-1:14")]
    [InlineData("M = " + LoadAbsent + "\nN = " + LoadGood + "\nN.Value", null, "absent good", "LoadFetchFailed @ 1:5-1:47")]
    [InlineData("M = " + LoadTypo + "\nN = " + LoadGood + "\nN.Value", null, "typo good", "InvalidLoadedSource @ 1:5-1:45")]
    [InlineData("A = " + LoadChain + "\nB = " + LoadTypo + "\nC = " + LoadGood + "\nD = " + LoadAbsent + "\nA",
        null, "chain good typo absent", "InvalidLoadedSource @ 2:5-2:45", "LoadFetchFailed @ 4:5-4:47")]
    public Task AfterCleanSyntax_LaterErrorsDoNotSuppressSiblingRequests(
        string source, string? limit, string fetched, params string[] diagnostics)
        => ExpectRefusal(source, limit, fetched, diagnostics);

    [Fact]
    public Task LoaderReportsFollowTraversalAcrossPropertiesAndOutputRows()
    {
        // The output block comes first in the text, but the root's properties are visited first.
        const string source = "{\n  M = " + LoadAbsent + "\n  M\n}\nB = " + LoadTypo + "\nProbe()";
        return ExpectRefusal(source, null, "typo absent", "InvalidLoadedSource @ 5:5-5:45", "LoadFetchFailed @ 2:7-2:49");
    }

    [Fact]
    public async Task ACachedSplice_ChargesItsDistinctResolvedClosure()
    {
        const string source = "A = " + LoadChain + "\nB = " + LoadChain + "\nA.Inner.Value + Probe()";
        var closureLength = Texts[ChainUrl].Length + Texts[GoodUrl].Length;
        var admitting = source.Length + 2 * closureLength;
        await ExpectRefusal(source, $"aggregate {admitting - 1}", "chain good", "AggregateSourceLengthExceeded @ 2:5-2:46");
        await ExpectSuccess(source, Limits($"aggregate {admitting}"), ["chain", "good"]);
    }

    [Fact]
    public Task WarningOnlyRoot_LoadsEvenWithATruncatedList()
        => ExpectSuccess("F(x) = 1\nF(0) = 2\nF(1) = 3\nM = " + LoadGood + "\nM.Value + Probe()",
            Limits("diagnostics 1"), ["good"],
            "warning UnreachableClauseAfterCatchAll @ 2:1-2:5", "warning DiagnosticCountExceeded @ -");

    [Fact]
    public async Task CancellationDuringAnEagerFetch_ThrowsTheSourceToken()
    {
        const string source = "M = " + LoadCancel + "\nM";
        using (var library = new Library())
        {
            var cancelled = await Assert.ThrowsAnyAsync<OperationCanceledException>(() => Parser.ParseAsync(source, library.Options()));
            Assert.Equal(library.Token, cancelled.CancellationToken);
            Assert.Equal(["cancel"], library.Fetched);
        }

        using (var library = new Library())
        {
            var cancelled = await Assert.ThrowsAnyAsync<OperationCanceledException>(() => KatLangEngine.RunAsync(source, library.Options()));
            Assert.Equal(library.Token, cancelled.CancellationToken);
            Assert.Equal(["cancel"], library.Fetched);
            Assert.Equal(0, library.ProbeCalls);
        }
    }

    [Fact]
    public async Task SkippedImport_KeepsLocalBindingsAndFailsBeforeEvaluationCancellation()
    {
        const string source = "M = " + LoadGood + "\nX = [1)\nM.Value + Probe() + random\nLocal(x) = x\nLocal(1)";
        using var analysis = new Library();
        var parse = await Parser.ParseAsync(source, analysis.Options());
        Assert.Empty(analysis.Fetched);
        Assert.Equal(["UnexpectedToken @ 2:7-2:8"], parse.Diagnostics.Select(Show));
        var model = SemanticModelBuilder.Build(parse);
        var value = model.FindResolutionAt(new SourcePosition(3, 3));
        Assert.NotNull(value);
        Assert.Equal(IdentifierClassification.DeferredModuleReference, value.Classification);
        Assert.Null(value.ResolvedProperty);
        var local = model.FindResolutionAt(new SourcePosition(5, 1));
        Assert.NotNull(local);
        Assert.Equal(IdentifierClassification.PropertyReference, local.Classification);
        Assert.Equal(new SourceSpan(4, 1, 4, 6), local.ResolvedDeclaration?.Span);

        using var execution = new Library { EvaluationToken = new CancellationToken(canceled: true) };
        var failure = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(source, execution.Options()));
        Assert.Equal("UnexpectedToken @ 2:7-2:8", Show(Assert.Single(failure.Errors)));
        Assert.Empty(execution.Fetched);
        Assert.Equal(0, execution.ProbeCalls);
    }

    [Fact]
    public async Task EditingAnOpen_ResolvesTheImportOnlyWhileTheDocumentParses()
    {
        foreach (var broken in new[] { true, false, true })
        {
            using var library = new Library();
            var source = "open '" + GoodUrl + "'\n" + (broken ? "X = [1)" : "X = [1]") + "\nValue";
            var parse = await Parser.ParseAsync(source, library.Options());
            Assert.Equal(broken ? [] : new[] { "good" }, library.Fetched);
            Assert.Equal(broken ? new[] { "UnexpectedToken @ 2:7-2:8" } : [], parse.Diagnostics.Select(Show));

            var model = SemanticModelBuilder.Build(parse);
            Assert.Equal(new SourceSpan(2, 1, 2, 2), model.FindPropertyAt(new SourcePosition(2, 1))?.Declaration?.Span);
            var value = model.FindResolutionAt(new SourcePosition(3, 1));
            Assert.NotNull(value);
            Assert.Equal("Value", value.Occurrence.Name);
            Assert.Null(value.ResolvedDeclaration);
            if (broken)
            {
                Assert.Equal(IdentifierClassification.DeferredModuleReference, value.Classification);
                Assert.Null(value.ResolvedProperty);
            }
            else
            {
                Assert.Equal(IdentifierClassification.PropertyReference, value.Classification);
                Assert.NotNull(value.ResolvedProperty);
            }
        }
    }

    // A failed module parse produces one report at the directive, with the first error
    // in the module's coordinates. Parse it directly to check the lexer/parser's own data.
    private static string Detail(string url, RelatedModuleLocation? related)
    {
        var first = SourceProvenance.ExpectFrontEndError(Texts[url]).First(d => d.Severity == DiagnosticSeverity.Error);
        Assert.Equal(new RelatedModuleLocation(url, first.Span, first.Message), related);
        var position = Assert.IsType<SourceSpan>(first.Span).Start;
        return $" First error at line {position.Line}, column {position.Column}: {first.Message}";
    }

    [Fact]
    public async Task FirstErrorSurvivesAWarningThatExhaustsTheModuleList()
    {
        var direct = Parser.Parse(Texts[TruncatedUrl], new RunOptions
        {
            SourceProcessingLimits = Limits("diagnostics 1"),
        });
        Assert.Equal([DiagnosticCode.UnreachableClauseAfterCatchAll, DiagnosticCode.DiagnosticCountExceeded],
            direct.Diagnostics.Select(d => d.Code));
        var (parse, _) = await ExpectRefusal($"M = load('{TruncatedUrl}')\n1", "diagnostics 1", "truncated",
            "InvalidLoadedSource @ 1:5-1:50");
        var diagnostic = Assert.Single(parse.Diagnostics);
        Assert.Equal(new SourceSpan(3, 7, 3, 8), diagnostic.RelatedModule?.Span);
        Assert.EndsWith(Detail(TruncatedUrl, diagnostic.RelatedModule), diagnostic.Message, StringComparison.Ordinal);
    }

    [Fact]
    public async Task LongUrlIsAbbreviatedOnlyInText()
    {
        var (parse, _) = await ExpectRefusal($"M = load('{LongUrl}')\n1", null, new string('b', 211),
            $"InvalidLoadedSource @ 1:5-1:{LongUrl.Length + 13}");
        var diagnostic = Assert.Single(parse.Diagnostics);
        Assert.Equal($"load: cannot load '{LongUrl[..200]}...': {InvalidSourceAdvice} First error at line 1, column 1: Unexpected character: '@'.",
            diagnostic.Message);
        Assert.Equal(new RelatedModuleLocation(LongUrl, new SourceSpan(1, 1, 1, 2), "Unexpected character: '@'."), diagnostic.RelatedModule);
    }

    [Theory]
    // The lexer reports the second line before the parser finds the mismatched closer on line one.
    [InlineData("M = load('" + LexerFirstUrl + "')\n1", "lexerfirst", LexerFirstUrl, "1:5-1:51")]
    [InlineData("M = " + LoadTypo + "\nProbe()", "typo", TypoUrl, "1:5-1:45")]
    [InlineData("M = " + LoadLexical + "\nProbe()", "lexical", LexicalUrl, "1:5-1:48")]
    [InlineData("M = " + LoadTwoErrors + "\nProbe()", "twoerrors", TwoErrorsUrl, "1:5-1:50")]
    [InlineData("open '" + TypoUrl + "'\nProbe()", "typo", TypoUrl, "1:6-1:40")]
    // The malformed module is reached through a valid one: the document's import site names the inner URL.
    [InlineData("M = " + LoadNestedBad + "\nProbe()", "nestedbad typo", TypoUrl, "1:5-1:50")]
    [InlineData("G = " + LoadGood + "\nM = " + LoadTypo + "\nG.Value + Probe()", "good typo", TypoUrl, "2:5-2:45")]
    public async Task AMalformedModule_IsOneInvalidLoadedSource_AtTheImportSite_WithItsFirstError(
        string source, string fetched, string named, string site)
    {
        var (parse, _) = await ExpectRefusal(source, null, fetched, $"InvalidLoadedSource @ {site}");
        var diagnostic = Assert.Single(parse.Diagnostics);
        Assert.Equal($"load: cannot load '{named}': {InvalidSourceAdvice}" + Detail(named, diagnostic.RelatedModule), diagnostic.Message);
    }

    [Fact]
    public async Task AMalformedModule_IsFetchedAndReportedAgain_AtEveryWrittenSite()
    {
        // A failed module is not cached.
        var (parse, _) = await ExpectRefusal("A = " + LoadTypo + "\nB = " + LoadTypo + "\nProbe()", null, "typo typo",
            "InvalidLoadedSource @ 1:5-1:45", "InvalidLoadedSource @ 2:5-2:45");
        Assert.All(parse.Diagnostics, d => Assert.Equal($"load: cannot load '{TypoUrl}': {InvalidSourceAdvice}" + Detail(TypoUrl, d.RelatedModule), d.Message));
    }

    [Theory]
    [InlineData("A = " + LoadAbsent, "B = " + LoadTypo, "absent", "typo",
        KatLangErrorCode.LoadFetchFailed, KatLangErrorCode.InvalidLoadedSource)]
    [InlineData("B = " + LoadTypo, "A = " + LoadAbsent, "typo", "absent",
        KatLangErrorCode.InvalidLoadedSource, KatLangErrorCode.LoadFetchFailed)]
    public async Task TwoFailedLoads_ReportBothAtRoot_AndOnlyTheFirstOnSelection(
        string first, string second, string firstModule, string secondModule, KatLangErrorCode firstError, KatLangErrorCode secondError)
    {
        // Pin these two traversals without assuming a general diagnostic order.
        var declarations = first + "\n" + second + "\n";
        var family = "F(0) = 42\nF(n) = {\n" + declarations + "7\n}\n";

        using var root = new Library();
        var initial = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(declarations + "7", root.Options()));
        Assert.Equal([firstError, secondError], initial.Errors.Select(error => error.Code));
        Assert.Equal([firstModule, secondModule], root.Fetched);

        using var selected = new Library();
        var deferred = Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(family + "F(1)", selected.Options()));
        Assert.Equal(firstError, Assert.Single(deferred.Errors).Code);
        Assert.Equal([firstModule, secondModule], selected.Fetched);

        using var skipped = new Library();
        var success = Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(family + "F(0)", skipped.Options()));
        Assert.Equal(new Result.Atom(42), success.Value);
        Assert.Empty(skipped.Fetched);
    }

    [Theory]
    // A branch that loads its module on demand: the parse fetches only the eager modules; selecting the
    // branch fetches its module during evaluation, and that evaluation fails at the branch's own directive.
    [InlineData(BranchPrefix + LoadTypo + BranchSuffix + "Probe() + F(1)", "", "typo", TypoUrl, "3:7-3:47")]
    [InlineData(BranchPrefix + LoadLexical + BranchSuffix + "Probe() + F(1)", "", "lexical", LexicalUrl, "3:7-3:50")]
    [InlineData(BranchPrefix + LoadNestedBad + BranchSuffix + "Probe() + F(1)", "", "nestedbad typo", TypoUrl, "3:7-3:52")]
    // The run stops at the first failed selection, after one fetch.
    [InlineData(BranchPrefix + LoadTypo + BranchSuffix + "Probe() + F(1) + F(2)", "", "typo", TypoUrl, "3:7-3:47")]
    [InlineData("G = " + LoadGood + "\n" + BranchPrefix + LoadTypo + BranchSuffix + "G.Value + Probe() + F(1)", "good", "good typo",
        TypoUrl, "4:7-4:47")]
    public async Task ASelectedDeferredMalformedModule_FailsThatEvaluation_AtTheBranchsDirective(
        string source, string parsed, string fetched, string named, string site)
    {
        using var parseLibrary = new Library();
        var parse = await Parser.ParseAsync(source, parseLibrary.Options());
        Assert.Empty(parse.Diagnostics);
        Assert.Equal(parsed.Split(' ', StringSplitOptions.RemoveEmptyEntries), parseLibrary.Fetched);

        using var runLibrary = new Library();
        var failure = Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(source, runLibrary.Options()));
        var error = Assert.Single(failure.Errors);
        Assert.Equal($"InvalidLoadedSource @ {site}", Show(error));
        Assert.Equal($"while evaluating call to F: load: cannot load '{named}': {InvalidSourceAdvice}" + Detail(named, error.RelatedModule), error.Message);
        Assert.Equal(fetched.Split(' '), runLibrary.Fetched);
        Assert.Equal(1, runLibrary.ProbeCalls);
    }

    // Q-62: the reserved declaration is named even though a lexical error precedes it in the module.

    [Fact]
    public async Task AReservedDeclarationAfterAnEarlierModuleError_IsTheReportedClassification()
    {
        var (parse, _) = await ExpectRefusal("M = " + LoadMixedFirst + "\nProbe()", null, "mixedfirst", "ReservedLoadBinding @ 1:5-1:51");
        Assert.Equal(
            $"load: cannot load '{MixedFirstUrl}'. The module declares `load` at line 2, column 8. " +
            "The name is reserved for module imports. Rename that declaration and its uses in the module." +
            Detail(MixedFirstUrl, Assert.Single(parse.Diagnostics).RelatedModule),
            Assert.Single(parse.Diagnostics).Message);

        using var library = new Library();
        var failure = Assert.IsType<RunResult.EvalFailure>(
            await KatLangEngine.RunAsync(BranchPrefix + LoadMixedFirst + BranchSuffix + "Probe() + F(1)", library.Options()));
        var error = Assert.Single(failure.Errors);
        Assert.Equal("ReservedLoadBinding @ 3:7-3:53", Show(error));
        Assert.Equal(new RelatedModuleLocation(MixedFirstUrl, new SourceSpan(1, 1, 1, 2), "Unexpected character: '@'."), error.RelatedModule);
        Assert.Contains("The module declares `load` at line 2, column 8.", error.Message, StringComparison.Ordinal);
        Assert.Equal(["mixedfirst"], library.Fetched);
        Assert.Equal(1, library.ProbeCalls);
    }

    // ── Controls: no option of the brief changes these ─────────────────────────────────────────

    [Theory]
    [InlineData(TypoUrl, "UnexpectedToken @ 4:2-4:2")]
    [InlineData(TwoErrorsUrl, "UnexpectedToken @ 1:14-1:15", "UnexpectedToken @ 3:2-3:2")]
    [InlineData(MixedFirstUrl, "UnexpectedCharacter @ 1:1-1:2", "ReservedLoadBinding @ 2:8-2:12")]
    public void TheSameModuleTextParsedDirectly_HasItsOwnCoordinatesAndReportOrder(string url, params string[] errors)
        => Assert.Equal(errors, SourceProvenance.ExpectFrontEndError(Texts[url]).Select(Show));

    [Fact]
    public async Task AValidDocument_FetchesItsModule_AndEvaluates()
    {
        const string source = "M = " + LoadGood + "\nX = [1]\nM.Value + Probe()";
        var parse = await ExpectSuccess(source, null, ["good"]);
        var value = SemanticModelBuilder.Build(parse).FindResolutionAt(new SourcePosition(3, 3));
        Assert.NotNull(value?.ResolvedProperty);
        Assert.Equal("Value", value.Occurrence.Name);
    }

    private static async Task<ParseResult> ExpectSuccess(
        string source, SourceProcessingLimits? limits, string[] fetched, params string[] diagnostics)
    {
        using var analysis = new Library();
        var parse = await Parser.ParseAsync(source, analysis.Options(limits));
        Assert.False(parse.HasErrors);
        Assert.Equal(diagnostics, parse.Diagnostics.Select(Show));
        Assert.Equal(fetched, analysis.Fetched);
        Assert.Equal(0, analysis.ProbeCalls);

        using var library = new Library();
        var result = await KatLangEngine.RunAsync(source, library.Options(limits));
        Assert.Equal("11", Assert.IsType<RunResult.Success>(result).ToDisplayString());
        Assert.Equal(fetched, library.Fetched);
        Assert.Equal(1, library.ProbeCalls);
        return parse;
    }

    [Theory]
    // A directive only a branch holds is never fetched by the parse, and a refused document never evaluates.
    [InlineData(BranchPrefix + LoadGood + BranchSuffix + "X = [1)\nF(1)", "UnexpectedToken @ 6:7-6:8")]
    [InlineData(BranchPrefix + LoadTypo + BranchSuffix + "X = [1)\nF(1)", "UnexpectedToken @ 6:7-6:8")]
    public Task ADeferredDirective_IsNeverFetched_WhenTheDocumentHasASyntaxError(string source, string error)
        => ExpectRefusal(source, null, "", error);

    [Fact]
    public void TheSynchronousSurfaces_NeverFetch()
    {
        const string source = "M = " + LoadGood + "\nX = [1)\nM.Value + Probe()";
        using var library = new Library();

        // Without a downloader: the syntax error, then the unavailable directive.
        string[] expected = ["UnexpectedToken @ 2:7-2:8", "LoadElaborationUnavailable @ 1:5-1:45"];
        Assert.Equal(expected, Parser.Parse(source, library.WithoutDownloader()).Diagnostics.Select(Show));
        Assert.Equal(expected, Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source, library.WithoutDownloader())).Errors.Select(Show));

        // With one: refused before parsing.
        Assert.Throws<InvalidOperationException>(() => Parser.Parse(source, library.Options()));
        Assert.Throws<InvalidOperationException>(() => KatLangEngine.Run(source, library.Options()));
        Assert.Empty(library.Fetched);
        Assert.Equal(0, library.ProbeCalls);
    }

    [Fact]
    public async Task AMalformedModule_FetchesNoneOfItsOwnDirectives()
    {
        // The module writes a valid directive after its syntax error; only the module itself is fetched.
        using var library = new Library();
        var parse = await Parser.ParseAsync("M = " + LoadBrokenLoader + "\nProbe()", library.Options());
        Assert.Equal(new SourceSpan(1, 5, 1, 53), Assert.Single(parse.Diagnostics).Span);
        Assert.Equal(["brokenloader"], library.Fetched);
    }

    [Fact]
    public async Task AnHtmlResponse_KeepsItsOwnAdvice()
    {
        var (parse, _) = await ExpectRefusal("M = " + LoadHtml + "\nProbe()", null, "html", "InvalidLoadedSource @ 1:5-1:45");
        Assert.Equal(
            $"load: cannot load '{HtmlUrl}': the URL returned HTML instead of KatLang source. " +
            "Check that the URL is correct and points directly to a KatLang .kat file." +
            Detail(HtmlUrl, Assert.Single(parse.Diagnostics).RelatedModule),
            Assert.Single(parse.Diagnostics).Message);
    }

    [Theory]
    // Q-62: the first reserved declaration is named; another syntax error after it changes nothing.
    [InlineData("M = " + LoadReserved + "\nProbe()", "reserved", ReservedUrl, "ReservedLoadBinding @ 1:5-1:49", "line 2, column 8")]
    [InlineData("M = " + LoadMixedLater + "\nProbe()", "mixedlater", MixedLaterUrl, "ReservedLoadBinding @ 1:5-1:51", "line 1, column 8")]
    // A structural refusal keeps its code, and still names a reserved declaration the parser reached.
    [InlineData("M = " + LoadDeep + "\nProbe()", "deep", DeepUrl, "ModuleNestingTooDeep @ 1:5-1:45", null)]
    [InlineData("M = " + LoadDeepReserved + "\nProbe()", "deepreserved", DeepReservedUrl, "ModuleNestingTooDeep @ 1:5-1:53", "line 1, column 8")]
    public async Task ReservedAndStructuralModuleRefusals_KeepTheirClassification(
        string source, string fetched, string named, string diagnostic, string? declaration)
    {
        var (parse, _) = await ExpectRefusal(source, null, fetched, diagnostic);
        var report = Assert.Single(parse.Diagnostics);
        var message = report.Message;
        Assert.Equal(named, report.RelatedModule?.CanonicalUrl);
        Assert.NotNull(report.RelatedModule?.ParserMessage);
        if (named != DeepUrl)
            Assert.EndsWith(Detail(named, report.RelatedModule), message, StringComparison.Ordinal);
        Assert.StartsWith(
            diagnostic.StartsWith("Reserved", StringComparison.Ordinal) ? $"load: cannot load '{named}'." : $"load: loading '{named}' at this position",
            message,
            StringComparison.Ordinal);
        if (declaration is null)
            Assert.DoesNotContain("declares `load`", message, StringComparison.Ordinal);
        else
            Assert.Contains($"The module declares `load` at {declaration}.", message, StringComparison.Ordinal);
    }

    [Fact]
    public async Task AModuleElaborationError_KeepsItsOwnCode_AtTheDeclaringName()
    {
        // The module parses, so no summary replaces the pass's own report; it is positioned at `M`.
        var (parse, _) = await ExpectRefusal("M = " + LoadElab + "\nProbe()", null, "elab", "UndeclaredIdentifier @ 1:1-1:2");
        Assert.Equal(new RelatedModuleLocation(ElabUrl, null, null), Assert.Single(parse.Diagnostics).RelatedModule);
        Assert.StartsWith($"[while loading {ElabUrl}] Identifier 'missing'", Assert.Single(parse.Diagnostics).Message, StringComparison.Ordinal);
    }

    [Fact]
    public async Task AModuleWarning_IsReportedAtTheImportSite_AndTheProgramRuns()
    {
        using var library = new Library();
        var parse = await Parser.ParseAsync("M = " + LoadWarn + "\nProbe()", library.Options());
        Assert.Equal(["warning UnreachableClauseAfterCatchAll @ 1:5-1:45"], parse.Diagnostics.Select(Show));
        Assert.Equal(new RelatedModuleLocation(WarnUrl, new SourceSpan(2, 1, 2, 5), Unreachable), Assert.Single(parse.Diagnostics).RelatedModule);
        Assert.Equal($"[while loading {WarnUrl}] {Unreachable}", Assert.Single(parse.Diagnostics).Message);

        using var runLibrary = new Library();
        Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync("M = " + LoadWarn + "\nProbe()", runLibrary.Options()));
        Assert.Equal(1, runLibrary.ProbeCalls);
    }

    [Theory]
    // Not selected: nothing is fetched and the program runs.
    [InlineData(BranchPrefix + LoadTypo + BranchSuffix + "F(0) + Probe()", "", "ok 43")]
    // Selected: a valid module, a reserved declaration, a structural refusal.
    [InlineData(BranchPrefix + LoadGood + BranchSuffix + "Probe() + F(1)", "good", "ok 12")]
    [InlineData(BranchPrefix + LoadReserved + BranchSuffix + "Probe() + F(1)", "reserved", "ReservedLoadBinding @ 3:7-3:51")]
    [InlineData(BranchPrefix + LoadDeep + BranchSuffix + "Probe() + F(1)", "deep", "ModuleNestingTooDeep @ 3:7-3:47")]
    public async Task DeferredSelections_Controls(string source, string fetched, string expected)
    {
        using var library = new Library();
        var observed = await KatLangEngine.RunAsync(source, library.Options()) switch
        {
            RunResult.Success success => "ok " + success.ToDisplayString(),
            RunResult.EvalFailure failure => Show(Assert.Single(failure.Errors)),
            var other => other.ToDisplayString(),
        };
        Assert.Equal(expected, observed);
        Assert.Equal(fetched.Split(' ', StringSplitOptions.RemoveEmptyEntries), library.Fetched);
        Assert.Equal(1, library.ProbeCalls);
    }

    [Fact]
    public async Task ADeferredFetchCancelled_ThrowsTheConfiguredToken()
    {
        using var library = new Library();
        var cancelled = await Assert.ThrowsAnyAsync<OperationCanceledException>(
            () => KatLangEngine.RunAsync(BranchPrefix + LoadCancel + BranchSuffix + "Probe() + F(1)", library.Options()));
        Assert.Equal(library.Token, cancelled.CancellationToken);
        Assert.Equal(["cancel"], library.Fetched);
        Assert.Equal(1, library.ProbeCalls);
    }
}
