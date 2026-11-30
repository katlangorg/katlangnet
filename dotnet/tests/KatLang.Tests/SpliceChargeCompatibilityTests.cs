using System.Numerics;
using KatLang.Evaluation;

namespace KatLang.Tests;

/// <summary>
/// The aggregate's splice charge (`evaluator-and-hosting.md` § SPLICES CHARGE THE AGGREGATE) after
/// the owner decision of 2026-11-30: option C′ of
/// `docs/design/splice-charge-owner-decision-brief-2026-11.md`, DISTINCT RESOLVED CLOSURE
/// accounting. C#-only host source-processing policy: Lean has no module loading and no source
/// budget.
///
/// <para><b>The rule.</b> The root and every module text accepted for parsing are charged once per
/// acceptance. A cache-hit splice charges the source of the distinct modules the cached view
/// resolved: the module itself and every module actually spliced while the view was built, each
/// canonical URL once, in UTF-16 code units. Every splice charges that closure again. A module
/// that several import paths reach inside one view is charged once per splice of that view; until
/// this decision it was charged once per path (the import graph unfolded into a tree).</para>
///
/// <para><b>How the pins are written.</b> Each expected total is a hand-written sum of the walk's
/// charges over the fixture's text lengths, and the totals of the decision brief's table are also
/// asserted as literals. Nothing is read from the production accounting. The randomized
/// comparison uses <see cref="ChargeModel"/>, an independent model of the rule written here; it
/// also carries the former rule, which gives the "before" figures.</para>
///
/// <para>Every downloader is deterministic and in memory — no network. The time limits are hang
/// guards, never latency claims.</para>
/// </summary>
public class SpliceChargeCompatibilityTests
{
    private const string Base = "https://katlang.org/splice-charge/";
    private static readonly TimeSpan WaitLimit = TimeSpan.FromSeconds(30);

    private static string Url(string name) => Base + name + ".kat";

    /// <summary>Another spelling of <see cref="Url"/>: host case, default port, a dot segment and a fragment.</summary>
    private static string Alias(string name) => "https://KATLANG.org:443/./splice-charge/" + name + ".kat#alias";

    // ── Harness ──────────────────────────────────────────────────────────────

    private sealed class Server(IReadOnlyDictionary<string, string> files)
    {
        public List<string> Requests { get; } = [];

        public ValueTask<string> Download(string url, CancellationToken cancellationToken)
        {
            lock (Requests)
                Requests.Add(url);
            return ValueTask.FromResult(files[url]);
        }

        public RunOptions Options(long? aggregateLimit, IReadOnlyList<string>? allowedHosts = null) => new()
        {
            DownloadCode = Download,
            AllowedHosts = allowedHosts,
            SourceProcessingLimits = aggregateLimit is { } limit
                ? new SourceProcessingLimits { MaxAggregateSourceLength = limit }
                : null,
        };
    }

    private static async Task<(ParseResult Parsed, Server Downloads)> Parse(
        string source, IReadOnlyDictionary<string, string> files, long? aggregateLimit, IReadOnlyList<string>? allowedHosts = null)
    {
        var server = new Server(files);
        return (await Parser.ParseAsync(source, server.Options(aggregateLimit, allowedHosts)), server);
    }

    private static async Task<(RunResult Result, Server Downloads)> Run(
        string source, IReadOnlyDictionary<string, string> files, long? aggregateLimit, IReadOnlyList<string>? allowedHosts = null)
    {
        var server = new Server(files);
        return (await KatLangEngine.RunAsync(source, server.Options(aggregateLimit, allowedHosts)), server);
    }

    /// <summary>Admitted at <paramref name="total"/>, refused by the aggregate one code unit below it.</summary>
    private static async Task<Server> AssertParseAdmitsExactly(
        string source, IReadOnlyDictionary<string, string> files, long total, IReadOnlyList<string>? allowedHosts = null)
    {
        var (fits, downloads) = await Parse(source, files, total, allowedHosts);
        Assert.Empty(fits.Diagnostics);

        var (over, _) = await Parse(source, files, total - 1, allowedHosts);
        Assert.Contains(over.Diagnostics, d => d.Code == DiagnosticCode.AggregateSourceLengthExceeded);
        return downloads;
    }

    /// <summary>
    /// The loader on its own, with the root's source charged as the front-end pipeline charges it:
    /// the run's budget and the cached closures are read directly.
    /// </summary>
    private sealed record Elaboration(ModuleLoader Loader, SourceProcessingBudget Budget, DiagnosticBag Diagnostics, Server Downloads);

    private static async Task<Elaboration> Elaborate(
        string source,
        IReadOnlyDictionary<string, string> files,
        Func<string, CancellationToken, ValueTask<string>>? download = null,
        IReadOnlyList<string>? allowedHosts = null,
        CancellationToken cancellationToken = default)
    {
        var syntax = Parser.ParseSyntax(source);
        Assert.False(syntax.HasErrors, string.Join(Environment.NewLine, syntax.Diagnostics.Select(d => d.Message)));
        var server = new Server(files);
        var diagnostics = new DiagnosticBag();
        var budget = new SourceProcessingBudget(SourceProcessingLimits.Default);
        Assert.True(budget.TryReserveAggregate(source.Length));
        var loader = new ModuleLoader(diagnostics, download ?? server.Download, allowedHosts, budget, cancellationToken);
        var elaboration = new Elaboration(loader, budget, diagnostics, server);
        await loader.ElaborateAsync(syntax.SyntaxRoot);
        return elaboration;
    }

    /// <summary>Every distinct deferred region reachable from <paramref name="root"/>, module content included.</summary>
    private static List<DeferredModuleRegion> Regions(Algorithm root)
    {
        var visited = new HashSet<object>(ReferenceEqualityComparer.Instance);
        var pending = new Stack<object>();
        var regions = new List<DeferredModuleRegion>();
        pending.Push(root);
        while (pending.TryPop(out var node))
        {
            if (!visited.Add(node))
                continue;
            if (node is Algorithm { DeferredRegion: { } region } && !regions.Contains(region))
                regions.Add(region);
            for (var index = 0; AstStructuralPreflight.TryGetChild(node, index, out var child); index++)
                pending.Push(child);
        }

        return regions;
    }

    /// <summary>The cached closure of <paramref name="url"/> in cache-commit order, the module itself last.</summary>
    private static string[] ClosureOf(ModuleLoader loader, string url) => [.. loader.ResolvedClosureOf(url)];

    private static Task<EvalResult<IReadOnlyList<Decimal128>>> RunFlat(Algorithm root, CancellationToken cancellationToken = default)
        => Evaluator.RunFlatAsync(new Expr.AlgorithmExpr(root), limits: null, cancellationToken);

    private static string Verdict(EvalResult<IReadOnlyList<Decimal128>> result)
        => result.IsError ? result.Error.Code.ToString() : "ok " + string.Join(", ", result.Value);

    private static async Task WaitForGate(ModuleLoader loader)
    {
        // An abandoned attempt releases the materialization gate last; acquiring it proves the
        // walk has unwound. The wait itself is cancelled on timeout so it cannot steal the gate.
        using var timeout = new CancellationTokenSource(WaitLimit);
        await loader.MaterializationGate.WaitAsync(timeout.Token);
        loader.MaterializationGate.Release();
    }

    /// <summary>
    /// A diamond ladder: the shared leaf <c>t0</c>; at level i the modules <c>ai</c> and
    /// <c>bi</c> each open <c>t(i-1)</c>, and <c>ti</c> opens both. <paramref name="depth"/>
    /// levels give 3·depth + 1 modules, 4·depth written load sites and 2^depth import paths from
    /// the top module to the leaf.
    /// </summary>
    private static Dictionary<string, string> Ladder(int depth, string leafPadding = "")
    {
        var files = new Dictionary<string, string>(StringComparer.Ordinal) { [Url("t0")] = "public T0 = 3" + leafPadding };
        for (var i = 1; i <= depth; i++)
        {
            var below = Url($"t{i - 1}");
            files[Url($"a{i}")] = $"open '{below}'\npublic A{i} = T{i - 1} + 1";
            files[Url($"b{i}")] = $"open '{below}'\npublic B{i} = T{i - 1} + 2";
            files[Url($"t{i}")] = $"open '{Url($"a{i}")}', '{Url($"b{i}")}'\npublic T{i} = A{i} + B{i}";
        }

        return files;
    }

    /// <summary>
    /// The ladder's hand-written closures: <c>ti</c> resolves itself, <c>ai</c>, <c>bi</c> and
    /// everything <c>t(i-1)</c> resolved, so the shared leaf is in each of them once.
    /// </summary>
    private static long LadderClosure(IReadOnlyDictionary<string, string> files, int level)
    {
        long closure = files[Url("t0")].Length;
        for (var i = 1; i <= level; i++)
            closure += files[Url($"t{i}")].Length + files[Url($"a{i}")].Length + files[Url($"b{i}")].Length;
        return closure;
    }

    private static long TextOf(IReadOnlyDictionary<string, string> files) => files.Values.Sum(text => (long)text.Length);

    // ── The approved column of the decision brief ────────────────────────────

    [Fact]
    public async Task ImportDag_ChargesEachSpliceTheDistinctClosureOfItsView()
    {
        // Formerly ImportDag_ChargesTheGraphUnfoldedIntoATree: 1,855, refused at the t2 re-splice of 781.
        var files = Ladder(3);
        var source = $"open '{Url("t3")}'\nT3";
        // The walk downloads all ten modules once. Its three cache hits are b1's splice of t0,
        // b2's of t1 and b3's of t2, each charging the closure of the spliced view.
        var total = source.Length + TextOf(files) + LadderClosure(files, 0) + LadderClosure(files, 1) + LadderClosure(files, 2);
        Assert.Equal(13, LadderClosure(files, 0));
        Assert.Equal(256, LadderClosure(files, 1));
        Assert.Equal(499, LadderClosure(files, 2));
        Assert.Equal(1_560, total);

        var (fits, downloads) = await Parse(source, files, total);
        Assert.Empty(fits.Diagnostics);
        Assert.Equal(files.Keys.Order(StringComparer.Ordinal), downloads.Requests.Order(StringComparer.Ordinal));

        // The last charge in walk order is b3's re-splice of t2: its closure, with t0 once.
        var (over, overDownloads) = await Parse(source, files, total - 1);
        var refused = Assert.Single(over.Diagnostics, d => d.Code == DiagnosticCode.AggregateSourceLengthExceeded);
        Assert.Contains(
            $"splicing the already loaded '{Url("t2")}' again (499 UTF-16 code units of distinct resolved module source) would bring total source to 1560 UTF-16 code units, over the maximum of 1559 UTF-16 code units.",
            refused.Message);
        // The splice is written inside b3: it is reported at the import site the document wrote.
        Assert.Equal(new SourcePosition(1, 6), refused.Span?.Start);
        Assert.Equal(files.Count, overDownloads.Requests.Count);
    }

    [Theory]
    [InlineData(1, 319, 2)]
    [InlineData(2, 818, 3)]
    [InlineData(3, 1_560, 4)]
    [InlineData(4, 2_545, 5)]
    public async Task SharedLeaf_IsChargedOncePerSpliceThatResolvesIt_NeverOncePerImportPath(int depth, long expectedTotal, int chargedCopies)
    {
        // Formerly SharedLeaf_IsChargedOncePerImportPath: 2, 4, 8, 16 copies (2^depth paths).
        // One more code unit in the shared leaf raises the smallest admitting aggregate by the
        // number of times the rule counts the leaf's text: its download, and once in each of the
        // `depth` cache-hit splices (of t0 … t(depth-1)), whose closures each hold it once.
        var files = Ladder(depth);
        var padded = Ladder(depth, leafPadding: " ");
        var source = $"open '{Url($"t{depth}")}'\nT{depth}";
        var total = source.Length + TextOf(files);
        for (var level = 0; level < depth; level++)
            total += LadderClosure(files, level);
        Assert.Equal(expectedTotal, total);

        await AssertParseAdmitsExactly(source, files, total);
        var downloads = await AssertParseAdmitsExactly(source, padded, total + chargedCopies);
        Assert.Single(downloads.Requests, url => url == Url("t0"));
    }

    [Fact]
    public async Task DeferredSelection_ReSplicingTheEagerImportDag_ChargesItsClosureAgain()
    {
        // Formerly …_ChargesItsUnfoldedWeightAgain: 1,700 (parse 919), a re-splice of 781.
        // The parse charges the DAG; the selected branch's re-splice of the top module charges
        // the top's closure, so a limit that admits the parse can still refuse the run at the
        // selection (an evaluation failure, after a clean parse).
        var files = Ladder(2);
        var top = Url("t2");
        var source = $"open '{top}'\nG(0) = 0\nG(n) = {{\n    open '{top}'\n    T2 + n\n}}\nG(1)\nT2";
        var parse = source.Length + TextOf(files) + LadderClosure(files, 0) + LadderClosure(files, 1);
        var total = parse + LadderClosure(files, 2);
        Assert.Equal(906, parse);
        Assert.Equal(1_405, total);

        var (fits, downloads) = await Run(source, files, total);
        var success = Assert.IsType<RunResult.Success>(fits);
        Assert.Equal(new Decimal128[] { 22m, 21m }, success.HostAtoms());
        Assert.Equal(files.Count, downloads.Requests.Count);

        var (over, overDownloads) = await Run(source, files, total - 1);
        var failure = Assert.IsType<RunResult.EvalFailure>(over);
        var error = Assert.Single(failure.Errors);
        Assert.Equal(KatLangErrorCode.AggregateSourceLengthExceeded, error.Code);
        Assert.Equal(new SourcePosition(4, 10), error.Span?.Start);
        Assert.Contains(
            $"splicing the already loaded '{top}' again (499 UTF-16 code units of distinct resolved module source) would bring total source to 1405 UTF-16 code units",
            error.Message);
        Assert.Equal(files.Count, overDownloads.Requests.Count);

        await AssertParseAdmitsExactly(source, files, parse);
    }

    [Fact]
    public async Task ReSplice_ExcludesAnUnselectedDependencyAlreadyCachedElsewhere()
    {
        var hidden = Url("hidden");
        var top = Url("top");
        const string hiddenText = "public V = 'é😀'";
        var topText = $"public G(0) = 0\npublic G(n) = {{\n    open '{hidden}'\n    n\n}}";
        var files = new Dictionary<string, string> { [hidden] = hiddenText, [top] = topText };
        var source = $"Known = load('{hidden}')\nA = load('{top}')\nB = load('{top}')\n0";
        // The root preloads hidden. The module names it only in a deferred branch. Its walk never
        // splices hidden, so its closure is the module alone although hidden is already cached.
        // String.Length is the UTF-16 charge, including the non-BMP character in hidden.
        var total = source.Length + hiddenText.Length + 2 * topText.Length;
        Assert.Equal(16, hiddenText.Length);
        Assert.Equal(376, total);

        var (fits, downloads) = await Parse(source, files, total);
        Assert.Empty(fits.Diagnostics);
        Assert.Equal([hidden, top], downloads.Requests);

        var (over, _) = await Parse(source, files, total - 1);
        var refused = Assert.Single(over.Diagnostics, d => d.Code == DiagnosticCode.AggregateSourceLengthExceeded);
        Assert.Equal(new SourcePosition(3, 5), refused.Span?.Start);
        Assert.Contains($"splicing the already loaded '{top}' again ({topText.Length} UTF-16 code units of distinct resolved module source)", refused.Message);
    }

    [Fact]
    public async Task ABranchMaterializedLater_ChargesItsOwnLoads_AndNeverChangesTheCachedClosure()
    {
        // The same module, then its branch is selected: the materialization's splice of hidden is
        // the selection's own charge. The module's closure was sealed when it was cached, so its
        // next splice still charges the module alone.
        var hidden = Url("hidden");
        var top = Url("top");
        const string hiddenText = "public V = 'é😀'";
        var topText = $"public G(0) = 0\npublic G(n) = {{\n    open '{hidden}'\n    n\n}}";
        var files = new Dictionary<string, string> { [hidden] = hiddenText, [top] = topText };
        var source = $"Known = load('{hidden}')\nA = load('{top}')\nF(0) = 0\nF(n) = {{\n    B = load('{top}')\n    B.G(n)\n}}\nA.G(1)\nF(2)";
        var server = new Server(files);
        var parsed = await SourceProvenance.ParseValidAsync(source, server.Options(aggregateLimit: null));
        var loader = Regions(parsed.Root)[0].Loader;
        var budget = loader.SourceBudget;
        var afterParse = source.Length + hiddenText.Length + topText.Length;
        Assert.Equal(afterParse, budget.AggregateSource);
        Assert.Equal(topText.Length, loader.SpliceChargeOf(top));
        Assert.Equal([top], ClosureOf(loader, top));

        var result = await RunFlat(parsed.Root).WaitAsync(WaitLimit);

        Assert.Equal("ok 1, 2", Verdict(result));
        // A.G(1) materializes top's branch: one splice of hidden. F(2) splices top: top alone.
        Assert.Equal(afterParse + hiddenText.Length + topText.Length, budget.AggregateSource);
        Assert.Equal(topText.Length, loader.SpliceChargeOf(top));
        Assert.Equal([top], ClosureOf(loader, top));
        Assert.Equal([hidden, top], server.Requests);
    }

    // ── Module identity and deferred source protection ───────────────────────

    [Fact]
    public async Task DistinctUrlsWithIdenticalText_AreTwoDownloads_AndNoSplice()
    {
        // Identity is the canonical URL, never the bytes (ModuleIdentityTests): each module is
        // charged once, as downloaded source, and nothing is a splice.
        const string text = "public V = 1";
        var files = new Dictionary<string, string> { [Url("m1")] = text, [Url("m2")] = text };
        var source = $"A = load('{Url("m1")}')\nB = load('{Url("m2")}')\nA.V + B.V";
        var total = source.Length + 2 * text.Length;
        Assert.Equal(139, total);

        var (fits, downloads) = await Parse(source, files, total);
        Assert.Empty(fits.Diagnostics);
        Assert.Equal([Url("m1"), Url("m2")], downloads.Requests);

        var (over, _) = await Parse(source, files, total - 1);
        var refused = Assert.Single(over.Diagnostics, d => d.Code == DiagnosticCode.AggregateSourceLengthExceeded);
        Assert.DoesNotContain("splicing the already loaded", refused.Message);
        Assert.Contains(Url("m2"), refused.Message);
    }

    [Fact]
    public async Task DistinctUrlsWithIdenticalText_AreTwoMembersOfAClosure()
    {
        // A view that resolves both twins is charged both texts at every later splice: nothing
        // is deduplicated by content.
        const string text = "public V = 1";
        var top = Url("twins");
        var topText = $"A = load('{Url("m1")}')\nB = load('{Url("m2")}')\npublic T = A.V + B.V";
        var files = new Dictionary<string, string> { [Url("m1")] = text, [Url("m2")] = text, [top] = topText };
        var source = $"X = load('{top}')\nY = load('{top}')\nX.T + Y.T";
        var total = source.Length + topText.Length + 2 * text.Length + (topText.Length + 2 * text.Length);

        var (fits, downloads) = await Run(source, files, total);
        Assert.Equal(new Decimal128[] { 4m }, Assert.IsType<RunResult.Success>(fits).HostAtoms());
        Assert.Equal([top, Url("m1"), Url("m2")], downloads.Requests);

        var (over, _) = await Parse(source, files, total - 1);
        var refused = Assert.Single(over.Diagnostics, d => d.Code == DiagnosticCode.AggregateSourceLengthExceeded);
        Assert.Contains($"({topText.Length + 2 * text.Length} UTF-16 code units of distinct resolved module source)", refused.Message);
    }

    [Fact]
    public async Task CanonicalAliases_AreOneMemberOfAClosure_AndOneDownload()
    {
        // Two spellings of one canonical URL are one module: one download, and one member of
        // every closure that resolves it, whichever spelling each site writes.
        const string leafText = "public V = 1";
        var leaf = Url("leaf");
        var top = Url("top");
        var topText = $"A = load('{leaf}')\nB = load('{Alias("leaf")}')\npublic T = A.V + B.V";
        var files = new Dictionary<string, string> { [leaf] = leafText, [top] = topText };
        var source = $"X = load('{Alias("top")}')\nY = load('{top}')\nX.T + Y.T";
        // top's walk: the download of leaf, then a cache hit of leaf through the alias. The second
        // splice of top charges its closure: top and leaf, each once.
        var total = source.Length + topText.Length + 2 * leafText.Length + (topText.Length + leafText.Length);

        var (fits, downloads) = await Run(source, files, total);
        Assert.Equal(new Decimal128[] { 4m }, Assert.IsType<RunResult.Success>(fits).HostAtoms());
        Assert.Equal([top, leaf], downloads.Requests);

        var (over, overDownloads) = await Parse(source, files, total - 1);
        var refused = Assert.Single(over.Diagnostics, d => d.Code == DiagnosticCode.AggregateSourceLengthExceeded);
        Assert.Equal(new SourcePosition(2, 5), refused.Span?.Start);
        Assert.Contains(
            $"splicing the already loaded '{top}' again ({topText.Length + leafText.Length} UTF-16 code units of distinct resolved module source)",
            refused.Message);
        Assert.Equal([top, leaf], overDownloads.Requests);
    }

    [Fact]
    public async Task SelectedBranches_EachChargeTheModuleAgain_SoRepeatedMaterializationStaysBounded()
    {
        // Three load-bearing branches open one leaf module. The first selection downloads it and
        // each later selection re-splices it, charging its text again: the aggregate bounds how
        // many materializations may re-process a completed module.
        const string module = "public V = 1";
        var files = new Dictionary<string, string> { [Url("m")] = module };
        var source = string.Concat(Enumerable.Range(0, 3).Select(i => $"G{i}(0) = 0\nG{i}(n) = {{\n    open '{Url("m")}'\n    V + n\n}}\n"))
            + "G0(1)\nG1(2)\nG2(3)";
        var total = source.Length + 3 * module.Length;
        Assert.Equal(302, total);

        var (fits, downloads) = await Run(source, files, total);
        var success = Assert.IsType<RunResult.Success>(fits);
        Assert.Equal(new Decimal128[] { 2m, 3m, 4m }, success.HostAtoms());
        Assert.Equal([Url("m")], downloads.Requests);

        var (over, overDownloads) = await Run(source, files, total - 1);
        var failure = Assert.IsType<RunResult.EvalFailure>(over);
        var error = Assert.Single(failure.Errors);
        Assert.Equal(KatLangErrorCode.AggregateSourceLengthExceeded, error.Code);
        Assert.Equal(new SourcePosition(13, 10), error.Span?.Start);
        Assert.Contains($"splicing the already loaded '{Url("m")}' again", error.Message);
        Assert.Equal([Url("m")], overDownloads.Requests);
    }

    [Fact]
    public async Task OneBranchSelectedRepeatedly_IsMaterializedAndChargedOnce()
    {
        const string module = "public V = 1";
        var files = new Dictionary<string, string> { [Url("m")] = module };
        var source = $"G(0) = 0\nG(n) = {{\n    open '{Url("m")}'\n    V + n\n}}\n" + string.Join("\n", Enumerable.Range(1, 8).Select(i => $"G({i})"));

        var (result, downloads) = await Run(source, files, source.Length + module.Length);

        Assert.Equal(Enumerable.Range(2, 8).Select(i => (Decimal128)i), Assert.IsType<RunResult.Success>(result).HostAtoms());
        Assert.Equal([Url("m")], downloads.Requests);
    }

    [Fact]
    public async Task UnselectedBranch_DoesNoSourceWork()
    {
        var files = new Dictionary<string, string> { [Url("m")] = "public V = 1" };
        var source = $"G(0) = 0\nG(n) = {{\n    open '{Url("m")}'\n    V + n\n}}\nG(0)";

        var (result, downloads) = await Run(source, files, source.Length);

        var success = Assert.IsType<RunResult.Success>(result);
        Assert.Equal(new Decimal128[] { 0m }, success.HostAtoms());
        Assert.Empty(downloads.Requests);
    }

    // ── Shapes: repeated imports, diamonds, non-ASCII text ───────────────────

    [Fact]
    public async Task RepeatedDirectImportsOfALeaf_EachChargeItsOwnText()
    {
        // A directly spliced leaf keeps exactly the charge it had before the decision: its closure
        // is itself. Twice in one scope, twice in one open list, and once in each of eight scopes.
        const string module = "public V = 1";
        var m = Url("m");
        var files = new Dictionary<string, string> { [m] = module };

        var holders = $"A = load('{m}')\nB = load('{m}')\nA.V + B.V";
        Assert.Equal(137, holders.Length + 2 * module.Length);
        Assert.Equal([m], (await AssertParseAdmitsExactly(holders, files, 137)).Requests);

        var openList = $"open '{m}', '{m}'\nV";
        Assert.Equal(115, openList.Length + 2 * module.Length);
        Assert.Equal([m], (await AssertParseAdmitsExactly(openList, files, 115)).Requests);

        var scopes = string.Concat(Enumerable.Range(0, 8).Select(i => $"P{i} = {{\n    open '{m}'\n    V + {i}\n}}\n"))
            + string.Join(" + ", Enumerable.Range(0, 8).Select(i => $"P{i}"));
        Assert.Equal(693, scopes.Length + 8 * module.Length);
        Assert.Equal([m], (await AssertParseAdmitsExactly(scopes, files, 693)).Requests);
    }

    [Fact]
    public async Task ReSplicedDiamond_CountsItsSharedLeafOnce()
    {
        var c = Url("c");
        var a = Url("a");
        var b = Url("b");
        var top = Url("top");
        const string cText = "public C = 1";
        var aText = $"open '{c}'\npublic A = C + 1";
        var bText = $"open '{c}'\npublic B = C + 2";
        var topText = $"open '{a}', '{b}'\npublic T = A + B";
        var files = new Dictionary<string, string> { [c] = cText, [a] = aText, [b] = bText, [top] = topText };
        var source = $"X = load('{top}')\nY = load('{top}')\nX.T + Y.T";
        // First walk: four downloads and b's cache hit of c. Second splice of top: top, a, b and
        // c once (the former rule charged c twice here, once per path).
        var firstWalk = topText.Length + aText.Length + bText.Length + 2 * cText.Length;
        var topClosure = topText.Length + aText.Length + bText.Length + cText.Length;
        var total = source.Length + firstWalk + topClosure;

        var (fits, downloads) = await Run(source, files, total);
        Assert.Equal(new Decimal128[] { 10m }, Assert.IsType<RunResult.Success>(fits).HostAtoms());
        Assert.Equal([top, a, c, b], downloads.Requests);

        var (over, _) = await Parse(source, files, total - 1);
        var refused = Assert.Single(over.Diagnostics, d => d.Code == DiagnosticCode.AggregateSourceLengthExceeded);
        Assert.Equal(new SourcePosition(2, 5), refused.Span?.Start);
        Assert.Contains($"splicing the already loaded '{top}' again ({topClosure} UTF-16 code units of distinct resolved module source)", refused.Message);
    }

    [Fact]
    public async Task NonAsciiSourceInsideAClosure_IsChargedInUtf16CodeUnits()
    {
        // 'é' is one UTF-16 code unit and two UTF-8 bytes; '😀' is two code units, four bytes and
        // one code point. The closure charges string.Length.
        const string leafText = "public V = 'é😀'";
        Assert.Equal(16, leafText.Length);
        Assert.Equal(19, System.Text.Encoding.UTF8.GetByteCount(leafText));
        Assert.Equal(15, leafText.EnumerateRunes().Count());
        var leaf = Url("wide-leaf");
        var top = Url("wide-top");
        var topText = $"open '{leaf}'\npublic T = 1";
        var files = new Dictionary<string, string> { [leaf] = leafText, [top] = topText };
        var source = $"X = load('{top}')\nY = load('{top}')\nX.T + Y.T";
        var total = source.Length + 2 * (topText.Length + 16);

        await AssertParseAdmitsExactly(source, files, total);
        var (over, _) = await Parse(source, files, total - 1);
        var refused = Assert.Single(over.Diagnostics, d => d.Code == DiagnosticCode.AggregateSourceLengthExceeded);
        Assert.Contains($"({topText.Length + 16} UTF-16 code units of distinct resolved module source)", refused.Message);
    }

    // ── Shared import DAGs under the default limit ───────────────────────────

    private const string FamilyHost = "modules.example";

    /// <summary>
    /// One import-graph program of the decision brief's measurement families, text for text (the
    /// brief's generator, <c>gen.py</c>): its root, its module texts, and each module's eager load
    /// sites in walk order.
    /// </summary>
    private sealed record Family(
        string Root,
        Dictionary<string, string> Files,
        Dictionary<string, string[]> Loads,
        string[] RootLoads,
        string[][] BranchLoads)
    {
        public long DeclaredLength => Root.Length + TextOf(Files);
    }

    private static Family ImportFamily(string kind, int n, bool branch = false)
    {
        var name = $"{kind}{n}" + (branch ? "_branch" : "");
        string U(string file) => $"https://{FamilyHost}/{name}/{file}.kat";
        var files = new Dictionary<string, string>(StringComparer.Ordinal);
        var loads = new Dictionary<string, string[]>(StringComparer.Ordinal);
        string top, row;
        if (kind == "lad")
        {
            files[U("t0")] = "public T0 = 3\n";
            loads[U("t0")] = [];
            for (var i = 1; i <= n; i++)
            {
                files[U($"a{i}")] = $"open '{U($"t{i - 1}")}'\npublic A{i} = T{i - 1} + 1\n";
                loads[U($"a{i}")] = [U($"t{i - 1}")];
                files[U($"b{i}")] = $"open '{U($"t{i - 1}")}'\npublic B{i} = T{i - 1} + 2\n";
                loads[U($"b{i}")] = [U($"t{i - 1}")];
                files[U($"t{i}")] = $"open '{U($"a{i}")}', '{U($"b{i}")}'\npublic T{i} = A{i} + B{i}\n";
                loads[U($"t{i}")] = [U($"a{i}"), U($"b{i}")];
            }

            (top, row) = (U($"t{n}"), $"T{n}");
        }
        else
        {
            for (var i = 0; i <= n; i++)
            {
                int[] deps = kind switch
                {
                    // m(i) opens m(i-1), then m(i-2): Fibonacci-many paths to m0.
                    "fib" => new[] { i - 1, i - 2 }.Where(j => j >= 0).ToArray(),
                    // m(i) opens m(i-1) twice: 2^i paths to m0.
                    "dup" => i == 0 ? [] : [i - 1, i - 1],
                    // A layered library: m(i) opens every earlier module.
                    "dense" => Enumerable.Range(0, i).ToArray(),
                    _ => throw new ArgumentOutOfRangeException(nameof(kind), kind, null),
                };
                var lines = new List<string>();
                if (deps.Length > 0)
                    lines.Add("open " + string.Join(", ", deps.Select(j => $"'{U($"m{j}")}'")));
                var operands = deps.Distinct().TakeLast(2).Select(j => $"W{j}");
                lines.Add(i == 0 ? "public W0 = 2" : $"public W{i} = {string.Join(" + ", operands)} - 1");
                files[U($"m{i}")] = string.Join("\n", lines) + "\n";
                loads[U($"m{i}")] = deps.Select(j => U($"m{j}")).ToArray();
            }

            (top, row) = (U($"m{n}"), $"W{n}");
        }

        return branch
            ? new Family($"open '{top}'\nG(0) = 0\nG(n) = {{\n    open '{top}'\n    {row} + n\n}}\nG(1)\n{row}\n", files, loads, [top], [[top]])
            : new Family($"open '{top}'\n{row}\n", files, loads, [top], []);
    }

    private static ChargeModel ModelOf(Family family)
    {
        var model = new ChargeModel(family.Files, family.Loads);
        model.ChargeRoot(family.Root.Length);
        model.WalkFrame(family.RootLoads);
        foreach (var selected in family.BranchLoads)
            model.WalkFrame(selected);
        return model;
    }

    public static TheoryData<string, int, int, long, long, long> DefaultLimitWitnesses => new()
    {
        // kind, n, modules, declared text, the former unfolded total, the approved total
        { "fib", 24, 25, 2_679, 12_078_961, 29_714 },
        { "fib", 30, 31, 3_357, 216_749_245, 47_189 },
        { "dup", 17, 18, 1_843, 15_336_006, 16_180 },
        { "lad", 16, 49, 3_816, 15_991_744, 31_847 },
        { "dense", 18, 19, 7_806, 16_188_104, 195_209 },
        { "dense", 20, 21, 9_525, 64_752_392, 295_319 },
    };

    [Theory]
    [MemberData(nameof(DefaultLimitWitnesses))]
    public async Task SharedImportDag_CompletesUnderTheDefaultLimit(
        string kind, int n, int modules, long declared, long formerTotal, long approvedTotal)
    {
        // The brief's witnesses, text for text. Each has more import paths than the former rule
        // could afford (its total exceeded the default 8,388,608) and downloads every module once.
        var family = ImportFamily(kind, n);
        Assert.Equal(modules, family.Files.Count);
        Assert.Equal(declared, family.DeclaredLength);
        var model = ModelOf(family);
        Assert.Equal(formerTotal, model.FormerTotal);
        Assert.True(formerTotal > SourceProcessingLimits.MaxSupportedAggregateSourceLength);
        Assert.Equal(approvedTotal, model.Total);

        // The default limit: nothing configured.
        var (parsed, downloads) = await Parse(family.Root, family.Files, aggregateLimit: null, [FamilyHost]);
        Assert.Empty(parsed.Diagnostics);
        Assert.Equal(modules, downloads.Requests.Count);
        Assert.Equal(modules, downloads.Requests.Distinct(StringComparer.Ordinal).Count());

        // And the charge is exactly the approved total: admitted there, refused one unit below.
        await AssertParseAdmitsExactly(family.Root, family.Files, approvedTotal, [FamilyHost]);
    }

    [Fact]
    public async Task FibonacciWitness_RunsToItsValueUnderTheDefaultLimit()
    {
        // 25 modules, 48 written load sites, 196,417 import paths. The former rule refused it at
        // the m22 re-splice (12,078,961 against 8,388,608); it is now charged 29,714.
        var family = ImportFamily("fib", 24);

        var (result, downloads) = await Run(family.Root, family.Files, aggregateLimit: null, [FamilyHost]);

        // W(i) - 1 is the Fibonacci sequence from W0 - 1 = 1, W1 - 1 = 0: W24 - 1 = F(23) = 28,657.
        Assert.Equal(new Decimal128[] { 28_658m }, Assert.IsType<RunResult.Success>(result).HostAtoms());
        Assert.Equal(25, downloads.Requests.Count);
    }

    [Fact]
    public async Task EagerDagPlusSelectedBranch_CompletesUnderTheDefaultLimit()
    {
        // 23 modules held eagerly, and a selected branch that opens the top module again. The
        // former rule refused the selection after a clean parse (10,277,799); the parse is now
        // charged 27,994 and the selection the top's closure, 2,705: every module once.
        var family = ImportFamily("fib", 22, branch: true);
        Assert.Equal(2_854, family.DeclaredLength);
        var model = ModelOf(family);
        Assert.Equal(10_277_799, model.FormerTotal);
        Assert.Equal(30_699, model.Total);
        Assert.Equal(2_705, TextOf(family.Files));

        var (result, downloads) = await Run(family.Root, family.Files, aggregateLimit: null, [FamilyHost]);
        Assert.Equal(new Decimal128[] { 10_948m, 10_947m }, Assert.IsType<RunResult.Success>(result).HostAtoms());
        Assert.Equal(23, downloads.Requests.Count);

        await AssertParseAdmitsExactly(family.Root, family.Files, 27_994, [FamilyHost]);
        var (fits, _) = await Run(family.Root, family.Files, 30_699, [FamilyHost]);
        Assert.IsType<RunResult.Success>(fits);
        var (over, _) = await Run(family.Root, family.Files, 30_698, [FamilyHost]);
        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(over).Errors);
        Assert.Equal(KatLangErrorCode.AggregateSourceLengthExceeded, error.Code);
        Assert.Equal(new SourcePosition(4, 10), error.Span?.Start);
        Assert.Contains("(2705 UTF-16 code units of distinct resolved module source)", error.Message);
    }

    // ── Repeated materialization of a wide library stays bounded ─────────────

    private static string Library(int members)
        => string.Concat(Enumerable.Range(0, members).Select(i => $"public F{i}(x) = x * {i} + 1\n"));

    private static string Branches(int count, string target, Func<int, string> body)
        => string.Concat(Enumerable.Range(0, count).Select(i => $"G{i}(0) = 0\nG{i}(n) = {{\n    open '{target}'\n    {body(i)}\n}}\n"))
            + string.Concat(Enumerable.Range(0, count).Select(i => $"G{i}(1)\n"));

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task RepeatedMaterializationOfALibrary_StopsAtTheAggregate(bool throughAWrapper)
    {
        // Five selected branches open a 40-member library, directly or through a small wrapper
        // module over it. Every selection charges the whole closure again, so the wrapper does not
        // hide the library it resolves: both forms stop at the same selection.
        var library = Url("lib");
        var wrapper = Url("wrap");
        var libraryText = Library(40);
        var wrapperText = $"open '{library}'\npublic H(x) = F1(x) + 1\n";
        var files = new Dictionary<string, string> { [library] = libraryText, [wrapper] = wrapperText };
        var source = throughAWrapper
            ? Branches(5, wrapper, _ => "H(n)")
            : Branches(5, library, i => $"F{i}(n)");
        long closure = throughAWrapper ? wrapperText.Length + libraryText.Length : libraryText.Length;
        // The first selection downloads the closure's text; each of the other four charges it again.
        var total = source.Length + 5 * closure;

        var (fits, downloads) = await Run(source, files, total);
        Assert.IsType<RunResult.Success>(fits);
        Assert.Equal(throughAWrapper ? [wrapper, library] : [library], downloads.Requests);

        // Room for three selections and one unit short of the fourth: the fourth is refused.
        var (over, overDownloads) = await Run(source, files, source.Length + 4 * closure - 1);
        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(over).Errors);
        Assert.Equal(KatLangErrorCode.AggregateSourceLengthExceeded, error.Code);
        // Branch i opens its target on line 5i + 3: the fourth selection is branch 3.
        Assert.Equal(new SourcePosition(18, 10), error.Span?.Start);
        Assert.Contains(
            $"splicing the already loaded '{(throughAWrapper ? wrapper : library)}' again ({closure} UTF-16 code units of distinct resolved module source) would bring total source to {source.Length + 4 * closure} UTF-16 code units",
            error.Message);
        Assert.Equal(downloads.Requests, overDownloads.Requests);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task WideLibraryOpenedBySelectedBranches_IsStillRefusedAtTheDefaultLimit(bool throughAWrapper)
    {
        // The brief's wide-library cases at the default limit: eighty selected branches over a
        // 4,000-member library (121,780 code units), opened directly or behind a small wrapper.
        // The repair removed the path multiplication, not the charge for repeated work: both are
        // refused at the 69th selection, as before.
        var library = $"https://{FamilyHost}/lib4000/L.kat";
        var wrapper = $"https://{FamilyHost}/lib4000/M.kat";
        var libraryText = Library(4000);
        Assert.Equal(121_780, libraryText.Length);
        var wrapperText = $"open '{library}'\npublic H(x) = F1(x) + 1\n";
        var files = new Dictionary<string, string> { [library] = libraryText, [wrapper] = wrapperText };
        var source = throughAWrapper
            ? Branches(80, wrapper, _ => "H(n)")
            : Branches(80, library, i => $"F{i}(n)");
        long closure = throughAWrapper ? wrapperText.Length + libraryText.Length : libraryText.Length;
        var limit = SourceProcessingLimits.MaxSupportedAggregateSourceLength;
        Assert.True(source.Length + 68 * closure <= limit);
        Assert.True(source.Length + 69 * closure > limit);

        var (result, downloads) = await Run(source, files, aggregateLimit: null, [FamilyHost]);

        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(result).Errors);
        Assert.Equal(KatLangErrorCode.AggregateSourceLengthExceeded, error.Code);
        // Branch 68 (the 69th selection) opens its target on line 5 * 68 + 3.
        Assert.Equal(new SourcePosition(343, 10), error.Span?.Start);
        Assert.Contains(
            $"({closure} UTF-16 code units of distinct resolved module source) would bring total source to {source.Length + 69 * closure} UTF-16 code units, over the maximum of {limit} UTF-16 code units.",
            error.Message);
        Assert.Equal(throughAWrapper ? [wrapper, library] : [library], downloads.Requests);
    }

    // ── Failed walks, cancellation and retries ───────────────────────────────

    [Fact]
    public async Task FailedModuleWalk_CachesNoClosure_AndTheRetryBuildsItFromItsOwnSplices()
    {
        var leaf = Url("leaf");
        var flaky = Url("flaky");
        var top = Url("top");
        const string leafText = "public L = 1";
        const string flakyText = "public F = 3";
        var topText = $"open '{leaf}', '{flaky}'\npublic T = L + F";
        var files = new Dictionary<string, string> { [leaf] = leafText, [flaky] = flakyText, [top] = topText };
        var source = $"Pre = load('{leaf}')\nA = load('{top}')\nB = load('{top}')\nC = load('{top}')\n0";
        var requests = new List<string>();
        var flakyFailures = 1;
        ValueTask<string> Download(string url, CancellationToken cancellationToken)
        {
            requests.Add(url);
            if (url == flaky && flakyFailures-- > 0)
                throw new InvalidOperationException("transient 503");
            return ValueTask.FromResult(files[url]);
        }

        var elaboration = await Elaborate(source, files, Download);

        // A: top is downloaded, splices the cached leaf, and fails on flaky: it is not cached.
        // B: top is downloaded and charged again, splices leaf again, downloads flaky, and is
        //    cached with the closure of THIS walk: leaf, flaky and itself, each once.
        // C: a cache hit, charged that closure.
        var error = Assert.Single(elaboration.Diagnostics);
        Assert.Equal(DiagnosticCode.LoadFetchFailed, error.Code);
        Assert.Equal([leaf, top, flaky, top, flaky], requests);
        Assert.Equal(5, elaboration.Budget.ModuleCount);
        Assert.Equal(3, elaboration.Loader.CachedModuleCount);
        var topClosure = topText.Length + leafText.Length + flakyText.Length;
        Assert.Equal(topClosure, elaboration.Loader.SpliceChargeOf(top));
        Assert.Equal([leaf, flaky, top], ClosureOf(elaboration.Loader, top));
        Assert.Equal(
            source.Length + leafText.Length
                + (topText.Length + leafText.Length)
                + (topText.Length + leafText.Length + flakyText.Length)
                + topClosure,
            elaboration.Budget.AggregateSource);
    }

    [Fact]
    public async Task RetriedModuleWithDifferentText_BuildsItsClosureFromTheRetryAlone()
    {
        // The first response for top opens leafA and a module that cannot be fetched; the second
        // response opens leafB instead. Nothing the failed walk spliced reaches the cached closure,
        // and the closure counts the text that was accepted for the walk that completed.
        var leafA = Url("leaf-a");
        var leafB = Url("leaf-b");
        var missing = Url("missing");
        var top = Url("top");
        const string leafAText = "public A = 1";
        const string leafBText = "public B = 2";
        var firstTop = $"open '{leafA}', '{missing}'\npublic T = A";
        var secondTop = $"open '{leafB}'\npublic T = B + 0";
        var files = new Dictionary<string, string> { [leafA] = leafAText, [leafB] = leafBText };
        var source = $"X = load('{top}')\nY = load('{top}')\nZ = load('{top}')\n0";
        var requests = new List<string>();
        var topResponses = 0;
        ValueTask<string> Download(string url, CancellationToken cancellationToken)
        {
            requests.Add(url);
            if (url == missing)
                throw new InvalidOperationException("404");
            return ValueTask.FromResult(url == top ? (topResponses++ == 0 ? firstTop : secondTop) : files[url]);
        }

        var elaboration = await Elaborate(source, files, Download);

        Assert.Equal(DiagnosticCode.LoadFetchFailed, Assert.Single(elaboration.Diagnostics).Code);
        Assert.Equal([top, leafA, missing, top, leafB], requests);
        Assert.Equal(3, elaboration.Loader.CachedModuleCount);
        Assert.Equal([leafB, top], ClosureOf(elaboration.Loader, top));
        Assert.Equal(secondTop.Length + leafBText.Length, elaboration.Loader.SpliceChargeOf(top));
        // X: the first text and leafA. Y: the second text and leafB. Z: the cached closure.
        Assert.Equal(
            source.Length
                + firstTop.Length + leafAText.Length
                + secondTop.Length + leafBText.Length
                + (secondTop.Length + leafBText.Length),
            elaboration.Budget.AggregateSource);
    }

    [Fact]
    public async Task EagerCancellation_ReleasesTheAbandonedFrames_AndCachesNoPartialClosure()
    {
        var leaf = Url("leaf");
        var slow = Url("slow");
        var top = Url("top");
        const string leafText = "public L = 1";
        var topText = $"open '{leaf}', '{slow}'\npublic T = L";
        var files = new Dictionary<string, string> { [leaf] = leafText, [top] = topText };
        var source = $"Pre = load('{leaf}')\nDup = load('{leaf}')\nA = load('{top}')\n0";
        using var cancellation = new CancellationTokenSource();
        var budget = new SourceProcessingBudget(SourceProcessingLimits.Default);
        Assert.True(budget.TryReserveAggregate(source.Length));
        var syntax = Parser.ParseSyntax(source);
        Assert.False(syntax.HasErrors);
        var loader = new ModuleLoader(
            new DiagnosticBag(),
            (url, _) =>
            {
                if (url != slow)
                    return ValueTask.FromResult(files[url]);

                cancellation.Cancel();
                throw new OperationCanceledException("host cancelled the nested fetch", cancellation.Token);
            },
            allowedHosts: null,
            budget,
            cancellation.Token);

        var thrown = await Assert.ThrowsAsync<OperationCanceledException>(async () => await loader.ElaborateAsync(syntax.SyntaxRoot));

        Assert.Equal(cancellation.Token, thrown.CancellationToken);
        // The abandoned frames release their reservations: top's source and its splice of leaf,
        // and the root walk's own splice of leaf. The completed leaf keeps its download.
        Assert.Equal(source.Length + leafText.Length, budget.AggregateSource);
        Assert.Equal(3, budget.ModuleCount);
        Assert.Equal(1, loader.CachedModuleCount);
        Assert.Equal(leafText.Length, loader.SpliceChargeOf(leaf));
        Assert.Equal([leaf], ClosureOf(loader, leaf));
        Assert.Null(loader.SpliceChargeOf(top));
        Assert.True(loader.ResolvedClosureOf(top).IsDefault);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task UnpublishedAttempt_LeavesNoClosureBehind_AndALaterHitChargesTheRetriedClosure(bool cancel)
    {
        var shared = Url("shared");
        var done = Url("done");
        var flaky = Url("flaky");
        var inner = Url("inner");
        var outer = Url("outer");
        const string sharedText = "public G = 1";
        var doneText = $"open '{shared}'\npublic D = G";
        const string flakyText = "public W = 2";
        var innerText = $"open '{shared}', '{done}', '{flaky}'\npublic V = G + D + W";
        var outerText = $"open '{shared}'\nA = load('{inner}')\npublic V = G + A.V";
        var files = new Dictionary<string, string>
        {
            [shared] = sharedText, [done] = doneText, [flaky] = flakyText, [inner] = innerText, [outer] = outerText,
        };
        var flakyDownloads = 0;
        var started = new TaskCompletionSource(TaskCreationOptions.RunContinuationsAsynchronously);
        async ValueTask<string> Download(string url, CancellationToken cancellationToken)
        {
            if (url == flaky && Interlocked.Increment(ref flakyDownloads) == 1)
            {
                if (!cancel)
                    throw new InvalidOperationException("transient transport failure");

                started.SetResult();
                await Task.Delay(Timeout.Infinite, cancellationToken);
            }

            return files[url];
        }

        var main = $"Eager = load('{shared}')\nF(0) = 0\nF(1) = {{\n    N = load('{outer}')\n    N.V\n}}\nH(0) = 0\nH(1) = {{\n    K = load('{outer}')\n    K.V\n}}\nF(1)\nH(1)";
        var parsed = await SourceProvenance.ParseValidAsync(main, new RunOptions { DownloadCode = Download });
        var loader = Regions(parsed.Root)[0].Loader;
        var budget = loader.SourceBudget;
        var afterParse = main.Length + sharedText.Length;
        Assert.Equal(afterParse, budget.AggregateSource);

        using var cancellation = new CancellationTokenSource();
        var first = RunFlat(parsed.Root, cancellation.Token);
        if (cancel)
        {
            await started.Task.WaitAsync(WaitLimit);
            cancellation.Cancel();
            var thrown = await Assert.ThrowsAnyAsync<OperationCanceledException>(() => first.WaitAsync(WaitLimit));
            Assert.Equal(cancellation.Token, thrown.CancellationToken);
            await WaitForGate(loader);
        }
        else
        {
            Assert.Equal(nameof(KatLangErrorCode.LoadFetchFailed), Verdict(await first.WaitAsync(WaitLimit)));
        }

        // The attempt published nothing. Its parsed text stays charged (outer, inner, done); the
        // splices of shared by the two unfinished frames are released. done completed inside the
        // attempt: it keeps its own splice of shared and its closure.
        var doneClosure = doneText.Length + sharedText.Length;
        var afterFailure = afterParse + outerText.Length + innerText.Length + doneClosure;
        Assert.Equal(afterFailure, budget.AggregateSource);
        Assert.Equal(5, budget.ModuleCount);
        Assert.Equal(2, loader.CachedModuleCount);
        Assert.Equal(doneClosure, loader.SpliceChargeOf(done));
        Assert.Null(loader.SpliceChargeOf(inner));
        Assert.Null(loader.SpliceChargeOf(outer));

        Assert.Equal("ok 5, 5", Verdict(await RunFlat(parsed.Root).WaitAsync(WaitLimit)));

        // The retry parses outer and inner again and builds their closures from its own walk:
        // shared is spliced by outer and by inner and is in outer's closure once.
        var innerClosure = innerText.Length + sharedText.Length + doneText.Length + flakyText.Length;
        var outerClosure = outerText.Length + innerClosure;
        Assert.Equal(innerClosure, loader.SpliceChargeOf(inner));
        Assert.Equal(outerClosure, loader.SpliceChargeOf(outer));
        Assert.Equal([shared, done, flaky, inner, outer], ClosureOf(loader, outer));
        var retry = outerText.Length + sharedText.Length          // outer again, its splice of shared
            + innerText.Length + sharedText.Length + doneClosure  // inner again, its splices of shared and done
            + flakyText.Length;                                   // flaky's download
        // H(1) is a cache hit of outer: its closure, once.
        Assert.Equal(afterFailure + retry + outerClosure, budget.AggregateSource);
        Assert.Equal(8, budget.ModuleCount);
        Assert.Equal(5, loader.CachedModuleCount);
    }

    // ── The closure's own cost ───────────────────────────────────────────────

    [Fact]
    public async Task ClosureWork_FollowsTheSpliceSites_NotTheImportPaths()
    {
        // The layered library of 21 modules: 211 written load sites and 1,048,576 import paths.
        // Every module frame unites one closure per splice site, one 64-bit word each, and the
        // cache retains one word per module.
        var family = ImportFamily("dense", 20);

        var elaboration = await Elaborate(family.Root, family.Files, allowedHosts: [FamilyHost]);

        Assert.Empty(elaboration.Diagnostics);
        Assert.Equal(295_319, elaboration.Budget.AggregateSource);
        // m(i) has i load sites: 1 + 2 + … + 20. The root's one site belongs to no module frame.
        Assert.Equal(210, elaboration.Loader.ResolvedClosureUnionWords);
        Assert.Equal(21, elaboration.Loader.ResolvedClosureRetainedWords);
        Assert.Equal(21, elaboration.Loader.ResolvedClosureOf($"https://{FamilyHost}/dense20/m20.kat").Length);
    }

    [Fact]
    public async Task ClosureStorage_AtTheModuleCountCeiling_IsSixHundredFortyWords()
    {
        // 256 modules, the supported ceiling: one module that opens 255 leaves. A closure holds
        // one word per 64 closure ordinals up to its own, so the whole cache retains
        // 64 · (1 + 2 + 3 + 4) words, 5,120 bytes of sets.
        const int leaves = SourceProcessingLimits.MaxSupportedModuleCount - 1;
        var top = Url("star");
        var files = new Dictionary<string, string>(StringComparer.Ordinal);
        for (var i = 0; i < leaves; i++)
            files[Url($"s{i}")] = $"public S{i} = {i}";
        var leafText = (int)TextOf(files);
        Assert.Equal(10 * 13 + 90 * 15 + 155 * 17, leafText);
        var topText = "open " + string.Join(", ", Enumerable.Range(0, leaves).Select(i => $"'{Url($"s{i}")}'")) + $"\npublic T = S0 + S{leaves - 1}";
        files[top] = topText;
        var source = $"X = load('{top}')\nY = load('{top}')\nX.T + Y.T";

        var elaboration = await Elaborate(source, files);

        Assert.Empty(elaboration.Diagnostics);
        Assert.Equal(256, elaboration.Budget.ModuleCount);
        Assert.Equal(640, elaboration.Loader.ResolvedClosureRetainedWords);
        // top's frame unites its 255 leaves: 640 words less the four of top's own closure.
        Assert.Equal(636, elaboration.Loader.ResolvedClosureUnionWords);
        Assert.Equal(256, elaboration.Loader.ResolvedClosureOf(top).Length);
        Assert.Equal(topText.Length + leafText, elaboration.Loader.SpliceChargeOf(top));
        // Two splices of top: its download with its leaves, then its closure.
        Assert.Equal(source.Length + 2 * (topText.Length + leafText), elaboration.Budget.AggregateSource);

        var (result, _) = await Run(source, files, source.Length + 2 * (topText.Length + leafText));
        Assert.Equal(new Decimal128[] { 508m }, Assert.IsType<RunResult.Success>(result).HostAtoms());
    }

    // ── Randomized comparison with an independent model ──────────────────────

    /// <summary>
    /// The rule as an independent model, written from the owner's contract and never from the
    /// production accounting: load sites are walked in written order; a first load downloads the
    /// module (its text is charged) and walks its eager sites; a later load of the same module is
    /// a cache-hit splice, charged the lengths of the distinct modules the cached module's walk
    /// reached, itself included. The former rule is carried beside it: a hit charged everything
    /// the module's own walk had charged.
    /// </summary>
    private sealed class ChargeModel(IReadOnlyDictionary<string, string> files, IReadOnlyDictionary<string, string[]> eagerLoads)
    {
        private readonly Dictionary<string, long> _formerWeights = new(StringComparer.Ordinal);

        public Dictionary<string, HashSet<string>> Closures { get; } = new(StringComparer.Ordinal);
        public List<string> Downloads { get; } = [];
        public long Total { get; private set; }
        public long FormerTotal { get; private set; }

        public long ClosureLength(string url) => Closures[url].Sum(member => (long)files[member].Length);

        public long FormerWeight(string url) => _formerWeights[url];

        public void ChargeRoot(int length)
        {
            Total += length;
            FormerTotal += length;
        }

        /// <summary>One frame that caches no view: the root's eager sites, or one selected branch.</summary>
        public void WalkFrame(IEnumerable<string> sites) => FormerTotal += Walk(sites).FormerCharged;

        private (HashSet<string> Reached, long FormerCharged) Walk(IEnumerable<string> sites)
        {
            var reached = new HashSet<string>(StringComparer.Ordinal);
            long formerCharged = 0;
            foreach (var site in sites)
            {
                if (Closures.TryGetValue(site, out var closure))
                {
                    Total += ClosureLength(site);
                }
                else
                {
                    Downloads.Add(site);
                    Total += files[site].Length;
                    var (inner, innerFormer) = Walk(eagerLoads[site]);
                    closure = [site, .. inner];
                    Closures[site] = closure;
                    _formerWeights[site] = files[site].Length + innerFormer;
                }

                formerCharged += _formerWeights[site];
                reached.UnionWith(closure);
            }

            return (reached, formerCharged);
        }
    }

    /// <summary>A generated program: modules that load lower-numbered modules, eagerly and in deferred branches.</summary>
    private sealed record Generated(
        string Root,
        Dictionary<string, string> Files,
        Dictionary<string, string[]> EagerLoads,
        List<string> RootLoads,
        List<string[]> SelectedBranches,
        string ExpectedValues);

    private static string Spell(Random random, int module) => random.Next(4) == 0 ? Alias($"r{module}") : Url($"r{module}");

    /// <param name="random">The case's generator.</param>
    /// <param name="moduleCount">Modules r0 … r(count-1), in <paramref name="layers"/> layers.</param>
    /// <param name="layers">A module loads only modules of lower layers, so this bounds the import depth.</param>
    /// <param name="leafPercent">
    /// The share of the modules that are leaves (the lowest layer), the other layers sharing the rest
    /// equally; zero for layers of equal size.
    /// </param>
    /// <param name="maxLoads">The most targets one open list, and one run of holders, may write.</param>
    /// <param name="deferred">Whether modules and the root also write loads in clause branches.</param>
    private static Generated Generate(Random random, int moduleCount, int layers, int leafPercent, int maxLoads, bool deferred)
    {
        var files = new Dictionary<string, string>(StringComparer.Ordinal);
        var eagerLoads = new Dictionary<string, string[]>(StringComparer.Ordinal);
        var branchLoads = new Dictionary<int, string[]>();
        var leafCount = leafPercent > 0 ? moduleCount * leafPercent / 100 : 0;
        var upperLayers = leafPercent > 0 ? layers - 1 : layers;
        var layerSize = Math.Max(1, (moduleCount - leafCount + upperLayers - 1) / upperLayers);
        int[] Targets(int module, int max)
        {
            // Every module of a lower layer is a candidate; duplicates are deliberate.
            var lower = module < leafCount ? 0 : leafCount + (module - leafCount) / layerSize * layerSize;
            return lower == 0
                ? []
                : Enumerable.Range(0, random.Next(max + 1)).Select(_ => random.Next(lower)).ToArray();
        }

        for (var i = 0; i < moduleCount; i++)
        {
            // The loader walks a body's open list first, then its definitions in written order.
            var opened = Targets(i, maxLoads);
            var held = Targets(i, maxLoads);
            var text = new System.Text.StringBuilder();
            if (opened.Length > 0)
                text.Append("open ").Append(string.Join(", ", opened.Select(j => $"'{Spell(random, j)}'"))).Append('\n');
            for (var k = 0; k < held.Length; k++)
                text.Append($"H{i}x{k} = load('{Spell(random, held[k])}')\n");
            if (deferred && i > 0 && random.Next(2) == 0)
            {
                var targets = Targets(i, 2);
                if (targets.Length > 0)
                {
                    branchLoads[i] = targets.Select(j => Url($"r{j}")).ToArray();
                    text.Append($"public G{i}(0) = 0\npublic G{i}(n) = {{\n    open {string.Join(", ", targets.Select(j => $"'{Spell(random, j)}'"))}\n    n\n}}\n");
                }
            }

            text.Append($"public V{i} = {i}");
            files[Url($"r{i}")] = text.ToString();
            eagerLoads[Url($"r{i}")] = opened.Concat(held).Select(j => Url($"r{j}")).ToArray();
        }

        var root = new System.Text.StringBuilder();
        var rootLoads = new List<string>();
        var rows = new List<string>();
        var selected = new List<string[]>();
        var values = new List<string>();
        var holders = new Dictionary<int, string>();
        var holderCount = random.Next(1, 5);
        for (var k = 0; k < holderCount; k++)
        {
            var module = random.Next(moduleCount);
            root.Append($"M{k} = load('{Spell(random, module)}')\n");
            rootLoads.Add(Url($"r{module}"));
            holders.TryAdd(module, $"M{k}");
        }

        if (deferred)
        {
            // Root branches: selected in row order, or never.
            var rootBranches = random.Next(1, 4);
            for (var k = 0; k < rootBranches; k++)
            {
                var targets = Enumerable.Range(0, random.Next(1, 3)).Select(_ => random.Next(moduleCount)).ToArray();
                root.Append($"R{k}(0) = 0\nR{k}(n) = {{\n    open {string.Join(", ", targets.Select(j => $"'{Spell(random, j)}'"))}\n    n\n}}\n");
                if (random.Next(3) > 0)
                {
                    rows.Add($"R{k}({k + 1})");
                    values.Add($"{k + 1}");
                    selected.Add(targets.Select(j => Url($"r{j}")).ToArray());
                }
            }

            // A held module's own branch, selected through the holder: one region per module.
            foreach (var (module, holder) in holders.OrderBy(pair => pair.Key))
            {
                if (branchLoads.TryGetValue(module, out var targets) && random.Next(2) == 0)
                {
                    rows.Add($"{holder}.G{module}(7)");
                    values.Add("7");
                    selected.Add(targets);
                }
            }
        }

        rows.Add("0");
        values.Add("0");
        root.Append(string.Join("\n", rows));
        return new Generated(root.ToString(), files, eagerLoads, rootLoads, selected, string.Join(", ", values));
    }

    private static void AssertMatchesModel(Generated program, ChargeModel model, ModuleLoader loader, IReadOnlyList<string> requests, string label)
    {
        Assert.True(model.Total == loader.SourceBudget.AggregateSource, $"{label}: aggregate {loader.SourceBudget.AggregateSource}, model {model.Total}\n{program.Root}");
        // Identity and transport: each canonical URL once, in the model's walk order.
        Assert.True(model.Downloads.SequenceEqual(requests), $"{label}: downloads differ\n{program.Root}");
        Assert.Equal(model.Downloads.Count, loader.SourceBudget.ModuleCount);
        Assert.Equal(model.Downloads.Count, loader.CachedModuleCount);
        foreach (var url in model.Downloads)
        {
            Assert.True(model.ClosureLength(url) == loader.SpliceChargeOf(url), $"{label}: closure charge of {url}\n{program.Root}");
            Assert.True(model.Closures[url].SetEquals(loader.ResolvedClosureOf(url)), $"{label}: closure members of {url}\n{program.Root}");
            // The relaxation the decision rests on: own text ≤ distinct closure ≤ the former weight.
            Assert.InRange(model.ClosureLength(url), (long)program.Files[url].Length, model.FormerWeight(url));
        }

        Assert.InRange(model.Total, 0L, model.FormerTotal);
    }

    [Theory]
    // Small graphs of any shape: chains ten modules deep, diamonds, duplicate edges, aliases.
    [InlineData(1, 150, 1, 10, 10, 0, 3, 1)]
    // Wide graphs of 230 to 250 modules, three quarters of them leaves: closures of three and four 64-bit words.
    [InlineData(2, 10, 230, 250, 3, 75, 60, 129)]
    public async Task EagerWalks_ChargeWhatTheModelCharges(
        int seed, int cases, int minModules, int maxModules, int layers, int leafPercent, int maxLoads, int expectedWidestClosure)
    {
        var random = new Random(seed);
        var widestClosure = 0;
        for (var index = 0; index < cases; index++)
        {
            var program = Generate(random, random.Next(minModules, maxModules + 1), layers, leafPercent, maxLoads, deferred: false);
            var model = new ChargeModel(program.Files, program.EagerLoads);
            model.ChargeRoot(program.Root.Length);
            model.WalkFrame(program.RootLoads);

            var elaboration = await Elaborate(program.Root, program.Files);

            Assert.True(elaboration.Diagnostics.Count == 0, $"seed {seed} case {index}: {string.Join("; ", elaboration.Diagnostics.Select(d => d.Message))}\n{program.Root}");
            AssertMatchesModel(program, model, elaboration.Loader, elaboration.Downloads.Requests, $"seed {seed} case {index}");
            widestClosure = Math.Max(widestClosure, model.Closures.Values.Max(closure => closure.Count));
        }

        // The cases reach the set sizes they are here for (more than 128 members is three words).
        Assert.InRange(widestClosure, expectedWidestClosure, int.MaxValue);
    }

    [Theory]
    [InlineData(3, 100, 1, 9, 9, 0, 3)]
    [InlineData(4, 8, 200, 240, 3, 75, 40)]
    public async Task EagerAndDeferredWalks_ChargeWhatTheModelCharges(
        int seed, int cases, int minModules, int maxModules, int layers, int leafPercent, int maxLoads)
    {
        var random = new Random(seed);
        for (var index = 0; index < cases; index++)
        {
            var program = Generate(random, random.Next(minModules, maxModules + 1), layers, leafPercent, maxLoads, deferred: true);
            var model = new ChargeModel(program.Files, program.EagerLoads);
            model.ChargeRoot(program.Root.Length);
            model.WalkFrame(program.RootLoads);
            var server = new Server(program.Files);
            var parsed = await Parser.ParseAsync(program.Root, server.Options(aggregateLimit: null));
            Assert.True(parsed.Diagnostics.Count == 0, $"seed {seed} case {index}: {string.Join("; ", parsed.Diagnostics.Select(d => d.Message))}\n{program.Root}");
            var loader = Regions(parsed.Root)[0].Loader;
            // The parse charged the eager walk alone: no branch has been selected.
            Assert.True(model.Total == loader.SourceBudget.AggregateSource, $"seed {seed} case {index}: after the parse\n{program.Root}");

            var result = await RunFlat(parsed.Root).WaitAsync(WaitLimit);

            Assert.True("ok " + program.ExpectedValues == Verdict(result), $"seed {seed} case {index}: {Verdict(result)}\n{program.Root}");
            foreach (var branch in program.SelectedBranches)
                model.WalkFrame(branch);
            AssertMatchesModel(program, model, loader, server.Requests, $"seed {seed} case {index}");
        }
    }
}
