// Alias scope identity experiment (docs/design/experiments/alias-scope-identity/README.md). reproduce.ps1 copies this
// class into a scratch copy of dotnet/tests/KatLang.Tests, beside the probe instrument.py installs in the library; it is
// never built in the repository. Run it with ALIAS_SCOPE_IDENTITY_OUT set to an output directory.
//
// The visit comparison holds the entire activation chain fixed. Cells use their production binding, environment
// and run identities. The witness reads also check every activation explicitly.
//
// THE PER-DECISION RECORD (6 December 2026). Every visit and store lookup of every run, and every visit or route
// navigation C#'s memos skip, is also written to csharp-events.tsv, its declarations, activations, visit keys and cells
// named per run. The Lean driver runs the same cases through a scratch build of KatLang.lean that traces the same
// decisions (instrument.py), and summarize.py compares the two runs decision by decision under one renaming.
using System.Globalization;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Text;
using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using KatLang.ParserFuzz;
using KatLang.Tests.LanguageSpec;
using Probe = KatLang.Evaluator.AliasScopeIdentityProbe;

namespace KatLang.Tests;

public sealed class AliasScopeIdentityCensus
{
    private sealed record CensusCase(string Corpus, string Id, Expr Program, Func<string?> LeanProgram, string? LeanRootRows,
        string? ExpectedLean = null, string? Expected = null);

    private static readonly ConditionalWeakTable<Algorithm, object> ParsedRoots = new();
    internal static void RecordParsedRoot(Algorithm root) => ParsedRoots.GetOrCreateValue(root);

    private static string InputDomain(CensusCase input) => input.Corpus switch
    {
        "witness" or "host-built" => "host",
        "host-parent" => input.Program is Expr.AlgorithmExpr block && ParsedRoots.TryGetValue(block.Algorithm, out _)
            ? "source" : "host",
        _ => "source"
    };

    private sealed class Row
    {
        public required CensusCase Case { get; init; }
        public string Outcome { get; set; } = "";
        public string TwinOutcome { get; set; } = "";
        public int Runs, Visits, Cycles, VisitMerges, VisitPotentialFlips, VisitReplayMismatches;
        public int CellEvents, ViewCellEvents, CellHits, CellsEstablished, CellFlipsToHit, CellReplayMismatches;
        public int ProxyRefinements, PremiseViolations, HostLevels, MaxDepth;
        public int LiteralAliases, SharedLiteralAliases;
        public int MinRunCells = int.MaxValue, MaxRunCells;
        public string Encoding = "";
    }

    private static readonly List<string> Samples = [];
    private static readonly List<string> Skipped = [];

    [Fact]
    public async Task Census()
    {
        var output = Environment.GetEnvironmentVariable("ALIAS_SCOPE_IDENTITY_OUT");
        Assert.False(string.IsNullOrEmpty(output), "Set ALIAS_SCOPE_IDENTITY_OUT to the output directory.");
        Directory.CreateDirectory(output!);

        var rows = new List<Row>();
        var modules = await ModuleCases();
        var openModules = await OpenModuleCases();
        using var events = new StreamWriter(Path.Combine(output!, "csharp-events.tsv"), append: false, new UTF8Encoding(false)) { NewLine = "\n" };
        events.WriteLine("corpus\tid\trun\troute\tkind\tdeclaration\town\tchain\tflag\tkey\tactive\tchase");
        foreach (var census in Cases(modules, openModules))
        {
            var row = new Row { Case = census };
            Interlocked.Exchange(ref Probe.Races, 0);
            Probe.Drain();
            Probe.Enabled = true;
            try
            {
                row.Outcome = HostParentDifferentialHarness.Observe(new HostParentCase(census.Id, census.Corpus, census.Program, [])).Neutral;
                // Force the async twin on the thread pool with a nonsuspending run-scoped cache.
                var (twin, _) = await Task.Run(async () => await Evaluator.RunCountedObservedAsync(census.Program,
                    zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache()));
                row.TwinOutcome = twin.IsError
                    ? $"err {DifferentialErrors.Observe(twin.Error).Category}"
                    : $"ok raw={SemanticExplorerHarness.Neutral(twin.Value.Value)} n={twin.Value.EmittedCount}";
            }
            finally
            {
                Probe.Enabled = false;
            }

            var recorded = Probe.Drain();
            Analyze(row, recorded);
            WriteEvents(events, census, recorded);
            Assert.Equal(0, Volatile.Read(ref Probe.Races));
            if (census.Expected is { } expected)
                Assert.Equal(expected, row.Outcome);
            row.Encoding = Provenance(census.Program);
            rows.Add(row);
        }

        WriteRows(Path.Combine(output!, "csharp.tsv"), rows);
        WriteWitnesses(Path.Combine(output!, "witness-encoded.lean"), rows);
        WriteCrossExposurePair(Path.Combine(output!, "cross-exposure.lean"));
        WriteLeanDriver(Path.Combine(output!, "AliasScopeIdentityDriver.lean"), Path.Combine(output!, "lean-cases.tsv"), rows);
        File.WriteAllLines(Path.Combine(output!, "samples.txt"), Samples);
        File.WriteAllLines(Path.Combine(output!, "skipped.txt"), Skipped);
    }

    // ---------------------------------------------------------------------------------------------------------------
    // The per-run analysis
    // ---------------------------------------------------------------------------------------------------------------

    private static void Analyze(Row row, List<Probe.Event> events)
    {
        var inputLists = InputLists(row.Case.Program, row);
        foreach (var run in events.GroupBy(static e => e.Run, ReferenceEqualityComparer.Instance))
        {
            row.Runs++;
            var cells = new HashSet<ZeroArgPropertyCacheKey>(ZeroArgPropertyCacheKeyComparer.Instance);
            var proxyCells = new HashSet<ProxyKey>();
            var cellProductionToProxy = new Dictionary<ZeroArgPropertyCacheKey, ProxyKey>(ZeroArgPropertyCacheKeyComparer.Instance);
            var established = 0;
            foreach (var recorded in run)
            {
                // Skipped decisions belong to the per-decision record only (WriteEvents).
                if (recorded.Kind is Probe.EventKind.Jump or Probe.EventKind.Reuse)
                    continue;
                if (recorded.Kind == Probe.EventKind.Established)
                {
                    Assert.True(cells.Add((ZeroArgPropertyCacheKey)recorded.Key));
                    proxyCells.Add(CellProxy(recorded, (ZeroArgPropertyCacheKey)recorded.Key));
                    established++;
                    continue;
                }
                CheckChain(row, recorded, inputLists);
                if (recorded.Kind == Probe.EventKind.Visit)
                {
                    row.Visits++;
                    if (!recorded.Decision)
                        row.Cycles++;
                    var active = recorded.Active!;
                    var productionHit = active.Any(prior => prior.Key.Equals(recorded.Key));
                    if (productionHit == recorded.Decision)
                        row.VisitReplayMismatches++;
                    var proxy = VisitProxy(recorded.Wired);
                    var proxyHit = false;
                    foreach (var prior in active)
                    {
                        var same = VisitProxy(prior.Wired).Equals(proxy);
                        proxyHit |= same;
                        if (prior.Key.Equals(recorded.Key))
                        {
                            if (!same) row.ProxyRefinements++;
                        }
                        else if (same) row.VisitMerges++;
                    }
                    if (recorded.Decision && proxyHit)
                    {
                        row.VisitPotentialFlips++;
                        Sample(row, "visit", recorded);
                    }
                    continue;
                }

                if (recorded.Kind == Probe.EventKind.Cell)
                    row.CellEvents++;
                else
                    row.ViewCellEvents++;
                var key = (ZeroArgPropertyCacheKey)recorded.Key;
                if (cells.Contains(key) != recorded.Decision)
                    row.CellReplayMismatches++;
                var cellProxy = CellProxy(recorded, key);
                if (cellProductionToProxy.TryGetValue(key, out var earlierCell) && !earlierCell.Equals(cellProxy))
                    row.ProxyRefinements++;
                cellProductionToProxy.TryAdd(key, cellProxy);
                if (recorded.Decision)
                    row.CellHits++;
                else if (proxyCells.Contains(cellProxy))
                {
                    row.CellFlipsToHit++;
                    Sample(row, "cell", recorded);
                }
            }

            row.CellsEstablished += established;
            row.MinRunCells = Math.Min(row.MinRunCells, established);
            row.MaxRunCells = Math.Max(row.MaxRunCells, established);
            if (row.Case.Corpus == "witness")
                CheckWitnessLookups(row.Case.Id, run);
        }
        // The harness ran five routes, plus our forced async twin. Silent routes established zero cells.
        Assert.InRange(row.Runs, 0, 6);
        if (row.Runs < 6) row.MinRunCells = 0;
    }

    private static void CheckWitnessLookups(string id, IEnumerable<Probe.Event> events)
    {
        var reads = events.Where(e => e.Kind == Probe.EventKind.Cell && e.OwnProperty?.Name is "A" or "B").ToList();
        var first = reads.First();
        var second = reads.Last();
        Assert.Equal("A", first.OwnProperty!.Name);
        Assert.Equal(id == "witness-c3" ? "B" : "A", second.OwnProperty!.Name);
        Assert.False(first.Decision);
        var chain = ActivationChain(first.Wired);
        Assert.Contains(chain, activation => activation is not null);
        Assert.Equal(chain, ActivationChain(second.Wired));
        var left = (ZeroArgPropertyCacheKey)first.Key;
        var right = (ZeroArgPropertyCacheKey)second.Key;
        Assert.Same(left.BindingIdentity, right.BindingIdentity);
        Assert.Same(left.ValueEnvironmentIdentity, right.ValueEnvironmentIdentity);
        Assert.Same(left.RunIdentity, right.RunIdentity);
        var sameOwner = ZeroArgPropertyCacheKeyComparer.OwnerIdentityEquals(left.OwnerIdentity, right.OwnerIdentity);
        Assert.Equal(id == "witness-dag", sameOwner);
        Assert.Contains(reads.Skip(1), read => ZeroArgPropertyCacheKeyComparer.Instance.Equals(right, (ZeroArgPropertyCacheKey)read.Key)
            && read.Decision == sameOwner);
    }

    // THE PER-DECISION RECORD of one case: one line per visit (V), binding-cell lookup (C) and value-view lookup (W)
    // of each run, in order. Tokens name objects within one run only: declarations (d) and activations (a) by
    // reference, visit keys (k) by AliasChaseVisit equality, cells (c) by the store's key comparer. The chain lists
    // the activation of every level of the declaring chain, innermost first ('.' for none). A visit's flag is 1 for
    // a first visit (the set took the key) and its active list holds the keys in the set just before; a lookup's flag
    // is 1 when the store held the key, and its chase column names the visit key of the alias whose cell it reads
    // (a value view keeps the alias's declaration and scope). A J line is a visit the static-end memo replaced and an
    // R line a settled route decision reused, each under the key the alias's visit has. Runs are labelled by kind in
    // order of their first event: on six routes sync1..4 are plain, counted, generic and optimized, async1 the
    // harness's suspending route and async2 the forced twin.
    private static void WriteEvents(TextWriter writer, CensusCase census, List<Probe.Event> events)
    {
        var run = 0;
        var syncRuns = 0;
        var asyncRuns = 0;
        foreach (var group in events.GroupBy(static e => e.Run, ReferenceEqualityComparer.Instance))
        {
            run++;
            var budget = (EvaluationBudget)group.Key!;
            var route = budget.IsAsynchronousRun ? $"async{++asyncRuns}" : $"sync{++syncRuns}";
            var objects = new Dictionary<object, int>(ReferenceEqualityComparer.Instance);
            var visits = new Dictionary<object, int>();
            var cells = new Dictionary<ZeroArgPropertyCacheKey, int>(ZeroArgPropertyCacheKeyComparer.Instance);
            foreach (var recorded in group)
            {
                if (recorded.Kind == Probe.EventKind.Established)
                    continue;
                var declaration = recorded.Wired.Declaration is { } identity ? "d" + Token(objects, identity) : "-";
                var own = (recorded.Kind is Probe.EventKind.Visit or Probe.EventKind.Jump or Probe.EventKind.Reuse
                    ? Probe.OwnProperty(recorded.Wired, budget) : recorded.OwnProperty)?.Name ?? "-";
                var chain = string.Join(",", ActivationChain(recorded.Wired).Select(a => a is null ? "." : "a" + Token(objects, a)));
                string kind, key, active = "", chase;
                if (recorded.Kind == Probe.EventKind.Visit)
                {
                    kind = "V";
                    // An active key was taken by an earlier visit of this run: it already has its token.
                    active = string.Join(",", recorded.Active!.Select(member => "k" + Token(visits, member.Key)));
                    key = "k" + Token(visits, recorded.Key);
                    chase = key;
                }
                else if (recorded.Kind is Probe.EventKind.Jump or Probe.EventKind.Reuse)
                {
                    kind = recorded.Kind == Probe.EventKind.Jump ? "J" : "R";
                    key = "k" + Token(visits, recorded.Key);
                    chase = key;
                }
                else
                {
                    kind = recorded.Kind == Probe.EventKind.Cell ? "C" : "W";
                    key = "c" + Token(cells, (ZeroArgPropertyCacheKey)recorded.Key);
                    chase = "k" + Token(visits, recorded.Chase!);
                }
                writer.Write(string.Create(CultureInfo.InvariantCulture,
                    $"{census.Corpus}\t{census.Id}\t{run}\t{route}\t{kind}\t{declaration}\t{own}\t{chain}\t{(recorded.Decision ? 1 : 0)}\t{key}\t{active}\t{chase}\n"));
            }
        }
    }

    private static int Token<T>(Dictionary<T, int> tokens, T value) where T : notnull
    {
        if (!tokens.TryGetValue(value, out var token))
            tokens.Add(value, token = tokens.Count);
        return token;
    }

    // The premise of the comparison: every nonempty list on a recorded declaring chain is a list of the input graph
    // (the program and the prelude), never one the evaluator built.
    private static void CheckChain(Row row, Probe.Event recorded, HashSet<object> inputLists)
    {
        var depth = 0;
        var violated = false;
        for (var level = recorded.Wired.Parent; level is not null; level = level.Parent)
        {
            depth++;
            if (level.Owner is null)
                row.HostLevels++;
            if ((level.Opens.Count > 0 && !inputLists.Contains(level.Opens))
                || (level.Properties.Count > 0 && !inputLists.Contains(level.Properties)))
            {
                violated = true;
            }
        }
        row.MaxDepth = Math.Max(row.MaxDepth, depth);
        if (violated)
        {
            row.PremiseViolations++;
            Sample(row, "premise", recorded);
        }
    }

    // The lists of the input graph, and its alias LITERALS (an alias written as a block expression, wired to its caller
    // and so keyed by its caller's scope): how many, and how many are reached through more than one edge (the encoder
    // annotates component views for a shared one).
    private static HashSet<object> InputLists(Expr program, Row row)
    {
        var lists = new HashSet<object>(ReferenceEqualityComparer.Instance);
        var visited = new HashSet<object>(ReferenceEqualityComparer.Instance);
        var literalEdges = new Dictionary<Algorithm, int>(ReferenceEqualityComparer.Instance);
        var pending = new Stack<object>();
        pending.Push(program);
        pending.Push(Probe.Prelude);
        while (pending.TryPop(out var node))
        {
            if (node is Expr.AlgorithmExpr { Algorithm: Algorithm.Alias literal })
                literalEdges[literal] = literalEdges.GetValueOrDefault(literal) + 1;
            if (!visited.Add(node))
                continue;
            switch (node)
            {
                case Algorithm algorithm:
                    lists.Add(algorithm.Opens);
                    lists.Add(algorithm.Properties);
                    break;
                case ScopeCtx scope:
                    lists.Add(scope.Opens);
                    lists.Add(scope.Properties);
                    break;
            }
            for (var index = 0; AstStructuralPreflight.TryGetChild(node, index, out var child); index++)
                pending.Push(child);
        }
        row.LiteralAliases = literalEdges.Count;
        row.SharedLiteralAliases = literalEdges.Values.Count(static edges => edges > 1);
        return lists;
    }

    // ---------------------------------------------------------------------------------------------------------------
    // The proxy keys: Lean's value comparison, coarsened
    // ---------------------------------------------------------------------------------------------------------------
    //
    // The proxy compares a level by its ownerless host object (Lean's host mark), the COUNT of its opens and the Property OBJECTS of
    // its property list in order (Lean compares property identities, one per encoded position or per shared
    // (owner, property) pair, and shapes). It ignores component marks. This screens the C# event stream for
    // scope collisions under the encoder's provenance assumptions. The Lean driver measures outcomes and totals.

    private sealed class LevelProxy(ScopeCtx? host, int opens, Property[] properties)
    {
        public readonly ScopeCtx? Host = host;
        public readonly int Opens = opens;
        public readonly Property[] Properties = properties;
    }

    private sealed class ProxyKey(object?[] byEquals, object?[] byReference, LevelProxy[]? chain) : IEquatable<ProxyKey>
    {
        private readonly object?[] _byEquals = byEquals;
        private readonly object?[] _byReference = byReference;
        private readonly LevelProxy[]? _chain = chain;

        public bool Equals(ProxyKey? other)
        {
            if (other is null || _byEquals.Length != other._byEquals.Length || _byReference.Length != other._byReference.Length)
                return false;
            for (var i = 0; i < _byEquals.Length; i++)
                if (!Equals(_byEquals[i], other._byEquals[i]))
                    return false;
            for (var i = 0; i < _byReference.Length; i++)
                if (!ReferenceEquals(_byReference[i], other._byReference[i]))
                    return false;
            if (_chain is null || other._chain is null)
                return _chain is null && other._chain is null;
            if (_chain.Length != other._chain.Length)
                return false;
            for (var i = 0; i < _chain.Length; i++)
            {
                var left = _chain[i];
                var right = other._chain[i];
                if (!ReferenceEquals(left.Host, right.Host) || left.Opens != right.Opens || left.Properties.Length != right.Properties.Length)
                    return false;
                for (var j = 0; j < left.Properties.Length; j++)
                    if (!ReferenceEquals(left.Properties[j], right.Properties[j]))
                        return false;
            }
            return true;
        }

        public override bool Equals(object? obj) => Equals(obj as ProxyKey);

        public override int GetHashCode()
        {
            var hash = new HashCode();
            foreach (var part in _byEquals)
                hash.Add(part);
            foreach (var part in _byReference)
                hash.Add(part is null ? 0 : RuntimeHelpers.GetHashCode(part));
            if (_chain is not null)
            {
                hash.Add(_chain.Length);
                foreach (var level in _chain)
                {
                    hash.Add(level.Host is null ? 0 : RuntimeHelpers.GetHashCode(level.Host));
                    hash.Add(level.Opens);
                    foreach (var property in level.Properties)
                        hash.Add(RuntimeHelpers.GetHashCode(property));
                }
            }
            return hash.ToHashCode();
        }
    }

    private static LevelProxy[] ChainProxy(ScopeCtx? scope)
    {
        var levels = new List<LevelProxy>();
        for (var level = scope; level is not null; level = level.Parent)
        {
            levels.Add(new LevelProxy(
                level.Owner is null ? level : null,
                level.Opens.Count,
                level.Properties.Count == 0 ? [] : [.. level.Properties]));
        }
        return [.. levels];
    }

    private static object?[] ActivationChain(Algorithm wired)
    {
        var chain = new List<object?>();
        for (var level = wired.Parent; level is not null; level = level.Parent)
            chain.Add(level.Activation);
        return [.. chain];
    }

    // Every activation, including absent entries, must agree for a fixed-chain visit comparison.
    private static ProxyKey VisitProxy(Algorithm wired)
        => new([wired.Declaration], ActivationChain(wired), ChainProxy(wired.Parent));

    // A cell: the production binding, environment and run identities, with the owner's proxy.
    // PropertyDeclaringOwner.CacheIdentityOfLevel for a property alias; StructuralOwnerIdentity.FromScope otherwise.
    private static ProxyKey CellProxy(Probe.Event recorded, ZeroArgPropertyCacheKey key)
    {
        var scope = recorded.Wired.Parent;
        ProxyKey owner = recorded.OwnProperty is not null && scope is not null
            ? scope.Owner is not null
                ? new(["property"], [scope.Declaration], ChainProxy(scope))
                : new(["host"], [scope], null)
            : new(["scope"], [], ChainProxy(scope));
        return new([owner], [key.BindingIdentity, key.ValueEnvironmentIdentity, key.RunIdentity], null);
    }

    private static void Sample(Row row, string kind, Probe.Event recorded)
    {
        if (Samples.Count < 200)
            Samples.Add($"{row.Case.Corpus}\t{row.Case.Id}\t{kind}\t{recorded.Kind}\t{recorded.Decision}\t{recorded.Wired.GetType().Name}");
    }

    // The encoder's provenance decision for the case: whether it annotates component views (one declaration with two
    // opens/property lists, or a shared alias literal) — the only annotation that carries C#'s list identity beyond
    // property identities.
    private static string Provenance(Expr program)
    {
        try
        {
            var encoding = new LeanAstEncoding(program, LeanEncodingDomain.EvaluatorEvidence);
            _ = encoding.Complete(encoding.EncodeExpr(program));
            var flag = (bool)typeof(LeanAstEncoding).GetField("_needsComponentProvenance", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(encoding)!;
            return flag ? "views" : "plain";
        }
        catch (NotSupportedException)
        {
            return "refused";
        }
    }

    // ---------------------------------------------------------------------------------------------------------------
    // The corpora
    // ---------------------------------------------------------------------------------------------------------------

    private static IEnumerable<CensusCase> Cases(IReadOnlyList<CensusCase> modules, IReadOnlyList<CensusCase> openModules)
    {
        foreach (var (id, program) in WitnessTrees())
            yield return new("witness", id, program, () => LeanAstEncoder.EncodeExpr(program), null);

        foreach (var hostCase in HostParentDifferentialCorpus.AllCases())
            yield return new("host-parent", hostCase.Id, hostCase.Program, () => LeanAstEncoder.EncodeExpr(hostCase.Program), null,
                hostCase.Divergence?.LeanNeutral, hostCase.Divergence?.CSharpNeutral);

        foreach (var (id, program) in HostBuiltTrees())
            yield return new("host-built", id, program, () => LeanAstEncoder.EncodeExpr(program), null);

        foreach (var module in modules)
            yield return module;

        foreach (var openModule in openModules)
            yield return openModule;

        foreach (var reentryCase in ConsultedLevelReentryFamily.Cases.Where(static c => !c.Recovering))
        {
            yield return FromSource("consulted-level", reentryCase.Id, reentryCase.Source);
        }

        foreach (var (id, source) in TargetedSources())
        {
            yield return FromSource("targeted", id, source);
        }

        foreach (var spec in LanguageSpecCorpus.AllCases())
        {
            if (spec.Outcome == SpecOutcome.ParseError || spec.LeanProgram is null || spec.LeanProgramOverride is not null)
                continue;
            var root = SourceProvenance.ParseValid(spec.Source).Root;
            var leanProgram = spec.LeanProgram;
            yield return new("language-spec", spec.Id, new Expr.AlgorithmExpr(root), () => leanProgram, spec.LeanRootRows);
        }

        foreach (var explorer in SemanticExplorerCorpus.AllCases())
        {
            if (explorer.LeanProgram is not { } leanProgram)
                continue;
            var parsed = Parser.Parse(explorer.Source);
            if (parsed.HasErrors)
                continue;
            yield return new("semantic-explorer", explorer.Id, new Expr.AlgorithmExpr(parsed.Root), () => leanProgram, explorer.LeanRootRows);
        }
    }

    // The module differential corpus: `load` resolves at parse time, so the parsed tree holds each loaded module's
    // elaborated structure. Fixtures the front end rejects and the deferred-region fixture (it fetches during
    // execution, and the encoder refuses it as evaluator evidence) are left out, as the module Lean artifact leaves them.
    private static async Task<List<CensusCase>> ModuleCases()
    {
        var cases = new List<CensusCase>();
        foreach (var fixture in ModuleDifferentialCorpus.Cases)
        {
            if (fixture.Diagnostic is not null || fixture.Exclusion is not null)
            {
                Skipped.Add($"module\t{fixture.Id}\t{fixture.Exclusion}");
                continue;
            }
            var parsed = await Parser.ParseAsync(fixture.Source, ModuleDifferentialCorpus.Server().Options());
            Assert.Empty(parsed.Diagnostics);
            var program = new Expr.AlgorithmExpr(parsed.Root);
            cases.Add(new("module", fixture.Id, program, () => LeanAstEncoder.EncodeExpr(program), null, Expected: fixture.Expected));
        }
        return cases;
    }

    // THE OPEN AND MODULE SOURCES (6 December 2026): ordinary source whose runtime-target aliases are read through
    // `open` (of a property, an inline block and a loaded module) and through loaded modules' members, so their binding
    // cells are really looked up. The module corpus above reaches none. Each program parses cleanly over a fixed
    // module server, `load` resolves at parse time, and its outcome is pinned (Expected) on every route.
    // `(10, 10)` is one binding cell and `(10, 100)` two, as in the witness: the cell's receiver `Pick(tick())`
    // selects by the tick of its first establishment.
    private const string PickText = "Cap(meta r) = r\nTen(x) = x * 10\nHun(x) = x * 100\nPick(n) = if(n == 1, Cap(Ten(0)), Cap(Hun(0)))\n";
    private const string CellUrl = "https://mods.test/cell.kat";
    private const string CellAliasUrl = "https://MODS.test:443/./cell.kat#alias";
    private const string CellTwinUrl = "https://mods.test/cell2.kat";
    private const string NestUrl = "https://mods.test/nest.kat";
    private const string OpenerUrl = "https://mods.test/opener.kat";
    private const string OpenerTwinUrl = "https://mods.test/opener2.kat";
    private const string LocalUrl = "https://mods.test/local.kat";
    private const string BoxUrl = "https://mods.test/box.kat";

    private static readonly (string Url, string Source)[] OpenModuleFiles =
    [
        // Two runtime-target aliases, both exported: one cell each per run (no call owns the module's root).
        (CellUrl, PickText + "public A = Pick(tick()).Algorithm\npublic B = Pick(tick()).Algorithm"),
        // The same text under another URL: another declaration.
        (CellTwinUrl, PickText + "public A = Pick(tick()).Algorithm\npublic B = Pick(tick()).Algorithm"),
        // A static alias through a nested module's member to its runtime-target alias.
        (NestUrl, $"S = load('{CellUrl}')\npublic A2 = S.A"),
        // A static alias to a name the module's own open provides; the twin is the same text under another URL.
        (OpenerUrl, $"open S\nS = load('{CellUrl}')\npublic A3 = A"),
        (OpenerTwinUrl, $"open S\nS = load('{CellUrl}')\npublic A3 = A"),
        // A local-only alias in a called member: its row reads the member's parameter.
        (LocalUrl, PickText + "public Use(k) = {\n  A = Pick(tick() + k * 0).Algorithm\n  A(1)\n}"),
        (BoxUrl, "public G(x) = x * 10"),
    ];

    internal static IEnumerable<(string Id, string Source, string Expected)> OpenModuleSources()
    {
        yield return ("module-path-twice", $"M = load('{CellUrl}')\nM.A(1), M.A(1)", "ok raw=S[10, 10] n=2");
        yield return ("module-two-slots", $"M = load('{CellUrl}')\nM.A(1), M.B(1), M.A(1)", "ok raw=S[10, 100, 10] n=3");
        yield return ("module-same-url-two-holders", $"M = load('{CellUrl}')\nN = load('{CellAliasUrl}')\nM.A(1), N.A(1)", "ok raw=S[10, 10] n=2");
        yield return ("module-twin-urls", $"M = load('{CellUrl}')\nN = load('{CellTwinUrl}')\nM.A(1), N.A(1)", "ok raw=S[10, 100] n=2");
        yield return ("module-open-and-path", $"open M\nM = load('{CellUrl}')\nA(1), M.A(1), B(1)", "ok raw=S[10, 10, 100] n=3");
        yield return ("module-open-two-blocks", $"M = load('{CellUrl}')\nP = {{\n  open M\n  A(1)\n}}\nQ = {{\n  open M\n  A(1)\n}}\nP, Q, M.A(1)", "ok raw=S[10, 10, 10] n=3");
        yield return ("module-open-in-calls", $"M = load('{CellUrl}')\nF(k) = {{\n  open M\n  A(1) + k\n}}\nF(0), F(1), M.A(1)", "ok raw=S[10, 11, 10] n=3");
        yield return ("module-nested-chase", $"N = load('{NestUrl}')\nM = load('{CellUrl}')\nN.A2(1), M.A(1)", "ok raw=S[10, 10] n=2");
        yield return ("module-open-nested", $"open N\nN = load('{NestUrl}')\nA2(1), N.A2(1)", "ok raw=S[10, 10] n=2");
        yield return ("module-opener-twins", $"O = load('{OpenerUrl}')\nP = load('{OpenerTwinUrl}')\nM = load('{CellUrl}')\nO.A3(1), P.A3(1), M.A(1)", "ok raw=S[10, 10, 10] n=3");
        yield return ("module-local-only", $"M = load('{LocalUrl}')\nM.Use(0), M.Use(0)", "ok raw=S[10, 100] n=2");
        yield return ("module-param-path", $"M = load('{BoxUrl}')\nUse(b) = {{\n  A = b.G\n  A(9)\n}}\nUse(M), Use(M)", "ok raw=S[90, 90] n=2");
        yield return ("module-own-shadows-open", $"open M\nM = load('{CellUrl}')\n{PickText}A = Pick(tick()).Algorithm\nA(1), M.A(1)", "ok raw=S[10, 100] n=2");
        yield return ("inline-open-block", $"open {{\n  {PickText.Replace("\n", "\n  ", StringComparison.Ordinal)}public A = Pick(tick()).Algorithm\n}}\nA(1), A(1)", "ok raw=S[10, 10] n=2");
        yield return ("open-property-in-calls", $"{PickText}Lib = {{\n  public A = Pick(tick()).Algorithm\n}}\nF(k) = {{\n  open Lib\n  A(1) + k\n}}\nG = {{\n  open Lib\n  A(1)\n}}\nF(0), F(1), G, Lib.A(1)", "ok raw=S[10, 11, 10, 10] n=4");
        yield return ("open-two-libs-same-text", $"{PickText}L1 = {{\n  public A = Pick(tick()).Algorithm\n}}\nL2 = {{\n  public A = Pick(tick()).Algorithm\n}}\nP = {{\n  open L1\n  A(1)\n}}\nQ = {{\n  open L2\n  A(1)\n}}\nP, Q, L1.A(1)", "ok raw=S[10, 100, 10] n=3");
    }

    private static async Task<List<CensusCase>> OpenModuleCases()
    {
        var cases = new List<CensusCase>();
        foreach (var (id, source, expected) in OpenModuleSources())
        {
            var parsed = await Parser.ParseAsync(source, new ModuleRouteAgreement.Modules(OpenModuleFiles).Options());
            Assert.True(parsed.Diagnostics.Count == 0, $"{id}: {string.Join("; ", parsed.Diagnostics.Select(d => d.Code + " " + d.Message))}");
            var program = new Expr.AlgorithmExpr(parsed.Root);
            cases.Add(new("open-module", id, program, () => LeanAstEncoder.EncodeExpr(program), null, Expected: expected));
        }
        return cases;
    }

    private static CensusCase FromSource(string corpus, string id, string source)
    {
        var root = SourceProvenance.ParseValid(source).Root;
        return new(corpus, id, new Expr.AlgorithmExpr(root), () => LeanAstEncoder.EncodeProgram(root), LeanAstEncoder.EncodeRootRowInputs(root));
    }

    // `(10, 10)` is one binding cell and `(10, 100)` two: the cell's receiver `Pick(tick())` selects by the tick.
    private const string WitnessSource = """
        Cap(meta r) = r
        Ten(x) = x * 10
        Hun(x) = x * 100
        Pick(n) = if(n == 1, Cap(Ten(0)), Cap(Hun(0)))
        F(k) = {
          L = {
            A = Pick(tick()).Algorithm
            B = Pick(tick()).Algorithm
            0
          }
          M = {
            A = Pick(tick()).Algorithm
            B = Pick(tick()).Algorithm
            0
          }
          L.A(1), M.SLOT(1)
        }
        F(0)
        """;

    // THE WITNESS TREES. Each replaces F's owner M by a view of L's owner, keeping every other node elaborated:
    //   dag:  M is L's owner object itself, rows L.A(1), M.A(1): one owner reached twice;
    //   copy: M is a record copy of L's owner with a DISTINCT property list holding the SAME Property objects;
    //   c3:   M is a record copy whose slots hold L's two alias declarations in OPPOSITE slots (Lean 14, C3), with B
    //         local-only on k in both owners, rows L.A(1), M.B(1): one alias declaration, exported in L, local-only in M.
    internal static IEnumerable<(string Id, Expr Program)> WitnessTrees()
    {
        yield return ("witness-dag", Witness("A", static left => left));
        yield return ("witness-copy", Witness("A", static left => left with { Properties = [.. left.Properties] }));
        yield return ("witness-c3", Witness("B", static left => left with
        {
            Properties = [left.Properties[0] with { Value = left.Properties[1].Value }, left.Properties[1] with { Value = left.Properties[0].Value }],
        }));
    }

    private static Expr Witness(string slot, Func<Algorithm.User, Algorithm.User> view)
    {
        var root = SourceProvenance.ParseValid(WitnessSource.Replace("SLOT", slot, StringComparison.Ordinal)).Root;
        var fIndex = Index(root.Properties, "F");
        var f = (Algorithm.User)root.Properties[fIndex].Value;
        var lIndex = Index(f.Properties, "L");
        var mIndex = Index(f.Properties, "M");
        var l = (Algorithm.User)f.Properties[lIndex].Value;
        Assert.All(l.Properties, static property => Assert.IsType<Algorithm.Alias>(property.Value));
        // B is local-only on F's k in every witness (an input of the host tree: its row reads no input).
        var local = l.Properties[1] with
        {
            Exposure = PropertyExposure.LocalOnlyCapturedAncestorParameters,
            RequiredAncestorParameters = ["k"],
        };
        var left = l with { Properties = [l.Properties[0], local] };
        var fProperties = f.Properties.ToList();
        fProperties[lIndex] = f.Properties[lIndex] with { Value = left };
        fProperties[mIndex] = f.Properties[mIndex] with { Value = view(left) };
        var rootProperties = root.Properties.ToList();
        rootProperties[fIndex] = root.Properties[fIndex] with { Value = f with { Properties = fProperties } };
        return new Expr.AlgorithmExpr(root with { Properties = rootProperties });
    }

    private static int Index(IReadOnlyList<Property> properties, string name)
    {
        for (var index = 0; index < properties.Count; index++)
            if (properties[index].Name == name)
                return index;
        throw new InvalidOperationException($"No property {name}.");
    }

    // CallableAliasBindingIndirectionTests: a host-built cycle closed through an open (the runtime chase reports it)
    // and a shared host alias revisited in a different scope (not a cycle).
    private static IEnumerable<(string Id, Expr Program)> HostBuiltTrees()
    {
        var lib = new Algorithm.User(null, [], [], [new Property("X", new Algorithm.Alias(null, [], [], new Expr.Resolve("A")), IsPublic: true)], []);
        yield return ("host-cycle-through-open", new Expr.AlgorithmExpr(new Algorithm.User(
            null,
            [],
            [new Expr.Resolve("Lib")],
            [new Property("Lib", lib), new Property("A", new Algorithm.Alias(null, [], [], new Expr.Resolve("X")))],
            [new Expr.Call(new Expr.Resolve("A"), [new Expr.Num(1)])])));

        var shared = new Algorithm.Alias(null, [], [], new Expr.Resolve("F"));
        var terminal = new Algorithm.User(null, Algorithm.NormalParameters(["x"]), [], [], [new Expr.Param("x")]);
        var sharedLib = new Algorithm.User(null, [], [], [new Property("A", shared), new Property("F", terminal)], []);
        var indirect = new Algorithm.Alias(null, [], [], new Expr.DotCall(new Expr.Resolve("Lib"), "A", null));
        yield return ("host-shared-alias-revisit", new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("A", shared), new Property("F", indirect), new Property("Lib", sharedLib)],
            [new Expr.Call(new Expr.Resolve("A"), [new Expr.Num(5)])])));
    }

    // The targeted sources of the alias chase key census, and sources that reach binding cells through opens,
    // structural paths and nested owners.
    private static IEnumerable<(string Id, string Source)> TargetedSources()
    {
        const string pick = "Cap(meta r) = r\nTen(x) = x * 10\nHun(x) = x * 100\nPick(n) = if(n == 1, Cap(Ten(0)), Cap(Hun(0)))\n";
        yield return ("nested-static-block", "F(x) = {\n  G(y) = {\n    H(z) = z + x + y\n    S = {\n      A = H\n    }\n    S.A(1)\n  }\n  G(1) + G(2)\n}\nF(10) + F(20)");
        yield return ("runtime-row-twice", "Use(f) = {\n  A = f\n  A(9)\n}\nTwice(g) = Use(g) + Use(g)\nInc(x) = x + 1\nTwice(Inc)");
        yield return ("nested-runtime-member", "Box = {\n  G(x) = x * 10\n}\nWrap(b) = {\n  Inner(y) = {\n    A = b.G\n    A(y)\n  }\n  Inner(1) + Inner(2)\n}\nWrap(Box) + Wrap(Box)");
        yield return ("nested-algorithm-link", "R(x) = x + 100\nF(x) = {\n  G(y) = {\n    A = R.Algorithm\n    A(x + y)\n  }\n  G(1) + G(2)\n}\nF(1) + F(2)");
        yield return ("link-chain", "Box = {\n  public M = Box\n  public V = 7\n  V(1)\n}\nA6 = Box\nA5 = A6.Algorithm\nA4 = A5.Algorithm\nA3 = A4.Algorithm\nA2 = A3.Algorithm\nA1 = A2.Algorithm\nA1");
        yield return ("nested-link-chain", "F(x) = {\n  G(y) = {\n    Box = {\n      public M = Box\n      public V = 7\n    }\n    A4 = Box\n    A3 = A4.Algorithm\n    A2 = A3.Algorithm\n    A1 = A2.Algorithm\n    A1.V + x + y\n  }\n  G(1) + G(2)\n}\nF(1) + F(2)");
        yield return ("cell-two-owners", pick + "L = { public A = Pick(tick()).Algorithm }\nM = { public A = Pick(tick()).Algorithm }\nL.A(1), M.A(1)");
        yield return ("cell-open-and-path", pick + "F(k) = {\n  B = { public A = Pick(tick()).Algorithm\n  0 }\n  C = { open B\n  A(1) }\n  B.A(1), C\n}\nF(0)");
        yield return ("cell-empty-owners-same-opens", pick + "Lib = { public A = Pick(tick()).Algorithm }\nF(k) = {\n  P = { open Lib\n  A(1) }\n  Q = { open Lib\n  A(1) }\n  P, Q\n}\nF(0)");
        yield return ("cell-nested-owner-twice", pick + "F(k) = {\n  Outer = { C = { A = Pick(tick()).Algorithm\n  A(1) + 0 }\n  C + 0 }\n  Outer, Outer.C.A(1), Outer()\n}\nF(0)");
        yield return ("cell-sibling-blocks", pick + "F(k) = {\n  P = { A = Pick(tick()).Algorithm\n  A(1) }\n  Q = { A = Pick(tick()).Algorithm\n  A(1) }\n  P, Q, P\n}\nF(0)");
        yield return ("cell-local-only", pick + "F(k) = {\n  Outer = { A = Pick(tick() + k).Algorithm\n  A(1) }\n  Outer, Outer, Outer(), Outer()\n}\nF(0)");
    }

    // ---------------------------------------------------------------------------------------------------------------
    // Outputs
    // ---------------------------------------------------------------------------------------------------------------

    private static void WriteRows(string path, List<Row> rows)
    {
        var text = new StringBuilder();
        text.Append("corpus\tid\toutcome\ttwinAgrees\tencoding\truns\tvisits\tcycles\tvisitMerges\tvisitPotentialFlips\t")
            .Append("cellEvents\tviewCellEvents\tcellHits\tcellsEstablished\tminRunCells\tmaxRunCells\tcellFlipsToHit\tcellReplayMismatches\t")
            .Append("proxyRefinements\tpremiseViolations\thostLevels\tmaxDepth\tvisitReplayMismatches\tliteralAliases\tsharedLiteralAliases\texpectedLean\tinputDomain\n");
        foreach (var row in rows)
        {
            var hasCells = row.MaxRunCells > 0 || row.CellEvents + row.ViewCellEvents > 0;
            text.Append(CultureInfo.InvariantCulture,
                    $"{row.Case.Corpus}\t{row.Case.Id}\t{Flatten(row.Outcome)}\t{(row.TwinOutcome == row.Outcome ? 1 : 0)}\t{row.Encoding}\t{row.Runs}\t{row.Visits}\t{row.Cycles}\t{row.VisitMerges}\t{row.VisitPotentialFlips}\t")
                .Append(CultureInfo.InvariantCulture,
                    $"{row.CellEvents}\t{row.ViewCellEvents}\t{row.CellHits}\t{row.CellsEstablished}\t{(hasCells ? row.MinRunCells : 0)}\t{row.MaxRunCells}\t{row.CellFlipsToHit}\t{row.CellReplayMismatches}\t")
                .Append(CultureInfo.InvariantCulture,
                    $"{row.ProxyRefinements}\t{row.PremiseViolations}\t{row.HostLevels}\t{row.MaxDepth}\t{row.VisitReplayMismatches}\t")
                .Append(CultureInfo.InvariantCulture,
                    $"{row.LiteralAliases}\t{row.SharedLiteralAliases}\t{row.Case.ExpectedLean}\t{InputDomain(row.Case)}\n");
        }
        File.WriteAllText(path, text.ToString());
    }

    // The encoder's text of every witness tree, with the C# outcome and per-run cell count as guards for the Lean phase.
    private static void WriteWitnesses(string path, List<Row> rows)
    {
        var text = new StringBuilder();
        foreach (var row in rows.Where(static r => r.Case.Corpus == "witness"))
        {
            Assert.Equal(row.MinRunCells, row.MaxRunCells);
            Assert.StartsWith("ok raw=", row.Outcome, StringComparison.Ordinal);
            var raw = row.Outcome["ok raw=".Length..row.Outcome.LastIndexOf(" n=", StringComparison.Ordinal)];
            var program = row.Case.LeanProgram()!;
            // `open … in` scopes one command, so every guard carries its own.
            text.Append(CultureInfo.InvariantCulture, $"-- witness {row.Case.Id}: C# {row.Outcome}, {row.MaxRunCells} binding cells in every C# run\n")
                .Append(CultureInfo.InvariantCulture, $"open KatLang in\n#guard ScopeIdentity.observe ({program}) == ({LeanAstEncoder.QuoteString(raw)}, {row.MaxRunCells})\n");
            if (row.MaxRunCells == 2)
                text.Append($"open KatLang in\n#guard ScopeIdentity.distinctRecordedKeys ({program}) false\n");
        }
        var distinct = rows.Single(r => r.Case.Id == "HP-14q").Case.LeanProgram()!;
        var shared = rows.Single(r => r.Case.Id == "HP-14r").Case.LeanProgram()!;
        text.Append($"open KatLang in\n#guard ScopeIdentity.distinctRecordedKeys ({distinct}) true\n")
            .Append($"open KatLang in\n#guard ScopeIdentity.observe ({shared}) == (\"S[7, 7]\", 1)\n");
        File.WriteAllText(path, text.ToString().ReplaceLineEndings("\n"));
    }

    // Lean 14 C3 as the alias chase key experiment built it: two views of ONE declaration put the same alias in
    // opposite exposure slots. Encode the whole public graph in one call so the views share a provenance namespace.
    private static void WriteCrossExposurePair(string path)
    {
        var first = new Algorithm.Alias(null, [], [], new Expr.Param("p"));
        var second = new Algorithm.Alias(null, [], [], new Expr.Param("p"));
        var exported = new Property("A", first);
        var local = new Property("B", second, Exposure: PropertyExposure.LocalOnlyCapturedAncestorParameters)
            { RequiredAncestorParameters = ["p"] };
        var left = new Algorithm.User(null, [new CaptureParameterPattern("p")], [], [exported, local], [new Expr.Num(1)]);
        var right = left with { Properties = [exported with { Value = second }, local with { Value = first }] };
        var pair = new Expr.Capture([new Expr.AlgorithmExpr(left), new Expr.AlgorithmExpr(right)]);
        var encoded = LeanAstEncoder.EncodeExpr(pair);

        var ctx = Evaluator.EvalCtx.Empty;
        var activation = ParameterActivation.Capture([], ctx, [], invoked: true);
        var a = Probe.CellInView(left, first, activation, ctx);
        var b = Probe.CellInView(right, first, activation, ctx);
        Assert.Same(exported, a.Binding);
        Assert.Same(right.Properties[1], b.Binding);
        Assert.Same(a.Key.BindingIdentity, b.Key.BindingIdentity);
        Assert.Same(a.Key.ValueEnvironmentIdentity, b.Key.ValueEnvironmentIdentity);
        Assert.Same(a.Key.RunIdentity, b.Key.RunIdentity);
        Assert.False(ZeroArgPropertyCacheKeyComparer.OwnerIdentityEquals(a.Key.OwnerIdentity, b.Key.OwnerIdentity));
        Assert.False(ZeroArgPropertyCacheKeyComparer.Instance.Equals(a.Key, b.Key));
        File.WriteAllText(path, $"open KatLang in\n#guard CrossExposure.observes ({encoded}) true\n".ReplaceLineEndings("\n"));
    }

    // The Lean half: every case with a C# visit or store lookup whose program Lean can run, through the scratch build
    // of KatLang.lean that traces the same decisions (instrument.py; the traces go to stderr), and through the
    // repository's build, whose output must be the same. Each run is announced by an `ASI RUN` trace. Each output line:
    // corpus/id, plain cells, counted cells, the shared observation. The Lean-only controls follow the cases: the
    // unmarked trees of ScopeIdentity.lean §2 and their annotated variants.
    private static void WriteLeanDriver(string path, string manifestPath, List<Row> rows)
    {
        var text = new StringBuilder();
        text.Append("""
            import KatLang

            /-! Generated by AliasScopeIdentityCensus (docs/design/experiments/alias-scope-identity). Run with `lake env lean --run`.
                Against the instrumented scratch build, every chase visit and binding-cell store lookup also prints an `ASI` trace. -/

            set_option maxRecDepth 4096

            namespace AliasScopeIdentityDriver
            open KatLang


            """).Append(LeanObsTemplate.SharedDefinitions).Append("""


            /-- Both public routes of one case, each announced by a RUN trace so the decisions it traces are attributed to it:
                the binding cells each run records (on success and failure) and the shared observation (`obs`). -/
            def traced (id : String) (c : ProgramCase) : String :=
              let plain := dbgTrace ("ASI\tRUN\t" ++ id ++ "\tplain") fun _ => (runResultM c.expr c.rootRows).runState EvalState.empty
              let counted := dbgTrace ("ASI\tRUN\t" ++ id ++ "\tcounted") fun _ => (runCountedM c.expr c.rootRows).runState EvalState.empty
              let o := match counted.1, plain.1 with
                | .ok (r, n), .ok r2 =>
                    if r == r2 then s!"ok raw={neutral r} n={n}"
                    else s!"internalMismatch counted={neutral r} plain={neutral r2}"
                | .error e1, .error e2 =>
                    if errCategory e1 == errCategory e2 then s!"err {errCategory e1}"
                    else s!"internalMismatch countedErr={errCategory e1} plainErr={errCategory e2}"
                | .ok (r, _), .error e2 => s!"internalMismatch counted=ok:{neutral r} plain=err:{errCategory e2}"
                | .error e1, .ok r2 => s!"internalMismatch counted=err:{errCategory e1} plain=ok:{neutral r2}"
              s!"{plain.2.aliasCells.length}\t{counted.2.aliasCells.length}\t{o}"

            /-! ### Lean-only controls

                The trees of `ScopeIdentity.lean` §2 (these definitions copy that section's): two owner views L and M of one
                declaration (`.shared 20`), slot A exported and slot B local-only on `k`, each holding an alias whose row is
                `Pick(tick()).Algorithm`. They are hand-built Lean inputs with no C# tree; the comparison pairs their traces
                with the C# witness runs. -/
            namespace Controls

            def row : Expr := .dotCall (.call (.resolve "Pick") [.call (.resolve "tick") []]) "Algorithm" none

            def aliasOf (declaration : Nat) : Algorithm := .alias none [] [] row (some (.shared declaration))

            def view (first second : Nat) (owner : PropertyIdentity) (a b : Option PropertyIdentity) : Algorithm :=
              (alg [] []
                [{ privateProp "A" (aliasOf first) with identity := a },
                 { privateLocalProp "B" (.localCapturedAncestorParams ["k"]) (aliasOf second) with identity := b }]
                [.num 0]).withDeclarationId (some owner)

            def library : List PropDef :=
              [ privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]),
                privateProp "Ten" (alg ["x"] [] [] [.binary .mul (.param "x") (.num 10)]),
                privateProp "Hun" (alg ["x"] [] [] [.binary .mul (.param "x") (.num 100)]),
                privateProp "Pick" (alg ["n"] [] [] [.call (.resolve "if")
                  [.comparison (.param "n") [{ op := .eq, operand := .num 1 }],
                   .call (.resolve "Cap") [.call (.resolve "Ten") [.num 0]],
                   .call (.resolve "Cap") [.call (.resolve "Hun") [.num 0]]]]) ]

            def program (l m : Algorithm) (slot : Ident) : ProgramCase :=
              { expr := .algorithmExpr (alg [] [] (library ++ [privateProp "F" (alg ["k"] [] [privateProp "L" l, privateProp "M" m]
                  [.dotCall (.resolve "L") "A" (some [.num 1]), .dotCall (.resolve "M") slot (some [.num 1])])])
                  [.call (.resolve "F") [.num 0]]) }

            def shared (n : Nat) : Option PropertyIdentity := some (.shared n)

            def cases : List (String × ProgramCase) :=
              [ ("control/unmarked-c3", program (view 7 8 (.shared 20) (shared 10) (shared 11)) (view 8 7 (.shared 20) (shared 10) (shared 11)) "B"),
                ("control/fresh-c3", program (view 7 8 (.shared 20) none none) (view 8 7 (.shared 20) none none) "B"),
                ("control/views-c3", program (view 7 8 (.sharedView 20 1) (shared 10) (shared 11)) (view 8 7 (.sharedView 20 2) (shared 10) (shared 11)) "B"),
                ("control/unmarked-copy", program (view 7 8 (.shared 20) (shared 10) (shared 11)) (view 7 8 (.shared 20) (shared 10) (shared 11)) "A"),
                ("control/views-copy", program (view 7 8 (.sharedView 20 1) (shared 10) (shared 11)) (view 7 8 (.sharedView 20 2) (shared 10) (shared 11)) "A") ]

            end Controls


            """);
        var manifest = new StringBuilder("corpus\tid\tlean\treason\n");
        var entries = new List<string>();
        var index = 0;
        foreach (var row in rows)
        {
            if (row.Visits + row.CellEvents + row.ViewCellEvents == 0)
                continue;
            string? program;
            try
            {
                program = row.Case.LeanProgram();
            }
            catch (Exception exception)
            {
                manifest.Append(CultureInfo.InvariantCulture, $"{row.Case.Corpus}\t{row.Case.Id}\t0\t{Flatten(exception.GetType().Name + ": " + exception.Message)}\n");
                continue;
            }
            if (program is null)
            {
                manifest.Append(CultureInfo.InvariantCulture, $"{row.Case.Corpus}\t{row.Case.Id}\t0\tno Lean program\n");
                continue;
            }

            var name = $"c{index++}";
            text.Append(CultureInfo.InvariantCulture, $"def {name} : Expr :=\n  {program}\n\n");
            var quoted = LeanAstEncoder.QuoteString(row.Case.Corpus + "/" + row.Case.Id);
            entries.Add(row.Case.LeanRootRows is { } rootRows
                ? $"({quoted}, withRootRows {name} {rootRows})"
                : $"({quoted}, ({{ expr := {name} }} : ProgramCase))");
            manifest.Append(CultureInfo.InvariantCulture, $"{row.Case.Corpus}\t{row.Case.Id}\t1\t\n");
        }

        text.Append("def cases : List (String × ProgramCase) := [\n  ")
            .Append(string.Join(",\n  ", entries))
            .Append("]\n\nend AliasScopeIdentityDriver\n\n")
            .Append("""
                def main : IO Unit := do
                  for (id, c) in AliasScopeIdentityDriver.cases ++ AliasScopeIdentityDriver.Controls.cases do
                    IO.println s!"{id}\t{AliasScopeIdentityDriver.traced id c}"

                """);
        File.WriteAllText(path, text.ToString().ReplaceLineEndings("\n"));
        File.WriteAllText(manifestPath, manifest.ToString());
    }

    private static string Flatten(string text) => text.Replace('\t', ' ').Replace('\r', ' ').Replace('\n', ' ');
}
