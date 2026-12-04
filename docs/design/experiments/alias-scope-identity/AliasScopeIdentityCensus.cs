// Alias scope identity experiment (docs/design/experiments/alias-scope-identity/README.md). reproduce.ps1 copies this
// class into a scratch copy of dotnet/tests/KatLang.Tests, beside the probe instrument.py installs in the library; it is
// never built in the repository. Run it with ALIAS_SCOPE_IDENTITY_OUT set to an output directory.
//
// The visit comparison holds the entire activation chain fixed. Cells use their production binding, environment
// and run identities. The witness reads also check every activation explicitly.
using System.Globalization;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Text;
using KatLang.Evaluation.Caching;
using KatLang.ParserFuzz;
using KatLang.Tests.LanguageSpec;
using Probe = KatLang.Evaluator.AliasScopeIdentityProbe;

namespace KatLang.Tests;

public sealed class AliasScopeIdentityCensus
{
    private sealed record CensusCase(string Corpus, string Id, Expr Program, Func<string?> LeanProgram, string? LeanRootRows,
        string? ExpectedLean = null, string? Expected = null);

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
        foreach (var census in Cases(modules))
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

            Analyze(row, Probe.Drain());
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

    private static IEnumerable<CensusCase> Cases(IReadOnlyList<CensusCase> modules)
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
            .Append("proxyRefinements\tpremiseViolations\thostLevels\tmaxDepth\tvisitReplayMismatches\tliteralAliases\tsharedLiteralAliases\texpectedLean\n");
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
                    $"{row.LiteralAliases}\t{row.SharedLiteralAliases}\t{row.Case.ExpectedLean}\n");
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

    // The Lean half: every case with a C# binding-cell event whose program Lean can run, against the repository's
    // build. Each line: id, plain cells, counted cells, the shared observation.
    private static void WriteLeanDriver(string path, string manifestPath, List<Row> rows)
    {
        var text = new StringBuilder();
        text.Append("""
            import KatLang

            /-! Generated by AliasScopeIdentityCensus (docs/design/experiments/alias-scope-identity). Run with `lake env lean --run`. -/

            set_option maxRecDepth 4096

            namespace AliasScopeIdentityDriver
            open KatLang


            """).Append(LeanObsTemplate.SharedDefinitions).Append("""


            /-- The binding cells ONE run records, on success and failure: plain and counted. -/
            def cells (c : ProgramCase) : Nat × Nat :=
              ((runResultM c.expr c.rootRows).runState EvalState.empty |>.2.aliasCells.length,
               (runCountedM c.expr c.rootRows).runState EvalState.empty |>.2.aliasCells.length)


            """);
        var manifest = new StringBuilder("corpus\tid\tlean\treason\n");
        var entries = new List<string>();
        var index = 0;
        foreach (var row in rows)
        {
            if (row.CellEvents + row.ViewCellEvents == 0)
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
            var quoted = LeanAstEncoder.QuoteString(row.Case.Id);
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
                  for (id, c) in AliasScopeIdentityDriver.cases do
                    let (plain, counted) := AliasScopeIdentityDriver.cells c
                    IO.println s!"{id}\t{plain}\t{counted}\t{AliasScopeIdentityDriver.obs c}"

                """);
        File.WriteAllText(path, text.ToString().ReplaceLineEndings("\n"));
        File.WriteAllText(manifestPath, manifest.ToString());
    }

    private static string Flatten(string text) => text.Replace('\t', ' ').Replace('\r', ' ').Replace('\n', ' ');
}
