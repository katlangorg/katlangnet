// Driver for the Q1 decision experiment. The reproduction script builds it against an instrumented copy.
using System.Reflection;
using System.Text;
using System.Text.Json;
using KatLang;
using Graph = KatLang.PropertyDependencyGraphBuilder;
using Route = KatLang.PropertyDependencyGraphBuilder.Q1Route;
using Mode = KatLang.CompletedProviderSummaries.Mode;

internal static partial class Driver
{
    private const string Host = "modules.example";
    private static string Url(string name) => $"https://{Host}/{name}.kat";
    private const string Tiny = "public V = 1\npublic W(x) = x * 2\n";
    private const string Tiny2 = "public Z = 4\npublic Q(x) = x - 1\npublic N = { public K = 1 }\n";
    private const string RowMod = "public X(x) = x * 3\npublic Y = 5\nX(2)\n";

    internal sealed record Prog(string Name, string Source, IReadOnlyDictionary<string, string> Library, bool InClass = true);

    internal sealed record Seen(string Outcome, string Materialized, string Exposure, int Downloads, int Published,
        SortedDictionary<string, long>[] Counters, (long Work, long Adapter, long Metadata, long Peak, long Storage)[] Ledgers,
        int Reaches, int Ambiguous, int Alternates, int EmptyShortcuts);

    private static SortedDictionary<string, long> Counters(FrontEndTraversalObservations observations)
    {
        var counters = new SortedDictionary<string, long>(StringComparer.Ordinal);
        foreach (var property in typeof(FrontEndTraversalObservations).GetProperties(BindingFlags.Public | BindingFlags.Instance))
        {
            if (property.GetIndexParameters().Length != 0) continue;
            if (property.PropertyType == typeof(long)) counters[property.Name] = (long)property.GetValue(observations)!;
            else if (property.PropertyType == typeof(int)) counters[property.Name] = (int)property.GetValue(observations)!;
        }

        return counters;
    }

    private static void Describe(object root, StringBuilder text, HashSet<object> seen, List<DeferredModuleRegion> regions)
    {
        var pending = new Stack<object>();
        pending.Push(root);
        while (pending.TryPop(out var node))
        {
            if (!seen.Add(node)) continue;
            if (node is Algorithm algorithm)
            {
                if (algorithm.DeferredRegion is { } region) regions.Add(region);
                if (algorithm is Algorithm.User or Algorithm.Alias)
                {
                    foreach (var property in algorithm.Properties)
                    {
                        text.Append(property.Name).Append(':').Append(property.Exposure).Append(':').Append(property.IsPublic)
                            .Append(':').AppendJoin(',', property.RequiredAncestorParameters);
                        if (property.CaptureRequirements is { } captures)
                            text.Append(':').AppendJoin(',', captures.Select(static capture => capture.ToString()));
                        text.Append(';');
                    }
                }

                text.Append('|');
            }

            for (var index = 0; AstStructuralPreflight.TryGetChild(node, index, out var child); index++) pending.Push(child);
        }
    }

    internal static List<List<string>>? Frames;

    internal static async Task<Seen> Run(Prog program, Route route, Mode mode, bool oracles, Graph.Q1MemoMode memo = Graph.Q1MemoMode.Production)
    {
        Graph.Q1Reset();
        Graph.Q1Mode = route;
        Graph.Q1Memo = memo;
        Graph.Q1Oracles = oracles;
        Graph.Q1LivePurity = oracles;
        Graph.Q1Case = $"{program.Name}|{route}|{mode}";
        Graph.Q1CaseInClass = program.InClass;
        var downloads = 0;
        var options = new RunOptions
        {
            AllowedHosts = [Host],
            DownloadCode = (url, _) =>
            {
                downloads++;
                var name = url[$"https://{Host}/".Length..^".kat".Length];
                return program.Library.TryGetValue(name, out var source) ? ValueTask.FromResult(source) : throw new InvalidOperationException($"404: {url}");
            },
        };
        FrontEndResult compiled;
        try { compiled = await FrontEndPipeline.ProcessAsync(program.Source, options, comparisonObservations: null, traversalObservations: null); }
        catch (Exception error) { return new($"parse threw {error.GetType().Name}: {error.Message}", "", "", downloads, 0, [], [], 0, 0, 0, 0); }
        if (compiled.Diagnostics.Count > 0)
            return new("parse: " + string.Join(" | ", compiled.Diagnostics.Select(static d => $"{d.Code} {d.Message}")), "", "", downloads, 0, [], [], 0, 0, 0, 0);
        var root = compiled.ElaboratedRoot;
        var top = new List<DeferredModuleRegion>();
        Describe(root, new StringBuilder(), new HashSet<object>(ReferenceEqualityComparer.Instance), top);
        if (top.Count == 0) return new("no deferred region", "", "", downloads, 0, [], [], 0, 0, 0, 0);
        var counters = new List<SortedDictionary<string, long>>();
        var ledgers = new List<(long, long, long, long, long)>();
        var materialized = new StringBuilder();
        string outcome;
        var saved = CompletedProviderSummaries.ModeForTesting.Value;
        CompletedProviderSummaries.ModeForTesting.Value = mode;
        try
        {
            foreach (var region in top.Concat(top).Where((region, index) => index < top.Count || !region.IsMaterialized).ToArray())
            {
                if (region.IsMaterialized) continue;
                var observations = new FrontEndTraversalObservations();
                if (Frames is { } frames)
                {
                    var selection = new List<string>();
                    frames.Add(selection);
                    observations.RequiredAncestorSettlementObserver = subject => selection.Add(Graph.Q1Describe(subject));
                }
                region.Loader.TraversalObservations = observations;
                var before = Graph.Q1Ledgers.Count;
                try
                {
                    var body = await region.MaterializeAsync(CancellationToken.None);
                    materialized.Append(body.IsOk ? "ok;" : body.Error is EvalError.ModuleRegionMaterializationFailed failed
                        ? "refused " + string.Join(" | ", failed.Diagnostics.Select(static d => $"{d.Code} {d.Message} {d.Span}")) + ";"
                        : "error " + body.Error + ";");
                }
                catch (Exception error) { materialized.Append($"threw {error.GetType().Name}: {error.Message};"); }
                counters.Add(Counters(observations));
                for (var index = before; index < Graph.Q1Ledgers.Count; index++)
                {
                    var ledger = Graph.Q1Ledgers[index];
                    if (ledger.Deferred) ledgers.Add((ledger.Work, ledger.Adapter, ledger.Metadata, ledger.Peak, ledger.Storage));
                }
            }

            top[0].Loader.TraversalObservations = null;
            try
            {
                var flat = await Evaluator.RunFlatAsync(new Expr.AlgorithmExpr(root), null, CancellationToken.None);
                outcome = flat.IsOk ? "values " + string.Join(' ', flat.Value) : "error " + flat.Error;
            }
            catch (Exception error) { outcome = $"run threw {error.GetType().Name}: {error.Message}"; }
        }
        finally { CompletedProviderSummaries.ModeForTesting.Value = saved; }

        var exposure = new StringBuilder();
        var seen = new HashSet<object>(ReferenceEqualityComparer.Instance);
        var visited = new HashSet<DeferredModuleRegion>(ReferenceEqualityComparer.Instance);
        var queue = new Queue<DeferredModuleRegion>(top);
        while (queue.TryDequeue(out var region))
        {
            if (!visited.Add(region)) continue;
            if (!region.TryGetMaterialized(out var body)) { exposure.Append("<not materialized>#"); continue; }
            var nested = new List<DeferredModuleRegion>();
            Describe(body, exposure, seen, nested);
            exposure.Append('#');
            foreach (var inner in nested) queue.Enqueue(inner);
        }

        return new(outcome, materialized.ToString(), exposure.ToString(), downloads, top[0].Loader.ModuleUnits.CompletedProviders.Count,
            [.. counters], [.. ledgers], Graph.Q1Reaches, Graph.Q1AmbiguousChildren, Graph.Q1AlternateDeclarations, Graph.Q1EmptyShortcuts);
    }

    // ── The corpus ──────────────────────────────────────────────────────────

    private sealed record Module(string Id, string Text, string[] Reads, bool NeedsOpen = false, bool HasT2 = false, IReadOnlyDictionary<string, string>? More = null);

    private static readonly string LoadT2 = $"T2 = load('{Url("tiny2")}')\n";

    private static IEnumerable<Module> Modules()
    {
        yield return new("plain", "Helper(x) = x * 2\npublic F0(x) = Helper(x) + 0\npublic F1(x) = Helper(Helper(x))\npublic F2(x) = x\n", ["L.F0(n)", "L.F1(n)", "L.F2(n)"]);
        yield return new("bound", LoadT2 + "public FB(x) = {\n    Hold = x + 1\n    T2.Q(x) + Hold\n}\npublic F0(x) = FB(x) + 1\n", ["L.FB(n)", "L.F0(n)"], HasT2: true);
        yield return new("nestedcap", LoadT2 + "public FB(x) = {\n    Hold = x + 1\n    Inner = {\n        public Y = Hold + 1\n    }\n    Inner.Y + T2.Q(x)\n}\npublic F0(x) = FB(x) * 2\n",
            ["L.FB(n)", "L.F0(n)"], HasT2: true);
        yield return new("ownedpath", LoadT2 + "public FB(x) = {\n    Hold = x + T2.Q(x)\n    Inner = {\n        public Y = Hold + T2.Z\n        public W = Y + x\n    }\n    Inner.W + Inner.Y\n}\n",
            ["L.FB(n)"], HasT2: true);
        yield return new("opened", "public F0(x) = Z + x\npublic F1(x) = Q(x) + Z\n", ["L.F0(n)", "L.F1(n)"], NeedsOpen: true);
        yield return new("family", "public P(0) = 10\npublic P(x) = x + 1\npublic F0(x) = P(x) + P(0)\n", ["L.P(n)", "L.F0(n)"]);
        yield return new("alias", "public F0(x) = x + 5\npublic F1 = F0\npublic A = F1\npublic F2(x) = A(x) + 1\n", ["L.F1(n)", "L.A(n)", "L.F2(n)"]);
        yield return new("decon", "a, b = 3, 4\npublic F0(x) = x + a\npublic F1(x) = a + b + x\n", ["L.F0(n)", "L.F1(n)"]);
        yield return new("lifted", "public F0 = q + 1\npublic F1(x) = F0(x) + 1\n", ["L.F0(n)", "L.F1(n)"]);
        yield return new("blockparam", "public F0(x) = {\n    T = {\n        public U(z) = z + x\n    }\n    T.U(1)\n}\npublic F1(x) = F0(x) + F0(x + 1)\n", ["L.F0(n)", "L.F1(n)"]);
        yield return new("placeholder", $"public F0(x) = x + 1\npublic P(0) = 0\npublic P(m) = {{\n    open '{Url("tiny2")}'\n    Z + m\n}}\npublic F1(x) = P(x) + 1\n",
            ["L.F0(n)", "L.F1(n)", "L.P(n)"]);
        yield return new("nestedrowmod", $"T3 = load('{Url("rowmod")}')\npublic F0(x) = T3.X(x) + 1\npublic F1(x) = T3.Y + x\n", ["L.F0(n)", "L.F1(n)"],
            More: new Dictionary<string, string> { ["rowmod"] = RowMod });
        yield return new("mutual", "public F0(x) = if(x <= 0, 0, F1(x - 1))\npublic F1(x) = if(x <= 0, 1, F0(x - 1))\npublic F2(x) = F0(x) + F1(x)\n", ["L.F0(n)", "L.F1(n)", "L.F2(n)"]);
        yield return new("inlineopen", "public F0(x) = {\n    open { public W2 = 5 }\n    W2 + x\n}\npublic F1(x) = F0(x) + 1\n", ["L.F0(n)", "L.F1(n)"]);
        yield return new("deep", "public A(a) = {\n    B(b) = {\n        C(c) = a + b + c\n        C(1)\n    }\n    B(2)\n}\npublic F0(x) = A(x) + A(1)\n", ["L.A(n)", "L.F0(n)"]);
        yield return new("shadow", "public F0(n) = {\n    Hold = n + 1\n    Hold * 2\n}\npublic F1(n) = {\n    Inner = {\n        public Y = n + 1\n    }\n    Inner.Y\n}\n", ["L.F0(n)", "L.F1(n)"]);
        yield return new("twolevel", "public Lib2 = {\n    public D(x) = x + 7\n    Hidden = 3\n    public E(x) = D(x) + Hidden\n}\npublic F0(x) = Lib2.E(x)\n",
            ["L.Lib2.D(n)", "L.Lib2.E(n)", "L.F0(n)"]);
        yield return new("holdsmod", $"public T2 = load('{Url("tiny2")}')\npublic F0(x) = T2.Q(x) + T2.Z\n", ["L.T2.Q(n)", "L.F0(n)"], HasT2: true);
        yield return new("reference", "Inner = {\n    public Deep(x) = x + 7\n}\npublic R = Inner.Deep\npublic F0(x) = R(x) + 1\n", ["L.R(n)", "L.F0(n)"]);
        yield return new("memberopen", $"public F0(x) = {{\n    open '{Url("tiny2")}'\n    Z + x\n}}\npublic F1(x) = F0(x) + 1\n", ["L.F0(n)", "L.F1(n)"]);
        yield return new("capturedpath", LoadT2 + "public FB(x) = {\n    Mid(y) = {\n        Leaf = x + y + T2.Q(y)\n        Leaf + 1\n    }\n    Mid(x) + Mid(1)\n}\n", ["L.FB(n)"], HasT2: true);
        yield return new("minimal", "public FB(x) = {\n    Inner = {\n        public Y = x\n    }\n    Inner.Y\n}\n", ["L.FB(n)"]);
        yield return new("nestedliteral", $"T4 = load('{Url("litmod")}')\npublic F0(x) = T4.FB(x) + 1\npublic F1(x) = F0(x) + T4.FB(1)\n", ["L.F0(n)", "L.F1(n)"],
            More: new Dictionary<string, string> { ["litmod"] = "public FB(x) = {\n    Inner = {\n        public Y = x\n    }\n    Inner.Y\n}\n7\n" });
        yield return new("wide", string.Concat(Enumerable.Range(0, 30).Select(static i => $"public F{i}(x) = Helper(x) + {i}\n")) + "Helper(x) = x * 2\n", ["L.F0(n)", "L.F7(n)", "L.F29(n)"]);
    }

    private static IEnumerable<(string Id, Func<Module, string?> Text, bool InClass)> Roots()
    {
        yield return ("none", static m => m.NeedsOpen ? null : m.Text, true);
        yield return ("literal", static m => m.NeedsOpen ? null : m.Text + "7\n", true);
        yield return ("open", static m => $"open '{Url("tiny2")}'\n" + m.Text, true);
        yield return ("open+literal", static m => $"open '{Url("tiny2")}'\n" + m.Text + "7\n", true);
        yield return ("bool", static m => m.NeedsOpen ? null : m.Text + "true\n", true);
        yield return ("string", static m => m.NeedsOpen ? null : m.Text + "'s'\n", true);
        yield return ("dotted-open", static m => m.HasT2 && !m.Text.StartsWith("public T2", StringComparison.Ordinal) ? "open T2.N\n" + m.Text : null, true);
        yield return ("dotted-open+literal", static m => m.HasT2 && !m.Text.StartsWith("public T2", StringComparison.Ordinal) ? "open T2.N\n" + m.Text + "7\n" : null, true);
        // Outside the established class: a general output row.
        yield return ("row", static m => m.NeedsOpen ? null : m.Text + m.Reads[0].Replace("L.", "", StringComparison.Ordinal).Replace("(n)", "(3)", StringComparison.Ordinal) + "\n", false);
        yield return ("open+row", static m => $"open '{Url("tiny2")}'\n" + m.Text + "Z + " + m.Reads[0].Replace("L.", "", StringComparison.Ordinal).Replace("(n)", "(3)", StringComparison.Ordinal) + "\n", false);
    }

    private const int Branches = 4;

    private static string Families(Func<int, string> body, string parameter = "n", string root = "")
        => root + string.Concat(Enumerable.Range(0, Branches).Select(index =>
                $"G{index}(0) = 0\nG{index}({parameter}) = {{\n{body(index)}}}\n"))
            + string.Concat(Enumerable.Range(0, Branches).Select(static index => $"G{index}(1)\n"));

    private static IEnumerable<(string Id, Func<Module, string?> Source)> Holders()
    {
        var lib = Url("lib");
        var tiny = Url("tiny");
        string Read(Module m, int index, string holder = "L") => m.Reads[index % m.Reads.Length].Replace("L.", holder + ".", StringComparison.Ordinal);
        yield return ("property", m => Families(i => $"    open '{tiny}'\n    L = load('{lib}')\n    W(n) + {Read(m, i)}\n"));
        yield return ("twice", m => Families(i => $"    open '{tiny}'\n    L = load('{lib}')\n    M = load('{lib}')\n    {Read(m, i)} + {Read(m, i + 1, "M")}\n"));
        yield return ("inline-open", m => Families(i => $"    open '{tiny}', {{ public L = load('{lib}') }}\n    V + {Read(m, i)}\n"));
        yield return ("branch-opens", m => m.Reads.Any(static read => read.Count(static c => c == '.') > 1) ? null
            : Families(i => $"    open '{tiny}', '{lib}'\n    V + {m.Reads[i % m.Reads.Length].Replace("L.", "", StringComparison.Ordinal)}\n"));
        yield return ("nested-holder", m => Families(i => $"    open '{tiny}'\n    B = {{\n        public L = load('{lib}')\n    }}\n    W(n) + {Read(m, i, "B.L")}\n"));
        yield return ("lazy-second-read", m => Families(i => $"    open '{tiny}'\n    L = load('{lib}')\n    Unused = {Read(m, i + 1)}\n    W(n) + {Read(m, i)}\n"));
        yield return ("root-also", m => Families(i => $"    open '{tiny}'\n    L = load('{lib}')\n    {Read(m, i)} + {Read(m, i + 1, "Lib")}\n", root: $"Lib = load('{lib}')\n"));
        yield return ("held-only", m => Families(i => $"    open '{tiny}'\n    L = load('{lib}')\n    W(n)\n"));
        yield return ("parameter-x", m => Families(i => $"    open '{tiny}'\n    L = load('{lib}')\n    W(x) + {Read(m, i).Replace("(n)", "(x)", StringComparison.Ordinal)}\n", parameter: "x"));
        yield return ("nested-deferred", m => Families(i => $"    open '{tiny}'\n    H(0) = 1\n    H(m) = {{\n        L2 = load('{lib}')\n        {Read(m, i + 1, "L2").Replace("(n)", "(m)", StringComparison.Ordinal)}\n    }}\n"
            + $"    L = load('{lib}')\n    {Read(m, i)} + H(n)\n"));
        yield return ("refused-and-published", m => $"G(y) = {{\n  F(0) = 0\n  F(n) = {{ open '{Url("needs")}'\n    L = load('{lib}')\n    X + {Read(m, 0)}\n }}\n  R = F(1)\n  R\n}}\n"
            + $"Good(0) = 0\nGood(n) = {{\n    L = load('{lib}')\n    {Read(m, 0)}\n}}\n"
            + $"Other(0) = 0\nOther(n) = {{\n    L = load('{lib}')\n    Unused = {Read(m, 1)}\n    {Read(m, 0)}\n}}\n"
            + "Good(1)\nOther(1)\n");
        yield return ("all-members", m => Families(i => $"    open '{tiny}'\n    L = load('{lib}')\n    " + string.Join(" + ", m.Reads.Select(read => read)) + "\n"));
    }

    internal static IEnumerable<Prog> Corpus()
    {
        foreach (var module in Modules())
        foreach (var (rootId, rootText, inClass) in Roots())
        {
            if (rootText(module) is not { } lib) continue;
            foreach (var (holderId, source) in Holders())
            {
                if (source(module) is not { } text) continue;
                var library = new Dictionary<string, string>(StringComparer.Ordinal) { ["tiny"] = Tiny, ["tiny2"] = Tiny2, ["lib"] = lib, ["needs"] = "public X = y * 10\n" };
                foreach (var (name, more) in module.More ?? new Dictionary<string, string>()) library[name] = more;
                yield return new($"{module.Id}/{rootId}/{holderId}", text, library, inClass);
            }
        }
    }

    /// <summary>Hand-reduced witnesses, by exact name (the <c>detail</c> command).</summary>
    internal static IEnumerable<Prog> Extra()
    {
        var lib = Url("lib");
        Prog Witness(string name, string module, string branch)
            => new(name, Families(i => branch), new Dictionary<string, string>(StringComparer.Ordinal) { ["tiny"] = Tiny, ["tiny2"] = Tiny2, ["lib"] = module });
        foreach (var (rootId, row) in new[] { ("none", ""), ("literal", "7\n"), ("row", "FB(3)\n") })
        {
            yield return Witness($"w1/{rootId}", "public FB(x) = {\n    Hold = x + 1\n    Inner = {\n        public Y = Hold\n    }\n    Inner.Y\n}\n" + row,
                $"    L = load('{lib}')\n    Unused = L.FB(n)\n    L.FB(n)\n");
            yield return Witness($"w2/{rootId}", "public FB(x) = {\n    Hold = x + 1\n    Inner = {\n        public Y = Hold\n    }\n    Inner.Y\n}\n" + row,
                $"    L = load('{lib}')\n    L.FB(n)\n");
            yield return Witness($"w3/{rootId}", "public FB(x) = {\n    Inner = {\n        public Y = x\n    }\n    Inner.Y\n}\n" + row,
                $"    L = load('{lib}')\n    Unused = L.FB(n)\n    L.FB(n)\n");
        }
    }

    internal static IEnumerable<Prog> Conformance(string directory)
    {
        var tiny = Url("tiny");
        var lib = Url("lib");
        foreach (var file in Directory.EnumerateFiles(directory, "*.json").Order(StringComparer.Ordinal))
        {
            using var document = JsonDocument.Parse(File.ReadAllText(file));
            foreach (var item in document.RootElement.EnumerateArray())
            {
                if (!item.TryGetProperty("source", out var sourceElement) || sourceElement.GetString() is not { } source) continue;
                if (item.TryGetProperty("outcome", out var outcome) && outcome.GetString() != "Evaluates") continue;
                var id = item.GetProperty("id").GetString();
                var indented = string.Join('\n', source.Split('\n').Select(static line => "    " + line));
                var library = new Dictionary<string, string>(StringComparer.Ordinal) { ["tiny"] = Tiny, ["tiny2"] = Tiny2 };
                // In the class: the whole program is one member block of a module with a literal row.
                yield return new($"conformance/{Path.GetFileNameWithoutExtension(file)}/{id}/wrapped",
                    Families(i => $"    open '{tiny}'\n    L = load('{lib}')\n    Unused = L.Body\n    W(n)\n"),
                    new Dictionary<string, string>(library) { ["lib"] = "public Body = {\n" + indented + "\n}\n7\n" });
                // Outside the class: the program itself is the module, with its own output rows.
                yield return new($"conformance/{Path.GetFileNameWithoutExtension(file)}/{id}/as-module",
                    Families(i => $"    open '{tiny}'\n    L = load('{lib}')\n    W(n)\n"),
                    new Dictionary<string, string>(library) { ["lib"] = source + "\n" }, InClass: false);
            }
        }
    }

    // ── Comparison ──────────────────────────────────────────────────────────

    private static readonly SortedDictionary<string, int> CounterDifferences = new(StringComparer.Ordinal);
    private static readonly SortedDictionary<string, int> Tally = new(StringComparer.Ordinal);
    private static readonly List<string> Reports = [];

    private static void Count(string key, int amount = 1) => Tally[key] = Tally.GetValueOrDefault(key) + amount;

    private static void Report(string line)
    {
        if (Reports.Count < 300) Reports.Add(line);
    }

    private static bool Compare(string what, Prog program, Seen left, Seen right, bool countersToo)
    {
        var same = true;
        void Differs(string kind, string detail)
        {
            same = false;
            Count($"{what}: DIFFERENT {kind}");
            Report($"{what} [{program.Name}] {kind}: {detail}");
        }

        if (left.Outcome != right.Outcome) Differs("outcome", $"{left.Outcome} / {right.Outcome}");
        if (left.Materialized != right.Materialized) Differs("materialization", $"{left.Materialized} / {right.Materialized}");
        if (left.Exposure != right.Exposure) Differs("exposure metadata", $"\n   {left.Exposure}\n   {right.Exposure}");
        if (left.Downloads != right.Downloads) Differs("downloads", $"{left.Downloads} / {right.Downloads}");
        if (!left.Ledgers.SequenceEqual(right.Ledgers))
            Differs("static ledger", $"{string.Join(' ', left.Ledgers)} / {string.Join(' ', right.Ledgers)}");
        if (countersToo)
        {
            for (var index = 0; index < Math.Min(left.Counters.Length, right.Counters.Length); index++)
                foreach (var (name, value) in left.Counters[index])
                    if (right.Counters[index].GetValueOrDefault(name) != value)
                    {
                        var key = $"{what}: counter {name}";
                        CounterDifferences[key] = CounterDifferences.GetValueOrDefault(key) + 1;
                    }
        }

        Count($"{what}: {(same ? "same" : "DIFFERENT")}");
        return same;
    }

    private static async Task Sweep(IEnumerable<Prog> programs, bool verbose)
    {
        var total = 0;
        foreach (var program in programs)
        {
            total++;
            var existing = await Run(program, Route.Existing, Mode.Shared, oracles: false);
            if (!existing.Outcome.StartsWith("values ", StringComparison.Ordinal))
            {
                Count("skipped: " + (existing.Outcome.Length > 40 ? existing.Outcome[..40] : existing.Outcome));
                if (verbose || !program.Name.StartsWith("conformance", StringComparison.Ordinal)) Report($"SKIPPED [{program.Name}] {existing.Outcome}");
                continue;
            }

            Count(program.InClass ? "programs in the class" : "programs outside the class");
            if (existing.Reaches > 0) Count("programs whose operations registered a reach");
            if (existing.Ambiguous > 0) Count("programs with an ambiguous child declaration <- " + program.Name.Split('/')[0]);
            if (existing.Materialized.Contains("refused", StringComparison.Ordinal)) Count("programs with a refused selection");
            if (existing.Alternates > 0) Count("programs with an alternate child declaration");
            var again = await Run(program, Route.Existing, Mode.Shared, oracles: false);
            Compare("A/A control (existing twice)", program, existing, again, countersToo: true);
            var unshared = await Run(program, Route.Existing, Mode.Unshared, oracles: false);
            Compare("existing shared / reference unshared", program, unshared with { Ledgers = existing.Ledgers }, existing, countersToo: false);
            if (!unshared.Ledgers.SequenceEqual(existing.Ledgers)) Count("existing shared / reference unshared: ledger differs");
            var redirect = await Run(program, Route.Redirect, Mode.Shared, oracles: false);
            for (var index = 0; index < Math.Min(existing.Ledgers.Length, redirect.Ledgers.Length); index++)
            {
                var delta = redirect.Ledgers[index].Work - existing.Ledgers[index].Work;
                if (delta != 0) Count($"static work, redirect minus existing, per selection: {delta:+0;-0} <- {program.Name.Split('/')[0]}/{program.Name.Split('/')[2]}");
                if (redirect.Ledgers[index] with { Work = 0 } != existing.Ledgers[index] with { Work = 0 }) Count("a ledger field other than work differs (redirect / existing)");
            }

            for (var index = 0; index < Math.Min(existing.Ledgers.Length, unshared.Ledgers.Length); index++)
            {
                var delta = existing.Ledgers[index].Work - unshared.Ledgers[index].Work;
                if (delta != 0) Count($"static work, existing shared minus reference unshared, per selection: {delta:+0;-0} <- {program.Name}");
            }
            Compare("redirect (bounded class) / existing", program, existing, redirect, countersToo: true);
            Compare("redirect (bounded class) / reference unshared", program, unshared, redirect, countersToo: false);
            var speculative = await Run(program, Route.RedirectSpeculative, Mode.Shared, oracles: false);
            Compare("speculative redirect / existing", program, existing, speculative, countersToo: false);
            var ownerFree = await Run(program, Route.RedirectOwnerFree, Mode.Shared, oracles: false);
            Compare("owner-free speculative redirect / existing", program, existing, ownerFree, countersToo: false);
            Compare("owner-free speculative redirect / reference unshared", program, unshared, ownerFree, countersToo: false);
            Count("published entries, owner-free redirect", ownerFree.Published);
            var unbounded = await Run(program, Route.RedirectUnbounded, Mode.Shared, oracles: false);
            Compare(program.InClass ? "unbounded redirect, class programs / existing" : "unbounded redirect, programs OUTSIDE the class / existing",
                program, existing, unbounded, countersToo: false);
            var verifiedExisting = await Run(program, Route.Existing, Mode.Verified, oracles: false);
            var verifiedRedirect = await Run(program, Route.Redirect, Mode.Verified, oracles: false);
            Compare("verified redirect / verified existing", program, verifiedExisting, verifiedRedirect, countersToo: false);
            Compare("verified redirect / existing", program, existing with { Ledgers = verifiedRedirect.Ledgers }, verifiedRedirect, countersToo: false);
            var verifiedUnbounded = await Run(program, Route.RedirectUnbounded, Mode.Verified, oracles: false);
            Compare(program.InClass ? "verified unbounded, class programs / existing" : "verified unbounded, OUTSIDE the class / existing",
                program, existing with { Ledgers = verifiedUnbounded.Ledgers }, verifiedUnbounded, countersToo: false);
            Count("published entries, existing", existing.Published);
            Count("published entries, redirect", redirect.Published);
            Count("empty shortcuts, existing", existing.EmptyShortcuts);
            // The oracle pass: every eligible request compared against fresh walks, in both routes.
            var oracleExisting = await Run(program, Route.Existing, Mode.Shared, oracles: true);
            Compare("oracle pass perturbs nothing (existing)", program, existing, oracleExisting, countersToo: false);
            var oracleRedirect = await Run(program, Route.Redirect, Mode.Shared, oracles: true);
            Compare("oracle pass perturbs nothing (redirect)", program, redirect, oracleRedirect, countersToo: false);
            if (verbose)
                Console.WriteLine($"{program.Name}: {existing.Outcome}; published {existing.Published} -> {redirect.Published}; ledgers {string.Join(' ', existing.Ledgers.Select(static l => l.Work))}");
        }

        Console.WriteLine($"\n== {total} programs ==");
        foreach (var (key, value) in Tally) Console.WriteLine($"  {value,7}  {key}");
        Console.WriteLine("\n== counters that differ at some selection (number of selections) ==");
        foreach (var (key, value) in CounterDifferences) Console.WriteLine($"  {value,7}  {key}");
        Console.WriteLine("\n== probe census ==");
        foreach (var (key, value) in Graph.Q1Census) Console.WriteLine($"  {value,7}  {key}");
        Console.WriteLine("\n== attribution by module ==");
        foreach (var (key, value) in Graph.Q1ByModule) Console.WriteLine($"  {value,7}  {key}");
        Console.WriteLine($"\n== findings ({Graph.Q1Findings.Count} shown) ==");
        foreach (var finding in Graph.Q1Findings.Take(80)) Console.WriteLine("  " + finding);
        Console.WriteLine($"\n== notes ==");
        foreach (var note in Graph.Q1Notes.Take(60)) Console.WriteLine("  " + note);
        Console.WriteLine($"\n== reports ({Reports.Count}) ==");
        foreach (var report in Reports.Take(120)) Console.WriteLine("  " + report);
    }

    // ── The direct shortcut (follow-up of November 29, 2026) ────────────────

    private static readonly Route[] DirectRoutes = [Route.Direct, Route.DirectOwnHolder];

    /// <summary>
    /// Each program on today's route, on the reference without the share, and on the two direct routes: outcome,
    /// materialization results with their diagnostics, exposure metadata, downloads and every static ledger field.
    /// </summary>
    private static async Task DirectSweep(IEnumerable<Prog> programs, bool verbose)
    {
        var total = 0;
        foreach (var program in programs)
        {
            total++;
            var existing = await Run(program, Route.Existing, Mode.Shared, oracles: false);
            if (!existing.Outcome.StartsWith("values ", StringComparison.Ordinal))
            {
                Count("skipped: " + (existing.Outcome.Length > 40 ? existing.Outcome[..40] : existing.Outcome));
                continue;
            }

            Count(program.InClass ? "programs in the class" : "programs outside the class");
            if (existing.Materialized.Contains("refused", StringComparison.Ordinal)) Count("programs with a refused selection");
            var unshared = await Run(program, Route.Existing, Mode.Unshared, oracles: false);
            var parts = program.Name.Split('/');
            long Sum(Seen seen, string counter) => seen.Counters.Sum(counters => counters.GetValueOrDefault(counter));
            foreach (var route in DirectRoutes)
            {
                var direct = await Run(program, route, Mode.Shared, oracles: false);
                var verified = await Run(program, route, Mode.Verified, oracles: false);
                Compare($"{route} / existing", program, existing, direct, countersToo: true);
                Compare($"{route} / reference unshared", program, unshared, direct, countersToo: false);
                Compare($"{route} verified / {route}", program, direct, verified, countersToo: false);
                for (var index = 0; index < Math.Min(existing.Ledgers.Length, direct.Ledgers.Length); index++)
                {
                    var delta = direct.Ledgers[index].Work - existing.Ledgers[index].Work;
                    if (delta != 0)
                    {
                        Count($"static work, {route} minus existing, per selection: {delta:+0;-0} (all)");
                        Count($"static work, {route} minus existing, per selection: {delta:+0;-0} <- {parts[0]}/{(parts.Length > 2 ? parts[2] : "")}");
                    }

                    if (direct.Ledgers[index] with { Work = 0 } != existing.Ledgers[index] with { Work = 0 })
                        Count($"a ledger field other than work differs ({route} / existing)");
                }

                if (!existing.Ledgers.SequenceEqual(direct.Ledgers))
                    Count($"{route}: programs with a ledger difference, root {(parts.Length > 1 ? parts[1] : "")}");
                Count($"published entries, {route}", direct.Published);
                Count($"member evaluations, {route}", (int)Sum(direct, "SummaryMemberEvaluations"));
                Count($"kept, {route}", (int)Sum(direct, "CompletedProviderSummariesKept"));
                Count($"adoptions, {route}", (int)Sum(direct, "CompletedProviderSummaryAdoptions"));
                if (verbose)
                    Console.WriteLine($"{program.Name} [{route}]: work {string.Join(' ', existing.Ledgers.Select(static ledger => ledger.Work))} -> "
                        + $"{string.Join(' ', direct.Ledgers.Select(static ledger => ledger.Work))}; reference {string.Join(' ', unshared.Ledgers.Select(static ledger => ledger.Work))}");
            }

            Count("published entries, existing", existing.Published);
            Count("member evaluations, existing", (int)Sum(existing, "SummaryMemberEvaluations"));
            Count("kept, existing", (int)Sum(existing, "CompletedProviderSummariesKept"));
            Count("adoptions, existing", (int)Sum(existing, "CompletedProviderSummaryAdoptions"));
            for (var index = 0; index < Math.Min(existing.Ledgers.Length, unshared.Ledgers.Length); index++)
            {
                var delta = existing.Ledgers[index].Work - unshared.Ledgers[index].Work;
                if (delta != 0) Count($"static work, existing shared minus reference unshared, per selection: {delta:+0;-0} (all)");
            }
        }

        Console.WriteLine($"\n== {total} programs ==");
        foreach (var (key, value) in Tally) Console.WriteLine($"  {value,7}  {key}");
        Console.WriteLine("\n== counters that differ at some selection (number of selections) ==");
        foreach (var (key, value) in CounterDifferences) Console.WriteLine($"  {value,7}  {key}");
        Console.WriteLine("\n== probe census ==");
        foreach (var (key, value) in Graph.Q1Census) Console.WriteLine($"  {value,7}  {key}");
        Console.WriteLine($"\n== reports ({Reports.Count}) ==");
        foreach (var report in Reports.Take(200)) Console.WriteLine("  " + report);
    }

    /// <summary>
    /// The direct shortcut against today's route at two module widths, for a branch that only holds the module and for
    /// one that reads a member: the member evaluations, keeps and adoptions of every selection, and whether every
    /// counter of the last selection is the same at both widths. Returns the number of runs that differ from the
    /// reference without the share in outcome, exposure metadata, materialization, downloads or ledger.
    /// </summary>
    private static async Task<int> DirectWidths()
    {
        var lib = Url("lib");
        var tiny = Url("tiny");
        static string Members(int width)
            => "Helper(x) = x * 2\n" + string.Concat(Enumerable.Range(0, width).Select(static index => $"public F{index}(x) = Helper(x) + {index}\n"));
        var roots = new (string Id, Func<string, string> Text, bool InClass)[]
        {
            ("none", static members => members, true),
            ("open", static members => $"open '{Url("tiny2")}'\n" + members, true),
            ("dotted-open", static members => "open T2.N\n" + LoadT2 + members, true),
            ("literal", static members => members + "7\n", true),
            ("bool", static members => members + "true\n", true),
            ("string", static members => members + "'s'\n", true),
            ("empty", static members => members + "()\n", true),
            ("open+literal", static members => $"open '{Url("tiny2")}'\n" + members + "7\n", true),
            ("row", static members => members + "F0(3)\n", false),
        };
        var holders = new (string Id, Func<int, string> Body)[]
        {
            ("held-only", _ => $"    open '{tiny}'\n    L = load('{lib}')\n    W(n)\n"),
            ("member-read", index => $"    open '{tiny}'\n    L = load('{lib}')\n    W(n) + L.F{index}(n)\n"),
        };
        var differing = 0;
        foreach (var (rootId, rootText, inClass) in roots)
        foreach (var (holderId, body) in holders)
        {
            Console.WriteLine($"== {rootId} / {holderId}");
            var last = new Dictionary<(Route Route, int Width), SortedDictionary<string, long>>();
            foreach (var width in new[] { 24, 240 })
            {
                var program = new Prog($"widths/{rootId}/{holderId}/{width}", Families(body),
                    new Dictionary<string, string>(StringComparer.Ordinal) { ["tiny"] = Tiny, ["tiny2"] = Tiny2, ["lib"] = rootText(Members(width)) }, inClass);
                var unshared = await Run(program, Route.Existing, Mode.Unshared, oracles: false);
                foreach (var route in new[] { Route.Existing, Route.DirectOwnHolder })
                {
                    var seen = await Run(program, route, Mode.Shared, oracles: false);
                    last[(route, width)] = seen.Counters[^1];
                    string Per(string counter) => string.Join('/', seen.Counters.Select(counters => counters.GetValueOrDefault(counter)));
                    Console.WriteLine($"   {route,-15} width {width,3}: evaluations {Per("SummaryMemberEvaluations")}; kept {Per("CompletedProviderSummariesKept")}; "
                        + $"adopted {Per("CompletedProviderSummaryAdoptions")}; published {seen.Published}; "
                        + $"work {string.Join('/', seen.Ledgers.Select(static ledger => ledger.Work))}; {seen.Outcome}");
                    if (seen.Outcome == unshared.Outcome && seen.Exposure == unshared.Exposure && seen.Materialized == unshared.Materialized
                        && seen.Downloads == unshared.Downloads && seen.Ledgers.SequenceEqual(unshared.Ledgers)) continue;
                    differing++;
                    Console.WriteLine("      DIFFERS from the reference without the share");
                }
            }

            foreach (var route in new[] { Route.Existing, Route.DirectOwnHolder })
                Console.WriteLine($"   {route,-15} last selection, every counter the same at both widths: {last[(route, 24)].SequenceEqual(last[(route, 240)])}");
        }

        return differing;
    }

    private static async Task<int> Main(string[] args)
    {
        var command = args.Length > 0 ? args[0] : "core";
        // The limits experiment (Limits.cs), the view-specific memo experiment (Views.cs) and the retention
        // measurement (Retention.cs) have their own commands and their own exit codes.
        if (args.Length > 0 && await LimitCommand(args) is { } limited) return limited;
        if (args.Length > 0 && await ViewCommand(args) is { } viewed) return viewed;
        if (args.Length > 0 && await RetentionCommand(args) is { } retained) return retained;
        switch (command)
        {
            case "core":
                await Sweep(Corpus().Where(program => args.Length < 2 || program.Name.Contains(args[1], StringComparison.Ordinal)), verbose: args.Length > 1);
                break;
            case "conformance":
                await Sweep(Conformance(args[1]).Where(program => args.Length < 3 || program.Name.Contains(args[2], StringComparison.Ordinal)), verbose: false);
                break;
            case "direct":
                await DirectSweep(Corpus().Concat(Extra()).Where(program => args.Length < 2 || program.Name.Contains(args[1], StringComparison.Ordinal)), verbose: args.Length > 1);
                break;
            case "direct-conformance":
                await DirectSweep(Conformance(args[1]).Where(program => args.Length < 3 || program.Name.Contains(args[2], StringComparison.Ordinal)), verbose: false);
                break;
            case "direct-controls":
            {
                // Use the two shapes absent from the reduced owner-sensitive witness in the main sweep.
                var witness = Extra().Single(program => program.Name == "w3/none");
                var members = witness.Library["lib"];
                Prog WithRoot(string name, string module) => witness with
                {
                    Name = name,
                    Library = new Dictionary<string, string>(witness.Library) { ["lib"] = module },
                };
                Graph.CheckDirectKeepWindow = true;
                await DirectSweep([WithRoot("w3/empty-sequence", members + "()\n"),
                    WithRoot("w3/dotted-open", "open T2.N\n" + LoadT2 + members)], verbose: true);
                break;
            }
            case "direct-widths":
                return await DirectWidths();
            case "detail":
            {
                // Settlement frames and counters of one program, selection by selection, in two routes.
                var program = LimitProgram(args[1]);
                var routes = args.Length > 2 ? args[2..].Select(Enum.Parse<Route>).ToArray() : [Route.Existing, Route.Redirect];
                var modes = new[] { Mode.Shared, Mode.Unshared };
                Console.WriteLine($"--- {program.Name}\n{program.Source}\n--- lib\n{program.Library["lib"]}");
                var runs = new List<(string Label, Seen Seen, List<List<string>> Frames)>();
                foreach (var mode in modes)
                foreach (var route in routes)
                {
                    if (mode == Mode.Unshared && route != Route.Existing) continue;
                    Frames = [];
                    var seen = await Run(program, route, mode, oracles: true);
                    runs.Add(($"{route}/{mode}", seen, Frames));
                    Frames = null;
                }

                foreach (var (label, seen, frames) in runs)
                {
                    Console.WriteLine($"\n== {label}: {seen.Outcome}; {seen.Materialized}; published {seen.Published}; shortcuts {seen.EmptyShortcuts}");
                    Console.WriteLine($"   exposure {seen.Exposure}");
                    for (var index = 0; index < seen.Counters.Length; index++)
                        Console.WriteLine($"   selection {index}: ledger {(index < seen.Ledgers.Length ? seen.Ledgers[index].ToString() : "-")}; frames {frames[index].Count}; "
                            + string.Join(", ", seen.Counters[index].Where(static c => c.Value != 0 && (c.Key.StartsWith("Settlement", StringComparison.Ordinal) || c.Key.StartsWith("RequiredAncestor", StringComparison.Ordinal)
                                || c.Key is "SummaryMemberEvaluations" or "CompletedProviderSummariesKept" or "CompletedProviderSummaryAdoptions")).Select(static c => $"{c.Key}={c.Value}")));
                }

                var (first, second) = (runs[0], runs[1]);
                for (var index = 0; index < first.Frames.Count; index++)
                {
                    if (first.Frames[index].SequenceEqual(second.Frames[index])) continue;
                    Console.WriteLine($"\n== frames of selection {index}: {first.Label} ({first.Frames[index].Count}) / {second.Label} ({second.Frames[index].Count})");
                    Console.WriteLine("   " + first.Label);
                    foreach (var frame in first.Frames[index]) Console.WriteLine("      " + frame);
                    Console.WriteLine("   " + second.Label);
                    foreach (var frame in second.Frames[index]) Console.WriteLine("      " + frame);
                }

                Console.WriteLine("\n== probe census ==");
                foreach (var (key, value) in Graph.Q1Census) Console.WriteLine($"  {value,7}  {key}");
                foreach (var finding in Graph.Q1Findings.Take(30)) Console.WriteLine("  FINDING " + finding);
                break;
            }
            case "list":
                foreach (var program in Corpus().Where(program => args.Length < 2 || program.Name.Contains(args[1], StringComparison.Ordinal)))
                    Console.WriteLine($"--- {program.Name}\n{program.Source}\n--- lib\n{program.Library["lib"]}");
                break;
            default:
                Console.Error.WriteLine("usage: core [filter] | conformance <features directory> [filter] | detail <program> [routes] | list [filter]"
                    + " | direct [filter] | direct-conformance <features directory> [filter] | direct-widths"
                    + " | limits-scan [filter] | limits-corpus [filter] | limits-files <directory> [filter] | limits-boundary <program> [materialization]"
                    + " | limits-host <program> | limits-cancel <program> [materialization] | limits-list [filter]");
                return 2;
        }

        return Graph.Q1Findings.Count == 0 ? 0 : 1;
    }
}
