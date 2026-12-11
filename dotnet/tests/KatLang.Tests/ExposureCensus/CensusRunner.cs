using KatLang.Evaluation;

namespace KatLang.Tests.ExposureCensus;

/// <summary>One census finding: the check, its class, the case or family, the reader and a detail.</summary>
internal sealed record CensusGap(string Check, string Class, string Id, string Reader, string Detail)
{
    public string Line => $"{Check}\t{Class}\t{Id}\t{Reader}\t{Detail}";

    public static CensusGap? Parse(string line)
    {
        var parts = line.Split('\t');
        return parts.Length == 5 ? new CensusGap(parts[0], parts[1], parts[2], parts[3], parts[4]) : null;
    }
}

/// <summary>
/// A tree the model check evaluates in Lean: a real program (role <c>real</c>) or a host-built copy with
/// one requirement removed (role <c>copy-needed</c>, <c>copy-unneeded</c> or <c>copy-undetermined</c>,
/// after O's verdict), with the C# outcome Lean must reproduce (M4).
/// </summary>
internal sealed record CensusLeanItem(string Id, string CaseId, string CopyKey, string Role, Algorithm.User Tree, string CSharpOutcome);

internal sealed class CensusCaseResult
{
    public required CensusCase Case { get; init; }
    public string? Skipped { get; init; }
    public List<CensusGap> Gaps { get; } = [];

    /// <summary>
    /// The impossible-check class (see <see cref="CensusRunner.Run"/>): observations that are no gap. An exported
    /// reader's escaped read fails at a member whose check can never pass where the evaluator performs it.
    /// </summary>
    public List<CensusGap> Impossible { get; } = [];

    /// <summary>
    /// The UNKNOWN-REQUIRED-NAME arm of U2, evaluated apart from <see cref="Gaps"/> and from the ratchet (see
    /// <see cref="CensusRunner.Run"/>): an exported reader whose escaped read fails with <c>UnknownName</c> of a parameter
    /// an enclosing level binds, with its class against the existing verdicts.
    /// </summary>
    public List<CensusGap> UnknownName { get; } = [];

    /// <summary>Every published requirement no level of its declaring chain can supply (<c>path: name@depth</c>).</summary>
    public List<string> UnsuppliedRequirements { get; } = [];
    public List<CensusLeanItem> Lean { get; } = [];
    public Dictionary<string, string> Outcomes { get; } = new(StringComparer.Ordinal);

    /// <summary>
    /// The front end's refusal of each probe it refuses before running (owner decision 2026-12-09, Option B: a read
    /// through a statically known receiver whose access check can never pass where it is written), as
    /// <see cref="CensusRunner.Refusal"/> renders it; a probe the front end lets run is absent. The census still
    /// evaluates such a probe's tree, which is the one a clean parse would publish (<see cref="Outcomes"/>); check E
    /// requires every engine route to give exactly this refusal, and check S that an escaped read refused this way
    /// fails on its tree at a refused member.
    /// </summary>
    public Dictionary<string, string> Refusals { get; } = new(StringComparer.Ordinal);
    public Dictionary<string, string> Metadata { get; } = new(StringComparer.Ordinal);
    public bool InsideWorks { get; set; }

    /// <summary>A module cell's observed provider verdict (check P; <see cref="CensusGrid.ExpectedProviderVerdict"/>), else null.</summary>
    public string? ProviderVerdict { get; set; }
}

/// <summary>
/// Evaluates census cases: parses each probe program, evaluates it on every route, and applies the
/// under-charge check U and the over-charge check O (brief section 2), for a deconstruction cell or family case the twin
/// check T (a refusal inside the owner's own call is neither U nor O), for a callable <c>rt-alg</c> cell the
/// static-route check R, and for a module cell or carrier case the provider check P (its provider verdict and its provider
/// or ordinary alias twin). A case that loads modules is parsed through the asynchronous front end over a deterministic
/// in-memory server of its own sources, and its engine routes are the asynchronous ones. Engine disagreements are findings
/// of their own class. The model check (M) consumes <see cref="CensusCaseResult.Lean"/>, whose trees hold the loaded module
/// graph as parsed. U2's unknown-required-name arm is recorded apart (<see cref="CensusCaseResult.UnknownName"/>).
/// </summary>
internal static class CensusRunner
{
    private static readonly HostOperations AsyncRoute = HostOperations.Create(HostOperation.CreateAsync(
        "UnusedCensusRoute", static (_, _) => throw new InvalidOperationException("The census route marker must never run.")));

    public const string Inside5 = "F(5)";
    public const string Inside7 = "F(7)";
    public const string SameRun = "F(5), F(7)";

    public static string Render(EvalResult<Result> result)
    {
        if (!result.IsError) return "ok " + SemanticExplorerHarness.Neutral(result.Value);
        var inner = result.Error;
        while (inner is EvalError.WithContext context) inner = context.Inner;
        var category = SemanticExplorerHarness.ErrorCategory(result.Error);
        return inner switch
        {
            EvalError.LocalOnlyProperty local => $"err {category}:{local.PropertyName}",
            EvalError.UnknownName unknown => $"err {category}:{unknown.Name}",
            EvalError.UnknownProperty property => $"err {category}:{property.PropertyName}",
            _ => $"err {category}",
        };
    }

    internal static string RenderEngine(RunResult result) => result switch
    {
        RunResult.Success success => "ok " + SemanticExplorerHarness.Neutral(success.Value),
        RunResult.EvalFailure failure => string.Join(" | ", failure.Errors.Select(e => e.Source is { } source
            ? Render(EvalResult<Result>.Err(source)) : $"diagnostic {e.Code}")),
        RunResult.ParseFailure failure when failure.Errors.All(static e => e.Code == KatLangErrorCode.LocalOnlyProperty
            && e.Message.EndsWith(NeverPassingSuffix, StringComparison.Ordinal))
            => RenderRefusal(failure.Errors.Select(static e => e.Message)),
        _ => result.GetType().Name,
    };

    private const string NeverPassingSuffix = "can be active where this read is written.";

    /// <summary>
    /// The front end's refusal of never-passing reads among <paramref name="diagnostics"/> (Option B), rendered as the
    /// engines' <see cref="RenderEngine"/> renders the public <c>ParseFailure</c> it causes, or null when there is none.
    /// </summary>
    internal static string? Refusal(IEnumerable<Diagnostic> diagnostics)
    {
        var messages = diagnostics.Where(SourceProvenance.IsNeverPassingRead).Select(static d => d.Message).ToArray();
        return messages.Length == 0 ? null : RenderRefusal(messages);
    }

    private static string RenderRefusal(IEnumerable<string> messages)
        => "refused " + string.Join(",", messages.Select(static m => "localOnlyProperty:" + RefusedMember(m))
            .Distinct(StringComparer.Ordinal).Order(StringComparer.Ordinal));

    /// <summary>The member a never-passing read's message names: <c>Property 'A' on `F` is local-only …</c> gives <c>A</c>.</summary>
    internal static string RefusedMember(string message)
    {
        const string prefix = "Property '";
        if (!message.StartsWith(prefix, StringComparison.Ordinal))
            throw new InvalidDataException($"Not a never-passing read: {message}");
        return message[prefix.Length..message.IndexOf('\'', prefix.Length)];
    }

    /// <summary>The three evaluator routes over a tree; disagreement is reported, the sync outcome returned.</summary>
    public static async Task<(string Outcome, string? Disagreement)> EvaluateTree(Algorithm.User root)
    {
        var expression = new Expr.AlgorithmExpr(root);
        var sync = Render(Evaluator.Run(expression));
        var ordinary = Render(await Evaluator.RunAsync(expression));
        var forced = Render(await Evaluator.RunAsync(expression, AsyncRoute, null, null, default));
        return (sync, sync == ordinary && sync == forced ? null : $"sync={sync}; async={ordinary}; forced-async={forced}");
    }

    // The engines run the SOURCE: they give the tree's outcome, or for a probe the front end refuses before running
    // (Option B) exactly that refusal, which is then the expected outcome.
    private static async Task<string?> EngineDisagreement(CensusCase @case, string source, string expected)
    {
        if (@case.Modules is not null)
        {
            // Source loading is asynchronous only: the engine routes of a module case are RunAsync over a fresh server,
            // with synchronous and with asynchronous host operations.
            var loaded = RenderEngine(await KatLangEngine.RunAsync(source, ModuleServer(@case).Options()));
            var loadedForced = RenderEngine(await KatLangEngine.RunAsync(source, ModuleServer(@case).Options(AsyncRoute)));
            return loaded == expected && loadedForced == expected
                ? null
                : $"expected={expected}; RunAsync={loaded}; RunAsync(async)={loadedForced}";
        }
        var run = RenderEngine(KatLangEngine.Run(source));
        var ordinary = RenderEngine(await KatLangEngine.RunAsync(source));
        var forced = RenderEngine(await KatLangEngine.RunAsync(source, new RunOptions { HostOperations = AsyncRoute }));
        return run == expected && ordinary == expected && forced == expected
            ? null
            : $"expected={expected}; Run={run}; RunAsync={ordinary}; RunAsync(async)={forced}";
    }

    /// <summary>A fresh deterministic in-memory module server over exactly the case's sources (unknown URLs fail).</summary>
    internal static ModuleRouteAgreement.Modules ModuleServer(CensusCase @case)
        => new([.. (@case.Modules ?? throw new ArgumentException($"The case loads no modules: {@case.Id}", nameof(@case)))
            .Select(m => (m.Key, m.Value))]);

    /// <summary>
    /// The front end of one probe source: the synchronous parser, or for a case that loads modules the asynchronous front
    /// end over a fresh server of its sources. Returns the error codes, or null for a clean parse or one whose only
    /// errors are never-passing reads (owner decision 2026-12-09, Option B): the front end refuses such a probe before
    /// it runs, after every other pass and without changing its tree, so the census keeps it (see
    /// <see cref="CensusCaseResult.Refusals"/>).
    /// </summary>
    private static async Task<string?> Prescreen(CensusCase @case, string source)
    {
        var result = @case.Modules is null ? Parser.Parse(source) : await Parser.ParseAsync(source, ModuleServer(@case).Options());
        return result.Diagnostics.Any(static d => d.Severity == DiagnosticSeverity.Error && !SourceProvenance.IsNeverPassingRead(d))
            ? ErrorCodes(result)
            : null;
    }

    internal static string ErrorCodes(ParseResult result)
        => string.Join(",", result.Diagnostics.Where(d => d.Severity == DiagnosticSeverity.Error)
            .Select(d => d.Code.ToString()).Distinct().Order(StringComparer.Ordinal));

    /// <summary>
    /// The tree of one probe source through the repository's explicit assertion boundary for a front end that is clean
    /// except for never-passing reads (<see cref="SourceProvenance.ParseAllowingNeverPassingReads"/>, or its asynchronous
    /// form over a fresh module server), with the URLs that server was asked for (empty for a case that loads nothing),
    /// the front end's refusal (<see cref="Refusal"/>, null when it lets the probe run) and the members it refuses at
    /// the probe's last line, the row the probe adds to the case's body.
    /// </summary>
    internal static async Task<(Algorithm.User Root, IReadOnlyList<string> Fetched, string? Refusal, IReadOnlyList<string> RowRefusals)> ParseProbe(
        CensusCase @case, string source)
    {
        var row = source.Count(static c => c == '\n');
        if (@case.Modules is null)
        {
            var parsed = SourceProvenance.ParseAllowingNeverPassingReads(source);
            return (parsed.Root, [], Refusal(parsed.Diagnostics), RowRefusals(parsed.Diagnostics, row));
        }
        var server = ModuleServer(@case);
        var loaded = await SourceProvenance.ParseAllowingNeverPassingReadsAsync(source, server.Options());
        lock (server.Fetches)
            return (loaded.Root, server.Fetches.Keys.Order(StringComparer.Ordinal).ToArray(), Refusal(loaded.Diagnostics),
                RowRefusals(loaded.Diagnostics, row));
    }

    private static string[] RowRefusals(IReadOnlyList<Diagnostic> diagnostics, int row)
        => [.. diagnostics.Where(d => SourceProvenance.IsNeverPassingRead(d) && d.Span?.Start.Line == row)
            .Select(static d => RefusedMember(d.Message)).Distinct(StringComparer.Ordinal).Order(StringComparer.Ordinal)];

    /// <summary>
    /// The distinct loaded-module identities of a tree: every module root (<c>IsModuleRoot</c>) reachable through
    /// properties, opens, rows and expressions, counted by its declaration (Q-32 I-U: one canonical URL is one module).
    /// </summary>
    internal static int ModuleIdentities(Algorithm root)
    {
        var modules = new HashSet<object>(ReferenceEqualityComparer.Instance);
        var seen = new HashSet<object>(ReferenceEqualityComparer.Instance);
        var pending = new Stack<object>();
        pending.Push(root);
        while (pending.TryPop(out var node))
        {
            if (!seen.Add(node)) continue;
            if (node is Algorithm { IsModuleRoot: true } module)
                modules.Add(module.Declaration ?? throw new InvalidDataException("A loaded module has no declaration identity."));
            for (var i = 0; AstStructuralPreflight.TryGetChild(node, i, out var child); i++) pending.Push(child);
        }
        return modules.Count;
    }

    internal static Property? Find(Algorithm root, IReadOnlyList<string> path)
    {
        Algorithm current = root;
        Property? found = null;
        foreach (var name in path)
        {
            IReadOnlyList<Property> properties = current switch
            {
                Algorithm.User user => user.Properties,
                Algorithm.Alias alias => alias.Properties,
                _ => [],
            };
            found = properties.FirstOrDefault(p => p.Name == name);
            if (found is null) return null;
            current = found.Value;
        }
        return found;
    }

    /// <summary>
    /// Every declaration named <paramref name="name"/> at or below <paramref name="start"/>, those of algorithms written
    /// inside expressions included (a block in a row or in a hoisted deconstruction source), in a fixed order.
    /// <see cref="Find"/> reads declared paths only; a written block's members have none.
    /// </summary>
    internal static List<Property> DeclarationsNamed(Algorithm start, string name)
    {
        var found = new List<Property>();
        var seen = new HashSet<object>(ReferenceEqualityComparer.Instance);
        var pending = new Stack<object>();
        pending.Push(start);
        while (pending.TryPop(out var node))
        {
            if (!seen.Add(node)) continue;
            switch (node)
            {
                case Algorithm.Conditional conditional:
                    foreach (var open in conditional.Opens) pending.Push(open);
                    foreach (var branch in conditional.Branches) pending.Push(branch.Body);
                    break;
                case Algorithm algorithm:
                    foreach (var property in algorithm.Properties)
                    {
                        if (property.Name == name) found.Add(property);
                        pending.Push(property.Value);
                    }
                    foreach (var open in algorithm.Opens) pending.Push(open);
                    foreach (var row in algorithm.Output) pending.Push(row);
                    break;
                default:
                    for (var i = 0; AstStructuralPreflight.TryGetChild(node, i, out var child); i++) pending.Push(child);
                    break;
            }
        }
        return found;
    }

    internal static Algorithm.User Replace(Algorithm.User root, IReadOnlyList<string> path, Func<Property, Property> change)
        => (Algorithm.User)ReplaceIn(root, path, 0, change);

    private static Algorithm ReplaceIn(Algorithm algorithm, IReadOnlyList<string> path, int index, Func<Property, Property> change)
    {
        Property Step(Property property)
            => property.Name != path[index] ? property
                : index == path.Count - 1 ? change(property)
                : property with { Value = ReplaceIn(property.Value, path, index + 1, change) };
        return algorithm switch
        {
            Algorithm.User user => user with { Properties = user.Properties.Select(Step).ToArray() },
            Algorithm.Alias alias => alias with { Properties = alias.Properties.Select(Step).ToArray() },
            _ => throw new InvalidOperationException($"No property container at {string.Join(".", path)}"),
        };
    }

    internal static IReadOnlyList<CapturedParameterRequirement> Requirements(Property property)
        => property.CaptureRequirements is { } requirements
            ? requirements
            : property.RequiredAncestorParameters.Select(name => new CapturedParameterRequirement(name, -1)).ToArray();

    internal static string Describe(Property? property)
        => property is null ? "absent"
            : property.Exposure == PropertyExposure.Exported ? "exported"
            : $"{property.Exposure}[{string.Join(",", Requirements(property).Select(Requirement))}]";

    internal static string Requirement(CapturedParameterRequirement r) => $"{r.Name}@{r.OwnerDepth}";

    /// <summary>The property with requirement <paramref name="removed"/> dropped (exported once none remains).</summary>
    internal static Property Without(Property property, CapturedParameterRequirement removed)
    {
        var remaining = Requirements(property).Where(r => r != removed).ToArray();
        if (remaining.Length == 0)
            return property with { Exposure = PropertyExposure.Exported, RequiredAncestorParameters = [], CaptureRequirements = null };
        return property with
        {
            RequiredAncestorParameters = remaining.Select(r => r.Name).Distinct(StringComparer.Ordinal).Order(StringComparer.Ordinal).ToArray(),
            CaptureRequirements = property.CaptureRequirements is null ? null : remaining,
        };
    }

    private static bool Consistent(string same, string five, string seven, out bool differ)
    {
        differ = false;
        if (!same.StartsWith("ok ", StringComparison.Ordinal) || !five.StartsWith("ok ", StringComparison.Ordinal)
            || !seven.StartsWith("ok ", StringComparison.Ordinal))
            return false;
        differ = same != $"ok S[{five[3..]}, {seven[3..]}]";
        return true;
    }

    /// <summary>
    /// THE INVARIANT of owner decision Q1 (2026-11-14): no declaration of an elaborated source tree publishes a
    /// requirement that no level of its declaring chain can supply, either an owner-qualified requirement with a
    /// negative owner depth or a names-only requirement no enclosing level binds. Returns each one as
    /// <c>path: name@depth</c>; the walk passes every algorithm of the tree, those written inside expressions included.
    /// </summary>
    internal static List<string> UnsuppliedRequirements(Algorithm root)
    {
        var found = new List<string>();
        var seen = new HashSet<object>(ReferenceEqualityComparer.Instance);
        var pending = new Stack<(object Node, string Path, EnclosingNames Bound)>();
        pending.Push((root, "root", EnclosingNames.None));
        while (pending.TryPop(out var item))
        {
            if (!seen.Add(item.Node)) continue;
            switch (item.Node)
            {
                case Algorithm.Conditional conditional:
                    foreach (var open in conditional.Opens) pending.Push((open, item.Path + "#open", item.Bound));
                    for (var b = 0; b < conditional.Branches.Count; b++)
                        pending.Push((conditional.Branches[b].Body, $"{item.Path}#{b}",
                            item.Bound.Push(conditional.Branches[b].Pattern.BoundNames())));
                    break;
                case Algorithm algorithm:
                {
                    var bound = item.Bound.Push(algorithm is Algorithm.User user ? user.Params : []);
                    foreach (var property in algorithm.Properties)
                    {
                        var path = $"{item.Path}.{property.Name}";
                        if (property.CaptureRequirements is { } captures)
                        {
                            foreach (var capture in captures)
                                if (capture.OwnerDepth < 0) found.Add($"{path}: {Requirement(capture)}");
                        }
                        else
                        {
                            foreach (var name in property.RequiredAncestorParameters)
                                if (!bound.Binds(name)) found.Add($"{path}: {name}@names-only");
                        }
                        pending.Push((property.Value, path, bound));
                    }
                    foreach (var open in algorithm.Opens) pending.Push((open, item.Path + "#open", bound));
                    foreach (var row in algorithm.Output) pending.Push((row, item.Path + "#row", bound));
                    break;
                }
                default:
                    // An expression, an argument bundle or a pattern: the walk continues through whatever it nests.
                    for (var i = 0; AstStructuralPreflight.TryGetChild(item.Node, i, out var child); i++)
                        pending.Push((child, item.Path, item.Bound));
                    break;
            }
        }
        found.Sort(StringComparer.Ordinal);
        return found;
    }

    /// <summary>The parameter names of the levels enclosing a position, innermost first.</summary>
    internal sealed class EnclosingNames
    {
        public static readonly EnclosingNames None = new([], null);
        private readonly IReadOnlyList<string> _names;
        private readonly EnclosingNames? _outer;

        private EnclosingNames(IReadOnlyList<string> names, EnclosingNames? outer) => (_names, _outer) = (names, outer);

        public EnclosingNames Push(IReadOnlyList<string> names) => new(names, this);

        public bool Binds(string name)
        {
            for (var level = this; level is not null; level = level._outer)
                if (level._names.Contains(name, StringComparer.Ordinal)) return true;
            return false;
        }
    }

    /// <summary>
    /// The outcomes of the three inside probes of a case on the synchronous route (the comparison with HEAD
    /// a4b545e8 reads them; <see cref="Run"/> checks the other routes), or null when a probe does not parse cleanly.
    /// </summary>
    public static async Task<IReadOnlyList<(string Label, string Outcome)>?> InsideOutcomes(CensusCase @case)
    {
        var outcomes = new List<(string, string)>(3);
        foreach (var (label, row) in new[] { ("in5", Inside5), ("in7", Inside7), ("same", SameRun) })
        {
            var source = @case.Body + row + "\n";
            if (await Prescreen(@case, source) is not null) return null;
            var (root, _, _, _) = await ParseProbe(@case, source);
            outcomes.Add((label, Render(Evaluator.Run(new Expr.AlgorithmExpr(root)))));
        }
        return outcomes;
    }

    private static (string Label, string Source)[] ProbeSources(CensusCase @case)
    {
        var rows = new List<(string Label, string Row)> { ("in5", Inside5), ("in7", Inside7), ("same", SameRun) };
        rows.AddRange(@case.Readers.Select(r => ($"esc:{r.Label}", r.Escaped)));
        return rows.Select(r => (r.Label, Source: @case.Body + r.Row + "\n")).ToArray();
    }

    /// <summary>Every probe program of a case, or null when one fails elaboration.</summary>
    public static async Task<IReadOnlyList<(string Label, string Source)>?> Probes(CensusCase @case)
    {
        var sources = ProbeSources(@case);
        foreach (var (_, source) in sources)
            if (await Prescreen(@case, source) is not null) return null;
        return sources;
    }
    /// <summary>
    /// Runs every check of one case. <paramref name="hostBuilt"/> is the harness's own seam: it rewrites each probe's
    /// front-end tree before the checks read it (a host-built tree, as the O check's copies are), so a negative control
    /// can show the census a tree the front end no longer produces. The engine comparison, which runs the SOURCE, is
    /// skipped for such a tree.
    /// </summary>
    public static async Task<CensusCaseResult> Run(CensusCase @case, bool collectLean, Func<Algorithm.User, Algorithm.User>? hostBuilt = null)
    {
        var probes = ProbeSources(@case);
        var parsed = new Dictionary<string, Algorithm.User>(StringComparer.Ordinal);
        var sources = new Dictionary<string, string>(StringComparer.Ordinal);
        var fetched = new Dictionary<string, IReadOnlyList<string>>(StringComparer.Ordinal);
        var refusals = new Dictionary<string, string>(StringComparer.Ordinal);
        var rowRefusals = new Dictionary<string, IReadOnlyList<string>>(StringComparer.Ordinal);
        foreach (var (label, source) in probes)
        {
            if (await Prescreen(@case, source) is { } codes)
            {
                var skipped = new CensusCaseResult { Case = @case, Skipped = label == "in5" ? codes : $"{codes} (probe {label})" };
                // P: a module cell parses exactly when its provider twin does, so a missing download or a module cell
                // dropped from the census is a gap, never a silent skip. A carrier case parses when its ordinary twin does.
                if (@case.Kind == "module" && await Probes(CensusGrid.ModuleTwin(@case)) is not null)
                    skipped.Gaps.Add(new CensusGap("P", "module-validity-differs", @case.Id, "-", $"{label}: module cell {codes}; provider twin parses cleanly"));
                else if (@case.Kind == "carrier" && await Probes(CensusGrid.CarrierTwin(@case)) is not null)
                    skipped.Gaps.Add(new CensusGap("P", "module-validity-differs", @case.Id, "-", $"{label}: carrier case {codes}; ordinary alias twin parses cleanly"));
                return skipped;
            }
            // The pre-screen above keeps diagnostics for skipped cells; every evaluated source then
            // crosses the repository's explicit assertion boundary (clean but for never-passing reads).
            var (root, urls, refusal, refusedRow) = await ParseProbe(@case, source);
            parsed[label] = hostBuilt is null ? root : hostBuilt(root);
            sources[label] = source;
            fetched[label] = urls;
            if (refusal is not null) refusals[label] = refusal;
            rowRefusals[label] = refusedRow;
        }

        var outcome = new CensusCaseResult { Case = @case };
        foreach (var (label, refusal) in refusals) outcome.Refusals[label] = refusal;
        outcome.UnsuppliedRequirements.AddRange(UnsuppliedRequirements(parsed["in5"]));
        foreach (var reader in @case.Readers)
        {
            var described = Describe(Find(parsed["in5"], reader.Path));
            outcome.Metadata[reader.Label] = described;
            foreach (var (label, _) in probes)
                if (Describe(Find(parsed[label], reader.Path)) != described)
                    outcome.Gaps.Add(new CensusGap("H", "harness-metadata-varies-with-probe", @case.Id, reader.Label, label));
        }

        foreach (var (label, _) in probes)
        {
            var (result, disagreement) = await EvaluateTree(parsed[label]);
            outcome.Outcomes[label] = result;
            if (disagreement is not null)
                outcome.Gaps.Add(new CensusGap("E", "engine-disagreement", @case.Id, "-", $"{label}: {disagreement}"));
            else if (hostBuilt is null && await EngineDisagreement(@case, sources[label], refusals.GetValueOrDefault(label) ?? result) is { } engine)
                outcome.Gaps.Add(new CensusGap("E", "engine-disagreement", @case.Id, "-", $"{label}: {engine}"));
            if (collectLean)
                outcome.Lean.Add(new CensusLeanItem($"{@case.Id}#real#{label}", @case.Id, "real", "real", parsed[label], result));
        }

        var o = outcome.Outcomes;
        outcome.InsideWorks = o["in5"].StartsWith("ok ", StringComparison.Ordinal) && o["in7"].StartsWith("ok ", StringComparison.Ordinal);

        // S: the front end refuses a read only where its check can never pass (Option B). An escaped read is the probe's
        // own row, which its run evaluates first: refused there, it must fail on its tree at a member the front end
        // refused. Any other outcome would be a read the rule refuses although it can pass at that site. A host-built
        // tree is not the tree the front end judged (its classification was rewritten), so S compares the source only.
        foreach (var reader in hostBuilt is null ? @case.Readers : [])
        {
            var label = $"esc:{reader.Label}";
            if (rowRefusals[label].Count == 0) continue;
            if (!rowRefusals[label].Any(member => o[label] == $"err localOnlyProperty:{member}"))
                outcome.Gaps.Add(new CensusGap("S", "refused-read-differs", @case.Id, reader.Label,
                    $"front end refused {string.Join(",", rowRefusals[label])}; tree={o[label]}"));
        }

        // U: an exported reader is under-charged when the same run gives other values than separate runs (U1),
        // or its escaped read alone fails on an access check (U2).
        if (Consistent(o["same"], o["in5"], o["in7"], out var differ) && differ)
            outcome.Gaps.Add(new CensusGap("U", "under-charge-wrong-value", @case.Id, "-", $"same={o["same"]}; separate={o["in5"]} / {o["in7"]}"));
        foreach (var reader in @case.Readers)
        {
            var property = Find(parsed["in5"], reader.Path);
            if (property is null || property.Exposure != PropertyExposure.Exported) continue;
            var escaped = o[$"esc:{reader.Label}"];
            // U2 is the brief's escaped-access check on EVERY valid program. An unrelated failure in F
            // does not remove this tree from the source-domain census; keep that context in the detail.
            if (!escaped.StartsWith("err localOnlyProperty", StringComparison.Ordinal)) continue;
            // THE IMPOSSIBLE-CHECK CLASS (owner decision Q1, 2026-11-14): the escaped read fails at a member whose
            // check can never pass where the evaluator performs it, so leaving the reader exported is correct and the
            // observation is no gap. Two independent means decide it and must agree: the grid's own description of
            // the cell, and the behavior (every inside probe fails at that same member). A disagreement is a gap of
            // its own class, never silently classified.
            var byGrid = escaped == $"err localOnlyProperty:{CensusGrid.ImpossibleMember(@case)}";
            var byBehavior = o["in5"] == escaped && o["in7"] == escaped && o["same"] == escaped;
            if (byGrid && byBehavior)
                outcome.Impossible.Add(new CensusGap("U", "impossible-check", @case.Id, reader.Label, escaped));
            else if (byGrid != byBehavior)
                outcome.Gaps.Add(new CensusGap("U", "impossible-check-disagreement", @case.Id, reader.Label,
                    $"{escaped}; grid={(byGrid ? "impossible" : "possible")}; inside={o["in5"]} / {o["in7"]} / {o["same"]}"));
            else
                outcome.Gaps.Add(new CensusGap("U", "under-charge-masked-access", @case.Id, reader.Label,
                    outcome.InsideWorks ? escaped : $"{escaped}; inside={o["in5"]}"));
        }

        // O: drop each requirement of a local-only reader on a host-built copy and evaluate the copy directly.
        foreach (var reader in @case.Readers)
        {
            var property = Find(parsed["in5"], reader.Path);
            if (property is null || property.Exposure != PropertyExposure.LocalOnlyCapturedAncestorParameters) continue;
            foreach (var requirement in Requirements(property).Distinct())
            {
                var copyLabels = new[] { "in5", "in7", "same", $"esc:{reader.Label}" };
                var copies = copyLabels.ToDictionary(l => l, l => Replace(parsed[l], reader.Path, p => Without(p, requirement)), StringComparer.Ordinal);
                var results = new Dictionary<string, string>(StringComparer.Ordinal);
                foreach (var label in copyLabels)
                {
                    var (result, disagreement) = await EvaluateTree(copies[label]);
                    results[label] = result;
                    if (disagreement is not null)
                        outcome.Gaps.Add(new CensusGap("E", "engine-disagreement", @case.Id, reader.Label, $"copy -{Requirement(requirement)} {label}: {disagreement}"));
                }
                var escaped = results[$"esc:{reader.Label}"];
                var consistent = Consistent(results["same"], results["in5"], results["in7"], out var valuesDiffer);
                string verdict;
                // Apply the specified verdict to the copy, including when the original's inside call fails.
                if (escaped.StartsWith("err localOnlyProperty", StringComparison.Ordinal)
                    || escaped == $"err unknownName:{requirement.Name}"
                    || (consistent && valuesDiffer))
                    verdict = "needed";
                else if (escaped.StartsWith("ok ", StringComparison.Ordinal) && consistent && !valuesDiffer)
                    verdict = "unneeded";
                else
                    verdict = "undetermined";
                var detail = $"r={Requirement(requirement)}";
                if (verdict == "unneeded")
                    outcome.Gaps.Add(new CensusGap("O", "over-charge", @case.Id, reader.Label, detail));
                else if (verdict == "undetermined")
                    outcome.Gaps.Add(new CensusGap("O", "undetermined", @case.Id, reader.Label,
                        $"{detail}; escaped={escaped}; same={results["same"]}; separate={results["in5"]} / {results["in7"]}"));
                if (collectLean)
                    foreach (var label in copyLabels)
                        outcome.Lean.Add(new CensusLeanItem($"{@case.Id}#copy:{reader.Label}:{Requirement(requirement)}#{label}",
                            @case.Id, $"{reader.Label}:{Requirement(requirement)}", "copy-" + verdict, copies[label], results[label]));
            }
        }

        // T: a deconstruction cell or family case against its rows twin (CensusGrid.DeconstructionTwin), always built from
        // SOURCE, so a host-built cell is compared with the front end's own twin.
        if (CensusGrid.HasRowsTwin(@case))
        {
            var (twinOutcomes, twinMetadata) = TwinFacts(CensusGrid.DeconstructionTwin(@case), probes.Select(p => p.Label).ToArray());
            outcome.Gaps.AddRange(TwinDifferences(@case.Id, outcome.Outcomes, outcome.Metadata, twinOutcomes, twinMetadata));
        }

        // R: every callable rt-alg cell against its static-route twin (CensusGrid.StaticRouteTwin), also built from SOURCE.
        // Include open positions: although OD-C opens the runtime reference's own namespace, this fixture's valid cells
        // must still agree with the static route on their outcomes and reader metadata.
        if (HasStaticRouteTwin(@case))
        {
            var (twinOutcomes, twinMetadata) = TwinFacts(CensusGrid.StaticRouteTwin(@case), probes.Select(p => p.Label).ToArray());
            outcome.Gaps.AddRange(RouteDifferences(@case.Id, outcome.Outcomes, outcome.Metadata, twinOutcomes, twinMetadata));
        }

        // P: a module cell's provider verdict (CensusGrid.ExpectedProviderVerdict), the same on every probe, and for one module
        // its provider twin, the same cell with `Other` as the second provider, built from SOURCE: one module is one provider
        // of the text Other holds, so every probe and every reader's metadata must equal the twin's. The control's qualified
        // fixture reads `ModA` lexically, a different lookup, so it has its verdict and the other checks but no twin.
        // A carrier case (CensusGrid.CarrierFamilies) has its provider verdict by the same rule and its ORDINARY ALIAS TWIN,
        // built from SOURCE, whose relation to it is the case's own (CensusGrid.CarrierContrast): no difference where the
        // holder's chain cannot matter, and exactly the cut's differences where a holder level declares the name the carrier
        // reads. A difference outside the relation and a difference of the relation that does not occur are gaps.
        if (@case.Kind is "module" or "carrier")
        {
            var unqualified = CensusGrid.ModuleUnqualifiedRead(@case);
            var errors = unqualified == @case ? null : await Prescreen(unqualified, unqualified.Body + Inside5 + "\n");
            var verdicts = parsed.ToDictionary(pair => pair.Key,
                pair => ProviderVerdict(@case, pair.Value, fetched[pair.Key], errors), StringComparer.Ordinal);
            outcome.ProviderVerdict = verdicts["in5"];
            var expected = CensusGrid.ExpectedProviderVerdict(@case);
            if (outcome.ProviderVerdict != expected)
                outcome.Gaps.Add(new CensusGap("P", "provider-verdict-differs", @case.Id, "-", $"expected {expected}; observed {outcome.ProviderVerdict}"));
            if (verdicts.Values.Any(verdict => verdict != outcome.ProviderVerdict))
                outcome.Gaps.Add(new CensusGap("P", "provider-verdict-differs", @case.Id, "-",
                    "probes differ: " + string.Join("; ", verdicts.Select(v => $"{v.Key}: {v.Value}"))));
            if (HasModuleTwin(@case))
            {
                var (twinOutcomes, twinMetadata) = TwinFacts(CensusGrid.ModuleTwin(@case), probes.Select(p => p.Label).ToArray());
                outcome.Gaps.AddRange(ModuleTwinDifferences(@case.Id, outcome.Outcomes, outcome.Metadata, twinOutcomes, twinMetadata));
            }
            else if (@case.Kind == "carrier")
            {
                var (twinOutcomes, twinMetadata) = TwinFacts(CensusGrid.CarrierTwin(@case), probes.Select(p => p.Label).ToArray());
                outcome.Gaps.AddRange(CarrierTwinGaps(@case.Id, CensusGrid.CarrierContrast(@case), outcome.Outcomes, outcome.Metadata, twinOutcomes, twinMetadata));
            }
        }
        // Compare U2's unknown-name observations with the completed case, including other readers and its twin checks.
        // An escaped failure can add evidence even when the ordinary access-refusal check has nothing to report.
        foreach (var reader in @case.Readers)
        {
            var escaped = o[$"esc:{reader.Label}"];
            if (outcome.Metadata[reader.Label] != "exported" || UnknownRequiredName(parsed["in5"], reader.Path, escaped) is not { } unbound)
                continue;
            var peers = outcome.Gaps.Concat(outcome.Impossible).Select(g => $"{g.Check}/{g.Class}")
                .Distinct(StringComparer.Ordinal).Order(StringComparer.Ordinal).ToArray();
            var classification = o["in5"] == escaped && o["in7"] == escaped && o["same"] == escaped ? "unknown-name-inside-too"
                : !outcome.InsideWorks ? "unknown-name-inside-fails"
                : differ ? "unknown-name-with-wrong-value"
                : peers.Length > 0 ? "unknown-name-with-other-verdict" : "unknown-name-alone";
            var detail = $"{escaped}; requires {unbound}; inside={o["in5"]} / {o["in7"]} / {o["same"]}";
            if (peers.Length > 0) detail += $"; case verdicts={string.Join(", ", peers)}";
            outcome.UnknownName.Add(new CensusGap("U", classification, @case.Id, reader.Label, detail));
        }
        return outcome;
    }

    /// <summary>
    /// Check P's twin verdict for a carrier case: the differences between the case and its ordinary alias twin must be
    /// exactly <paramref name="contrast"/>. One gap per difference outside it (class <c>carrier-twin-differs</c>) and per
    /// difference of it that does not occur (class <c>carrier-cut-missing</c>); no difference is exempt.
    /// </summary>
    internal static List<CensusGap> CarrierTwinGaps(string id, IReadOnlyList<(string Reader, string Detail)> contrast,
        IReadOnlyDictionary<string, string> outcomes, IReadOnlyDictionary<string, string> metadata,
        IReadOnlyDictionary<string, string> twinOutcomes, IReadOnlyDictionary<string, string> twinMetadata)
    {
        var observed = PairDifferences("P", "carrier-twin-differs", "module", "ordinary", id, outcomes, metadata, twinOutcomes, twinMetadata);
        var gaps = observed.Where(gap => !contrast.Contains((gap.Reader, gap.Detail))).ToList();
        gaps.AddRange(contrast.Where(expected => !observed.Any(gap => (gap.Reader, gap.Detail) == expected))
            .Select(expected => new CensusGap("P", "carrier-cut-missing", id, expected.Reader, expected.Detail)));
        return gaps;
    }

    /// <summary>
    /// The parameter an escaped outcome names as unknown, as <c>name of Level</c>, when a level enclosing the reader binds
    /// it (the innermost such level's declaration), else null: the outcome is no <c>UnknownName</c>, or the name is no
    /// parameter the reader's chain could supply. The reader's own parameters are supplied by the escaped call itself.
    /// </summary>
    internal static string? UnknownRequiredName(Algorithm root, IReadOnlyList<string> path, string escaped)
    {
        const string prefix = "err unknownName:";
        if (!escaped.StartsWith(prefix, StringComparison.Ordinal)) return null;
        var name = escaped[prefix.Length..];
        string? owner = null;
        var current = root;
        for (var i = 0; i < path.Count - 1; i++)
        {
            if (current.Properties.FirstOrDefault(p => p.Name == path[i]) is not { } property) return null;
            current = property.Value;
            if (current is Algorithm.User user && user.Params.Contains(name, StringComparer.Ordinal)) owner = path[i];
        }
        return owner is null ? null : $"{name} of {owner}";
    }

    /// <summary>
    /// Read the production lookup for X at the innermost reader, including the selected branch of a clause family.
    /// A holder can occur in the loaded graph even if its module supplies no name at this open level.
    /// </summary>
    private static string ProviderVerdict(CensusCase @case, Algorithm.User root, IReadOnlyList<string> fetched, string? errors)
    {
        var scope = ElaboratedScopeLookup.CreateScope(root);
        Algorithm reader = root;
        foreach (var name in @case.Readers.MaxBy(r => r.Path.Count)!.Path)
        {
            reader = reader.Properties.Single(p => p.Name == name).Value;
            scope = ElaboratedScopeLookup.CreateScope(reader, scope);
        }
        if (reader is Algorithm.Conditional family)
        {
            var branch = family.Branches[0];
            scope = ElaboratedScopeLookup.CreateScope(branch.Body, scope, branchPattern: branch.Pattern);
        }
        var providers = ElaboratedScopeLookup.SelectFirstOpenLevel(scope, "X").Providers();
        var modules = providers.Count(p => p.Target.IsModuleRoot);
        var count = modules == providers.Count ? $"{modules}" : $"{providers.Count} ({modules} loaded)";
        return $"providers {count}; identities {ModuleIdentities(root)}; fetched {string.Join(",", fetched)}; unqualified {errors ?? "clean"}";
    }

    /// <summary>
    /// Check P's twin verdict: every probe outcome and every reader's metadata of a module cell equal its provider twin's,
    /// one gap per differing probe or reader (class <c>module-twin-differs</c>); no difference is exempt.
    /// </summary>
    internal static List<CensusGap> ModuleTwinDifferences(string id, IReadOnlyDictionary<string, string> outcomes, IReadOnlyDictionary<string, string> metadata,
        IReadOnlyDictionary<string, string> twinOutcomes, IReadOnlyDictionary<string, string> twinMetadata)
        => PairDifferences("P", "module-twin-differs", "module", "twin", id, outcomes, metadata, twinOutcomes, twinMetadata);

    /// <summary>Whether check P compares the case with its provider twin: every module cell of one module (not the control).</summary>
    internal static bool HasModuleTwin(CensusCase @case) => @case.Kind == "module" && @case.Dim("module") != "two-urls";

    /// <summary>
    /// Whether check R compares the case with its static-route twin: every <c>rt-alg-call</c> grid cell, and the
    /// deconstruction family case that writes the same route inline (<see cref="CensusGrid.HasStaticRouteTwin"/>).
    /// </summary>
    internal static bool HasStaticRouteTwin(CensusCase @case) => CensusGrid.HasStaticRouteTwin(@case);

    /// <summary>
    /// Check R's verdict: every probe outcome and every reader's metadata of a callable <c>rt-alg</c> cell equal its
    /// static-route twin's, one gap per differing probe or reader (class <c>static-route-differs</c>); no difference is
    /// exempt.
    /// </summary>
    internal static List<CensusGap> RouteDifferences(string id, IReadOnlyDictionary<string, string> outcomes, IReadOnlyDictionary<string, string> metadata,
        IReadOnlyDictionary<string, string> twinOutcomes, IReadOnlyDictionary<string, string> twinMetadata)
        => PairDifferences("R", "static-route-differs", "runtime", "static", id, outcomes, metadata, twinOutcomes, twinMetadata);

    // The shared verdict of checks R, T and P: one gap per probe whose outcome differs from the twin's (a probe the twin lacks
    // is "absent", never a match) and per reader whose metadata differs, each spelled with the pair's two names.
    private static List<CensusGap> PairDifferences(string check, string @class, string cellName, string twinName, string id,
        IReadOnlyDictionary<string, string> outcomes, IReadOnlyDictionary<string, string> metadata,
        IReadOnlyDictionary<string, string> twinOutcomes, IReadOnlyDictionary<string, string> twinMetadata)
    {
        var gaps = new List<CensusGap>();
        foreach (var (label, cell) in outcomes.OrderBy(o => o.Key, StringComparer.Ordinal))
        {
            var twin = twinOutcomes.TryGetValue(label, out var value) ? value : "absent";
            if (twin != cell)
                gaps.Add(new CensusGap(check, @class, id, "-", $"{label}: {cellName}={cell}; {twinName}={twin}"));
        }
        foreach (var (reader, cell) in metadata.OrderBy(m => m.Key, StringComparer.Ordinal))
        {
            var twin = twinMetadata.TryGetValue(reader, out var value) ? value : "absent";
            if (twin != cell)
                gaps.Add(new CensusGap(check, @class, id, reader, $"metadata: {cellName}={cell}; {twinName}={twin}"));
        }
        return gaps;
    }

    /// <summary>
    /// The facts check T compares of a rows twin, on the synchronous route (check E covers the cell's routes): every
    /// probe's outcome and every reader's metadata, read from the <c>in5</c> probe as for the cell. A probe that does not
    /// parse cleanly has the outcome <c>invalid</c>, which no evaluated cell outcome equals; one the front end refuses
    /// only for never-passing reads (Option B) is evaluated on its tree, as the cell's probes are.
    /// </summary>
    internal static (Dictionary<string, string> Outcomes, Dictionary<string, string> Metadata) TwinFacts(CensusCase twin, IReadOnlyList<string> labels)
    {
        var rows = new Dictionary<string, string>(StringComparer.Ordinal) { ["in5"] = Inside5, ["in7"] = Inside7, ["same"] = SameRun };
        foreach (var reader in twin.Readers) rows[$"esc:{reader.Label}"] = reader.Escaped;
        var outcomes = new Dictionary<string, string>(StringComparer.Ordinal);
        var metadata = new Dictionary<string, string>(StringComparer.Ordinal);
        foreach (var label in labels)
        {
            var source = twin.Body + rows[label] + "\n";
            if (Parser.Parse(source).Diagnostics.Any(static d => d.Severity == DiagnosticSeverity.Error && !SourceProvenance.IsNeverPassingRead(d)))
            {
                outcomes[label] = "invalid";
                continue;
            }
            var root = SourceProvenance.ParseAllowingNeverPassingReads(source).Root;
            if (label == "in5")
                foreach (var reader in twin.Readers)
                    metadata[reader.Label] = Describe(Find(root, reader.Path));
            outcomes[label] = Render(Evaluator.Run(new Expr.AlgorithmExpr(root)));
        }
        return (outcomes, metadata);
    }

    /// <summary>
    /// Check T's verdict: every probe outcome and every reader's metadata of a deconstruction cell equal its rows twin's.
    /// One gap per differing probe or reader (class <c>deconstruction-twin-differs</c>); no difference is exempt.
    /// </summary>
    internal static List<CensusGap> TwinDifferences(string id, IReadOnlyDictionary<string, string> outcomes, IReadOnlyDictionary<string, string> metadata,
        IReadOnlyDictionary<string, string> twinOutcomes, IReadOnlyDictionary<string, string> twinMetadata)
        => PairDifferences("T", "deconstruction-twin-differs", "deconstruction", "rows", id, outcomes, metadata, twinOutcomes, twinMetadata);
}
