// Q1 experiment, compiled only in the reproduction script's temporary tree. Compares the existing output request for a
// superseded resolved module root R with the proposed A2 redirect to the classified view C at the sealed table T
// and scope K. Nothing here is a production design: the redirect exists so its results can be compared.
// The two Direct routes (November 29, 2026) answer the same eligible requests with a fresh empty seed instead, the
// shipped empty-output shortcut extended to the bounded class, so that skipping the walk can be compared with making it.
// The ForcedWalk route and LimitProbe.cs (November 30, 2026) belong to the limits experiment, and ViewProbe.cs
// (December 1, 2026) to the view-specific memo experiment, whose memo modes combine with every route here.
namespace KatLang;

internal static partial class PropertyDependencyGraphBuilder
{
    internal enum Q1Route
    {
        /// <summary>Today's path: the ordinary output request for R.</summary>
        Existing,

        /// <summary>The redirect for an eligible R of the bounded class (zero output rows, or one literal row).</summary>
        Redirect,

        /// <summary>The redirect for every eligible R, whatever its output rows (outside the established class).</summary>
        RedirectUnbounded,

        /// <summary>
        /// Redirect of the bounded class, computed SPECULATIVELY in an isolated memo and attempt and accepted only when its
        /// keep window kept every condition; a refused computation is discarded and the ordinary R request runs instead.
        /// </summary>
        RedirectSpeculative,

        /// <summary>
        /// As <see cref="RedirectSpeculative"/>, and accepted only when no summary the isolated computation produced
        /// carries a bound owner or an owner-qualified parameter: the resolved and the classified walk then leave the
        /// same content at every key, so which of them ran first cannot be observed by a later exact read.
        /// </summary>
        RedirectOwnerFree,

        /// <summary>
        /// THE DIRECT SHORTCUT (the follow-up experiment of November 29, 2026): an eligible R of the bounded class gets a
        /// fresh empty seed, exactly as the shipped shortcut answers a module with no opens and no rows. Nothing is walked,
        /// C is not requested, and nothing is staged.
        /// </summary>
        Direct,

        /// <summary>
        /// As <see cref="Direct"/>, taken only when the holder is content of the completing unit itself. A module held by
        /// a member of another completed module keeps the ordinary request.
        /// </summary>
        DirectOwnHolder,

        /// <summary>
        /// THE FORCED ORDINARY WALK (the limits experiment of November 30, 2026): today's route with the shipped empty
        /// shortcut switched off, so a module with no opens and no rows is walked like any other, in the shared modes
        /// too. It separates walking the resolved view from everything else the reference mode changes.
        /// </summary>
        ForcedWalk,
    }

    internal static Q1Route Q1Mode;
    internal static bool Q1Oracles;
    internal static bool Q1LivePurity;
    internal static bool CheckDirectKeepWindow;
    internal static int Q1EmptyShortcuts, Q1Reaches, Q1AmbiguousChildren, Q1AlternateDeclarations;
    internal static readonly SortedDictionary<string, int> Q1Census = new(StringComparer.Ordinal);
    internal static readonly List<string> Q1Findings = [];
    internal static readonly List<string> Q1Notes = [];
    internal static readonly List<(bool Deferred, long Work, long Adapter, long Metadata, long Peak, long Storage)> Q1Ledgers = [];
    internal static string Q1Case = "";
    internal static bool Q1CaseInClass;
    internal static readonly SortedDictionary<string, int> Q1ByModule = new(StringComparer.Ordinal);
    private static void Q1Module(string key)
    {
        key = $"{key} <- {Q1Case.Split('/')[0]}";
        Q1ByModule[key] = Q1ByModule.GetValueOrDefault(key) + 1;
    }
    [ThreadStatic] private static List<string>? Q1Trace;
    private static bool Q1Staged;
    private static bool q1Busy;
    private static Q1Route q1NestedRoute;

    internal static void Q1Reset()
    {
        q1Ids.Clear();
        Q1EmptyShortcuts = Q1Reaches = Q1AmbiguousChildren = Q1AlternateDeclarations = 0;
        Q1Ledgers.Clear();
        q1Views.Clear();
        Q1LimitReset();
        Q1ViewReset();
    }

    private static void Q1Count(string key) => Q1Census[key] = Q1Census.GetValueOrDefault(key) + 1;

    private static void Q1Finding(string kind, string detail)
    {
        Q1Count("FINDING/" + kind);
        if (Q1Findings.Count < 400) Q1Findings.Add($"[{Q1Case}] {kind}: {detail}");
    }

    private static void Q1Note(string kind, string detail)
    {
        Q1Count("note/" + kind);
        if (Q1Notes.Count(note => note.Contains(kind, StringComparison.Ordinal)) < 6) Q1Notes.Add($"[{Q1Case}] {kind}: {detail}");
    }

    internal static void Q1RecordLedger(bool deferred, StaticQueryResourceBudget? ledger)
        => Q1Ledgers.Add((deferred, ledger?.WorkCharged ?? -1, ledger?.AdapterWork ?? -1, ledger?.MetadataUnits ?? -1,
            ledger?.PeakStorageUnits ?? -1, ledger?.StorageUnits ?? -1));

    // ── Identity rendering ──────────────────────────────────────────────────

    private static readonly Dictionary<object, int> q1Ids = new(ReferenceEqualityComparer.Instance);

    private static int Q1Id(object value)
    {
        if (!q1Ids.TryGetValue(value, out var id)) q1Ids[value] = id = q1Ids.Count + 1;
        return id;
    }

    private static string Q1At(CompletedStructureContext at)
        => SummaryMemo.SourceOf(at.Facts).Facts(at.Key) is null && at.Key.Parent is { } parent
            ? $"{Q1At(at.Facts.Context(parent))}/unpublished({Q1Id(at.Key.Declaration)}:{(at.Key.BindingRegion is { } region ? Q1Id(region) : 0)})"
            : $"{Q1Id(SummaryMemo.SourceOf(at.Facts))}/{Q1Id(at.Key)}";

    private static bool Q1SameContext(CompletedStructureContext left, CompletedStructureContext right)
        => Q1At(left) == Q1At(right);

    private static void Q1TraceContext(CompletedStructureContext at, Algorithm body)
    {
        var facts = SummaryMemo.SourceOf(at.Facts).Facts(at.Key);
        Q1Trace!.Add($"ctx({Q1At(at)}:{(facts?.Body is null ? "none" : Q1Id(OpenProviderIdentity.DeclarationOf(facts.Body)))}:{facts?.IsProvisional}"
            + $":{Q1Id(OpenProviderIdentity.DeclarationOf(body))}:{body.GetType().Name})");
    }

    private static void Q1TraceLocal(SummaryReference reference, CompletedStructureContext level, bool selected)
        => Q1Trace!.Add($"local({reference.Head}:{string.Join('.', reference.Members)}:"
            + $"{(reference is PendingReference pending ? $"{Q1At(pending.Origin)}:{pending.OpenPath}:{pending.Selection}" : "raw")}:{Q1At(level)}:{selected})");

    private static string Q1Show(SummarySeed seed, Func<Algorithm, Algorithm>? canonical = null)
    {
        // A clone folds its own copy: the shown seed is never mutated.
        seed = seed.Clone();
        string Owner(Algorithm? owner) => owner is null ? "-" : "#" + Q1Id(canonical?.Invoke(owner) ?? owner);
        return "names=[" + string.Join(',', seed.RequiredAncestorOwnedParameterNames.Order(StringComparer.Ordinal))
            + "] visible=[" + string.Join(',', seed.VisiblePropertyDependencyNames.Order(StringComparer.Ordinal))
            + "] qualified=[" + string.Join(',', seed.OwnerQualifiedParameters.Select(pair => $"{pair.Name}@{Owner(pair.Owner)}").Order(StringComparer.Ordinal))
            + "] refs=[" + string.Join(';', seed.PendingReferences.Select(reference =>
                $"{reference.Head}.{string.Join('.', reference.Members)}@"
                + (reference is PendingReference pending ? $"{Q1At(pending.Origin)}:{pending.OpenPath}:{pending.Selection}" : "raw")
                + "/{" + string.Join(',', reference.BoundOwners.Select(Owner).Order(StringComparer.Ordinal)) + "}")) + "]";
    }

    /// <summary>A settlement frame's subject, with owners named by kind (resolved view, classified view, other).</summary>
    internal static string Q1Describe(object subject)
    {
        string Kind(Algorithm owner)
        {
            foreach (var views in q1Views.Values)
            {
                if (views.Shared.Contains(owner)) return "shared";
                if (views.ROnly.Contains(owner)) return "R";
                if (views.COnly.Contains(owner)) return "C";
            }

            return "other";
        }

        string Seed(SummarySeed seed)
        {
            seed = seed.Clone();
            return "seed{names=[" + string.Join(',', seed.RequiredAncestorOwnedParameterNames.Order(StringComparer.Ordinal))
                + "] qualified=[" + string.Join(',', seed.OwnerQualifiedParameters.Select(pair => $"{pair.Name}@{(pair.Owner is null ? "-" : Kind(pair.Owner))}").Order(StringComparer.Ordinal))
                + "] refs=[" + string.Join(';', seed.PendingReferences.Select(Reference)) + "]}";
        }

        string Reference(SummaryReference reference)
            => $"{reference.Head}{string.Concat(reference.Members.Select(static member => "." + member))}"
                + (reference is PendingReference pending ? $"@{(pending.OpenPath ? "open:" : "")}{pending.Selection}" : "@raw")
                + "/{" + string.Join(',', reference.BoundOwners.Select(Kind).Order(StringComparer.Ordinal)) + "}";

        return subject switch
        {
            SummarySeed seed => Seed(seed),
            SummaryReference reference => "ref " + Reference(reference),
            _ => subject.GetType().Name,
        };
    }

    private static IEnumerable<Algorithm> Q1Owners(SummarySeed seed)
    {
        seed = seed.Clone();
        foreach (var pair in seed.OwnerQualifiedParameters)
            if (pair.Owner is { } owner) yield return owner;
        foreach (var reference in seed.PendingReferences)
            foreach (var owner in reference.BoundOwners) yield return owner;
    }

    private static IEnumerable<Algorithm> Q1Owners(AlgorithmSummary summary)
        => Q1Owners(summary.OutputSeed).Concat(summary.MemberSeeds.Values.SelectMany(Q1Owners));

    // ── The pair and its eligibility ────────────────────────────────────────

    private sealed record Q1Pair(Algorithm.User R, Algorithm C, CompletedStaticStructures? T, StaticScopeKey? K, bool InClass, string? Refusal);

    private static bool Q1IsLiteralOrEmptyOutput(Algorithm.User root)
        => root.Output.Count == 0 || root.Output is [Expr.Num or Expr.BoolLiteral or Expr.StringLiteral or Expr.EmptySequence];

    /// <summary>
    /// The eligibility of the redirect, decided from identities and completed facts only, before any summary is
    /// computed or any memo state is shared. Each failed condition names itself.
    /// </summary>
    private static Q1Pair Q1Classify(Algorithm.User r, Algorithm registered, SummaryWalkMemos walk)
    {
        var live = walk.SharedMemo;
        var inClass = Q1IsLiteralOrEmptyOutput(r);
        Q1Pair Refuse(string reason, CompletedStaticStructures? t = null, StaticScopeKey? k = null) => new(r, registered, t, k, inClass, reason);
        if (live.Q1Window) return Refuse("refused/inside-keep-window");
        if (live.CompletedProviders is null) return Refuse("refused/no-share");
        if (live.CompletingUnit is not { } unit) return Refuse("refused/no-completing-unit");
        if (registered is not Algorithm.User c) return Refuse("refused/classified-view-not-user");
        if (r.CompletedStructure is not { } publication) return Refuse("refused/no-publication");
        var t = publication.Facts;
        if (publication.SupersededAt is not { } k)
            return Refuse(publication.Entry is null ? "refused/not-superseded" : "refused/not-superseded-entry", t);
        if (!ReferenceEquals(publication.SupersededView, r)) return Refuse("refused/copy-of-superseded-view", t, k);
        if (!t.IsSealed) return Refuse("refused/unsealed-table", t, k);
        if (t.IsFailed) return Refuse("refused/failed-table", t, k);
        if (ReferenceEquals(t, unit)) return Refuse("refused/own-table", t, k);
        var child = ChildContext(walk.CompletedContext, r);
        if (!ReferenceEquals(SummaryMemo.SourceOf(child.Facts), t) || !ReferenceEquals(child.Key, k))
            return Refuse("refused/ordinary-context-differs", t, k);
        if (!ReferenceEquals(t.Facts(k)?.Body, c)) return Refuse("refused/table-names-another-view", t, k);
        if (!t.HoldsInheritedCompletedBody(k, c)) return Refuse("refused/not-an-inherited-completed-chain", t, k);
        return new(r, c, t, k, inClass, null);
    }

    private static bool Q1Redirects(Q1Pair pair, Q1Route route) => pair.Refusal is null && route switch
    {
        Q1Route.Existing => false,
        Q1Route.Redirect or Q1Route.RedirectSpeculative or Q1Route.RedirectOwnerFree => pair.InClass,
        Q1Route.RedirectUnbounded => true,
        _ => false,
    };

    private static SummarySeed? Q1Intercept(Algorithm algorithm, SummaryWalkMemos walk)
    {
        if (algorithm is not Algorithm.User { IsModuleElaborated: true } r) return null;
        var live = walk.SharedMemo;
        if (live.PublishedModules is not { } registry || !registry.TryGet(ModuleUnitPass.Exposure, r, out var registered)) return null;
        if (q1Busy)
        {
            // A nested module root inside one of the probe's own controlled walks takes the route that walk emulates.
            var nested = Q1Classify(r, registered, walk);
            return Q1Redirects(nested, q1NestedRoute) ? GetAlgorithmSummary(nested.C, walk, nested.T!.Context(nested.K!)).OutputSeed.Clone() : null;
        }

        var pair = Q1Classify(r, registered, walk);
        Q1Count("request/" + (pair.Refusal ?? (pair.InClass ? "eligible-in-class" : "eligible-outside-class")));
        if (pair.Refusal is not null) return null;
        if (Q1Oracles)
        {
            q1Busy = true;
            try { Q1Compare(pair, walk); }
            finally { q1Busy = false; }
        }

        if (Q1Mode is Q1Route.Direct or Q1Route.DirectOwnHolder)
        {
            if (!pair.InClass) return null;
            var ownHolder = ReferenceEquals(SummaryMemo.SourceOf(walk.CompletedContext.Facts), live.CompletingUnit);
            if (Q1Mode == Q1Route.DirectOwnHolder && !ownHolder)
            {
                Q1Count("direct/foreign-holder-falls-back");
                return null;
            }

            if (CheckDirectKeepWindow && !live.Q1Window)
            {
                // Repeat this eligible loader request in an isolated memo, with a real keep window open.
                var control = Q1Shared(live, adoptsPublished: false);
                var observations = new FrontEndTraversalObservations();
                control.OpenProviderWindow(new(pair.T, pair.K!));
                try
                {
                    CollectSharedAlgorithmSummarySeed(r, CreateWalkMemos(control, observations, walk.CompletedContext));
                    if (observations.DependencyAlgorithmSummaryComputations == 0 || control.CompletedProviders!.StagedCount != 0)
                        throw new InvalidOperationException("The keep-window control must walk the root and stage nothing.");
                    Q1Count("direct/keep-window-walk-confirmed");
                }
                finally { control.CloseProviderWindow(); }
            }

            // What the shipped shortcut does for its own class: one checkpoint, the context-use mark, an empty seed.
            Q1Count("direct/taken/" + (ownHolder ? "own-holder" : "foreign-holder"));
            live.ObserveCancellation();
            live.UseContext();
            return new SummarySeed();
        }

        if (!Q1Redirects(pair, Q1Mode)) return null;
        return Q1Mode is Q1Route.RedirectSpeculative or Q1Route.RedirectOwnerFree ? Q1Speculative(pair, walk) : Q1RedirectLive(pair, walk);
    }

    private static SummarySeed Q1RedirectLive(Q1Pair pair, SummaryWalkMemos walk)
    {
        var live = walk.SharedMemo;
        live.ObserveCancellation();
        var summary = GetAlgorithmSummary(pair.C, walk, pair.T!.Context(pair.K!));
        Q1Count("live-redirect/" + live.Q1LastPath);
        if (live.Q1LastPath is "window-refused" or "window-unstorable") Q1Module("live redirect " + live.Q1LastPath);
        if (Q1LivePurity) Q1CheckPurity("live-redirect", pair, summary, live.Q1LastPath);
        return summary.OutputSeed.Clone();
    }

    /// <summary>
    /// The speculative variant: C is computed in a memo and an attempt of its own, so a rejected result leaves nothing
    /// at the live memo's keys and stages nothing in the live attempt. Accepted: a kept or adopted result, whose output
    /// seed is returned and whose live request then runs (it computes, or adopts, the same summary in the live memo).
    /// </summary>
    private static SummarySeed? Q1Speculative(Q1Pair pair, SummaryWalkMemos walk)
    {
        var live = walk.SharedMemo;
        // An adopted root can hide a descendant with an owner that the root seed stripped.
        // The owner-free control needs the products of the cold walk, including that descendant.
        var isolated = Q1Shared(live, adoptsPublished: Q1Mode != Q1Route.RedirectOwnerFree);
        (long Uses, int Independent, int Contextual, int Staged, int Published) LiveState()
            => (live.ContextUses, live.IndependentAlgorithmSummaries?.Count ?? 0, live.ContextualAlgorithmSummaries?.Count ?? 0,
                live.CompletedProviders!.StagedCount, live.PublishedModules!.CompletedProviders.Count);
        var before = LiveState();
        q1Busy = true;
        q1NestedRoute = Q1Route.Existing;
        try
        {
            GetAlgorithmSummary(pair.C, CreateWalkMemos(isolated, null, walk.CompletedContext), pair.T!.Context(pair.K!));
        }
        finally { q1Busy = false; }
        if (before != LiveState()) Q1Finding("SPECULATIVE-ISOLATION", "private walk changed the live memo or attempt");
        Q1Count("speculative/" + isolated.Q1LastPath);
        if (isolated.Q1LastPath is not ("window-kept" or "adopted"))
        {
            Q1Count("speculative/fallback-to-R");
            return null;
        }

        if (Q1Mode == Q1Route.RedirectOwnerFree)
        {
            // Everything the isolated computation produced: the root's summary and every nested body's.
            var produced = (isolated.IndependentAlgorithmSummaries?.Values ?? Enumerable.Empty<AlgorithmSummary>())
                .Concat(isolated.ContextualAlgorithmSummaries?.Values ?? Enumerable.Empty<AlgorithmSummary>());
            if (produced.Any(static summary => Q1Owners(summary).Any()))
            {
                Q1Count("owner-free/fallback-to-R (a seed carries an owner)");
                return null;
            }

            Q1Count("owner-free/accepted");
        }

        return Q1RedirectLive(pair, walk);
    }

    // ── The occurrence map between the two views ────────────────────────────

    private sealed class Q1Views
    {
        public readonly Dictionary<Algorithm, Algorithm> ToC = new(ReferenceEqualityComparer.Instance);
        public readonly HashSet<Algorithm> ROnly = new(ReferenceEqualityComparer.Instance);
        public readonly HashSet<Algorithm> COnly = new(ReferenceEqualityComparer.Instance);
        public readonly HashSet<Algorithm> Shared = new(ReferenceEqualityComparer.Instance);
        public readonly List<string> Issues = [];
        public int DeclarationsDiffer;
        public Algorithm Canonical(Algorithm owner) => ToC.GetValueOrDefault(owner, owner);
    }

    private static readonly Dictionary<Algorithm, Q1Views> q1Views = new(ReferenceEqualityComparer.Instance);

    private static Q1Views Q1ViewsOf(Q1Pair pair)
    {
        if (q1Views.TryGetValue(pair.R, out var known)) return known;
        var views = new Q1Views();
        var seen = new HashSet<(int R, int C)>();
        var pending = new Stack<(object R, object C)>();
        pending.Push((pair.R, pair.C));
        while (pending.TryPop(out var item))
        {
            if (!seen.Add((Q1Id(item.R), Q1Id(item.C)))) continue;
            if (item.R.GetType() != item.C.GetType())
            {
                views.Issues.Add($"node kinds differ: {item.R.GetType().Name} / {item.C.GetType().Name}");
                continue;
            }

            if (item.R is Algorithm r && item.C is Algorithm c)
            {
                if (!views.ToC.TryAdd(r, c))
                    views.Issues.Add($"one resolved body #{Q1Id(r)} maps to several classified bodies");
                if (ReferenceEquals(r, c)) views.Shared.Add(r);
                else
                {
                    views.ROnly.Add(r);
                    views.COnly.Add(c);
                    if (!ReferenceEquals(OpenProviderIdentity.DeclarationOf(r), OpenProviderIdentity.DeclarationOf(c)))
                        views.DeclarationsDiffer++;
                }

                if (r.Properties.Count != c.Properties.Count || !r.Properties.Select(property => property.Name).SequenceEqual(c.Properties.Select(property => property.Name)))
                    views.Issues.Add($"member lists differ at #{Q1Id(r)}");
            }

            for (var index = 0; ; index++)
            {
                var hasR = AstStructuralPreflight.TryGetChild(item.R, index, out var childR);
                var hasC = AstStructuralPreflight.TryGetChild(item.C, index, out var childC);
                if (hasR != hasC) views.Issues.Add($"child counts differ below {item.R.GetType().Name}#{Q1Id(item.R)} at {index}");
                if (!hasR || !hasC) break;
                pending.Push((childR, childC));
            }
        }

        if (views.ToC.Values.Distinct(ReferenceEqualityComparer.Instance).Count() != views.ToC.Count)
            views.Issues.Add("several resolved bodies map to one classified body");
        foreach (var shared in views.Shared) { views.ROnly.Remove(shared); views.COnly.Remove(shared); }
        // A node that is the classified view of one occurrence and also appears in the resolved tree is not separable.
        foreach (var node in views.ROnly)
            if (views.COnly.Contains(node)) views.Issues.Add($"node #{Q1Id(node)} occurs in both views at different positions");
        q1Views.Add(pair.R, views);
        return views;
    }

    private static void Q1CheckPurity(string what, Q1Pair pair, AlgorithmSummary summary, string? path)
    {
        var views = Q1ViewsOf(pair);
        var owners = Q1Owners(summary).ToArray();
        var fromR = owners.Count(views.ROnly.Contains);
        var fromC = owners.Count(views.COnly.Contains);
        Q1Count($"{what}/{path}/" + (fromR > 0 && fromC > 0 ? "mixed-owners" : fromR > 0 ? "R-owned" : fromC > 0 ? "C-owned" : "no-view-owner"));
    }

    // ── Controlled requests ─────────────────────────────────────────────────

    private sealed record Q1Run(AlgorithmSummary Summary, string[] Trace, bool UsedContext, string? Path);

    // Capture the actual table reads. A memo can wrap a table to install provisional views.
    // Replay the union of addresses through both memos, after their independent root walks.
    // Comparing a Selection compares its kind, exact target key and the provider's full declaring chain.
    private static HashSet<(StaticLookupFacts Table, StaticScopeKey Scope)>? q1FactReads;

    internal static void Q1ReadFacts(StaticLookupFacts table, StaticScopeKey key) => q1FactReads?.Add((table, key));

    private static void Q1CompareFacts(SummaryMemo memoR, SummaryMemo memoC, Q1Views views,
        HashSet<(StaticLookupFacts Table, StaticScopeKey Scope)> reads)
    {
        foreach (var (table, scope) in reads)
        {
            var at = table.Context(scope);
            var r = memoR.RequirementContext(at)!.Facts.Facts(scope);
            var c = memoC.RequirementContext(at)!.Facts.Facts(scope);
            if (r is null && c is null) continue;
            Q1Count("oracle/fact-addresses-with-bodies");
            if (r is null || c is null
                || !(ReferenceEquals(r.Body, c.Body) || r.Body is { } body && ReferenceEquals(views.Canonical(body), c.Body))
                || r.Receiver != c.Receiver || r.Open != c.Open || !r.Providers.SequenceEqual(c.Providers)
                || r.RequirementOpen != c.RequirementOpen || r.RequirementReceiver != c.RequirementReceiver
                || r.IsProvisional != c.IsProvisional || !ReferenceEquals(r.Members, c.Members)
                || !ReferenceEquals(r.Parameters, c.Parameters) || !ReferenceEquals(r.UnavailableOpenNames, c.UnavailableOpenNames)
                || !ReferenceEquals(r.AmbiguousOpenNames, c.AmbiguousOpenNames))
                Q1Finding("LOOKUP-FACTS", $"different effective facts at {Q1At(at)}");
            else Q1Count("oracle/provider-slots-at-read-addresses", r.Providers.Length);
        }
    }

    private static Q1Run Q1Request(SummaryMemo memo, CompletedStructureContext holder, Algorithm view, CompletedStructureContext? exact, Q1Route nested = Q1Route.Existing)
    {
        var before = memo.ContextUses;
        var (savedTrace, savedRoute) = (Q1Trace, q1NestedRoute);
        Q1Trace = [];
        q1NestedRoute = nested;
        try
        {
            var summary = GetAlgorithmSummary(view, CreateWalkMemos(memo, null, holder), exact);
            return new(summary, [.. Q1Trace], memo.ContextUses != before, memo.Q1LastPath);
        }
        finally { (Q1Trace, q1NestedRoute) = (savedTrace, savedRoute); }
    }

    /// <summary>A fresh memo with no share: nothing adopted, kept or shortcut (the independent oracle).</summary>
    private static SummaryMemo Q1Unshared(SummaryMemo live) => new(null) { Q1OrdinaryOracle = true, SharedBodies = live.SharedBodies, CancellationToken = live.CancellationToken };

    /// <summary>
    /// A fresh memo under the live resolution's share conditions, with an attempt of its own over the loader's published
    /// entries: it adopts what earlier operations published and stages privately, so nothing reaches the live attempt.
    /// </summary>
    private static SummaryMemo Q1Shared(SummaryMemo live, bool adoptsPublished = true) => new(null)
    {
        SharedBodies = live.SharedBodies, CancellationToken = live.CancellationToken, CompletingUnit = live.CompletingUnit,
        PublishedModules = live.PublishedModules,
        CompletedProviders = adoptsPublished ? live.PublishedModules!.CompletedProviders.BeginAttempt() : new CompletedProviderSummaries().BeginAttempt(),
    };

    private sealed record Q1Body(string Path, Algorithm R, Algorithm C, CompletedStructureContext RParent, CompletedStructureContext CParent,
        CompletedStructureContext RContext, CompletedStructureContext CContext);

    private static void Q1Blocks(object node, List<Algorithm> blocks)
    {
        var pending = new Stack<object>();
        pending.Push(node);
        var seen = new HashSet<object>(ReferenceEqualityComparer.Instance);
        var found = new List<Algorithm>();
        while (pending.TryPop(out var item))
        {
            if (!seen.Add(item)) continue;
            if (item is Expr.AlgorithmExpr block) { found.Add(block.Algorithm); continue; }
            if (item is Algorithm) continue;
            var children = new List<object>();
            for (var index = 0; AstStructuralPreflight.TryGetChild(item, index, out var child); index++) children.Add(child);
            for (var index = children.Count - 1; index >= 0; index--) pending.Push(children[index]);
        }

        blocks.AddRange(found);
    }

    /// <summary>
    /// Every body below the root that a summary walk enters through a property value or an inline block of an output
    /// row, in both views, each with the context the walk gives it (the walk's own child-context rule).
    /// </summary>
    private static void Q1CollectBodies(Q1Pair pair, CompletedStructureContext holder, List<Q1Body> bodies, List<string> issues)
    {
        var pending = new Stack<(string Path, Algorithm R, Algorithm C, CompletedStructureContext RParent, CompletedStructureContext CParent)>();
        var rootR = ChildContext(holder, pair.R);
        var rootC = pair.T!.Context(pair.K!);
        var visited = new HashSet<(int R, int C, int RFacts, int RKey, int CFacts, int CKey)>();
        void Children(string path, Algorithm r, Algorithm c, CompletedStructureContext rContext, CompletedStructureContext cContext)
        {
            if (r is Algorithm.Conditional familyR && c is Algorithm.Conditional familyC)
            {
                for (var index = 0; index < Math.Min(familyR.Branches.Count, familyC.Branches.Count); index++)
                {
                    var (branchR, branchC) = (familyR.Branches[index], familyC.Branches[index]);
                    var contextR = ChildContext(rContext, branchR.Body, branchR.Pattern, familyR.Opens.Count == 0);
                    var contextC = ChildContext(cContext, branchC.Body, branchC.Pattern, familyC.Opens.Count == 0);
                    if (!Q1SameContext(contextR, contextC))
                        issues.Add($"branch context differs at {path}[{index}]: R {Q1At(contextR)} / C {Q1At(contextC)}");
                    Children($"{path}[{index}]", branchR.Body, branchC.Body, contextR, contextC);
                }

                return;
            }

            if (r is not (Algorithm.User or Algorithm.Alias)) return;
            if (r is Algorithm.User { AssignmentDeconstructionTarget: not null }) return;
            for (var index = 0; index < Math.Min(r.Properties.Count, c.Properties.Count); index++)
            {
                var (valueR, valueC) = (r.Properties[index].Value, c.Properties[index].Value);
                if (valueR is Algorithm.User { IsAssignmentDeconstructionSource: true } or Algorithm.User { AssignmentDeconstructionTarget: not null }) continue;
                pending.Push(($"{path}.{r.Properties[index].Name}", valueR, valueC, rContext, cContext));
            }

            var (blocksR, blocksC) = (new List<Algorithm>(), new List<Algorithm>());
            foreach (var row in r.Output) Q1Blocks(row, blocksR);
            foreach (var row in c.Output) Q1Blocks(row, blocksC);
            if (blocksR.Count != blocksC.Count) issues.Add($"inline block counts differ at {path}");
            for (var index = 0; index < Math.Min(blocksR.Count, blocksC.Count); index++)
                pending.Push(($"{path}{{{index}}}", blocksR[index], blocksC[index], rContext, cContext));
        }

        Children("", pair.R, pair.C, rootR, rootC);
        while (pending.TryPop(out var item))
        {
            if (item.R is Algorithm.Builtin) continue;
            var contextR = ChildContext(item.RParent, item.R);
            var contextC = ChildContext(item.CParent, item.C);
            if (!visited.Add((Q1Id(item.R), Q1Id(item.C), Q1Id(contextR.Facts), Q1Id(contextR.Key),
                              Q1Id(contextC.Facts), Q1Id(contextC.Key)))) continue;
            bodies.Add(new(item.Path, item.R, item.C, item.RParent, item.CParent, contextR, contextC));
            Children(item.Path, item.R, item.C, contextR, contextC);
        }
    }

    private static string? Q1SummaryDifference(AlgorithmSummary r, AlgorithmSummary c, Func<Algorithm, Algorithm> canonical)
    {
        var (outputR, outputC) = (Q1Show(r.OutputSeed, canonical), Q1Show(c.OutputSeed));
        if (outputR != outputC) return $"output seed\n      R: {outputR}\n      C: {outputC}";
        if (!r.MemberSeeds.Keys.Order(StringComparer.Ordinal).SequenceEqual(c.MemberSeeds.Keys.Order(StringComparer.Ordinal)))
            return $"member names [{string.Join(',', r.MemberSeeds.Keys)}] / [{string.Join(',', c.MemberSeeds.Keys)}]";
        foreach (var (name, seed) in r.MemberSeeds)
        {
            var (memberR, memberC) = (Q1Show(seed, canonical), Q1Show(c.MemberSeeds[name]));
            if (memberR != memberC) return $"member '{name}'\n      R: {memberR}\n      C: {memberC}";
        }

        return null;
    }

    // ── The comparison at one real request ──────────────────────────────────

    private static void Q1Compare(Q1Pair pair, SummaryWalkMemos walk)
    {
        var live = walk.SharedMemo;
        var holder = walk.CompletedContext;
        var (t, k) = (pair.T!, pair.K!);
        var exact = t.Context(k);
        var views = Q1ViewsOf(pair);
        var kind = pair.InClass ? "in-class" : "outside-class";
        foreach (var issue in views.Issues) Q1Finding($"VIEW-MAP/{kind}", issue);
        if (views.DeclarationsDiffer > 0) Q1Finding($"VIEW-MAP/{kind}", $"{views.DeclarationsDiffer} paired nodes have different declarations");
        if (pair.R.CompletedStructure?.Entry is not null) Q1Note("publication-entry", "R carries a publication entry");
        Func<Algorithm, Algorithm> canonical = views.Canonical;

        // 1. INDEPENDENT FRESH UNSHARED WALKS (the oracles): the ordinary R request and the exact C request.
        var (memoR, memoC) = (Q1Unshared(live), Q1Unshared(live));
        var factReads = new HashSet<(StaticLookupFacts Table, StaticScopeKey Scope)>();
        Q1Run oracleR, oracleC;
        q1FactReads = factReads;
        try
        {
            oracleR = Q1Request(memoR, holder, pair.R, null);
            oracleC = Q1Request(memoC, holder, pair.C, exact);
        }
        finally { q1FactReads = null; }
        Q1CompareFacts(memoR, memoC, views, factReads);
        var (emptyR, emptyC) = (oracleR.Summary.OutputSeed.IsEmpty, oracleC.Summary.OutputSeed.IsEmpty);
        Q1Count($"oracle/{kind}/output-" + (emptyR && emptyC ? "empty-in-both" : emptyR || emptyC ? "empty-in-one" : "nonempty-in-both"));
        if (pair.InClass && !(emptyR && emptyC))
            Q1Finding("CLASS-OUTPUT-NOT-EMPTY", $"R: {Q1Show(oracleR.Summary.OutputSeed, canonical)} C: {Q1Show(oracleC.Summary.OutputSeed)}");
        if (Q1Show(oracleR.Summary.OutputSeed, canonical) != Q1Show(oracleC.Summary.OutputSeed))
            Q1Finding($"OUTPUT-SEED/{kind}", $"R: {Q1Show(oracleR.Summary.OutputSeed, canonical)} C: {Q1Show(oracleC.Summary.OutputSeed)}");
        if (!emptyR || !emptyC)
            Q1Note($"nonempty-output/{kind}", $"R: {Q1Show(oracleR.Summary.OutputSeed)} C: {Q1Show(oracleC.Summary.OutputSeed)}");
        if (oracleR.UsedContext != oracleC.UsedContext)
            Q1Finding($"CONTEXT-USE/{kind}", $"R walk used context: {oracleR.UsedContext}; exact C walk: {oracleC.UsedContext}");
        Q1Count($"oracle/{kind}/context-" + (oracleR.UsedContext ? "used" : "independent"));
        if (!oracleR.Trace.SequenceEqual(oracleC.Trace))
        {
            var at = Enumerable.Range(0, Math.Min(oracleR.Trace.Length, oracleC.Trace.Length)).FirstOrDefault(index => oracleR.Trace[index] != oracleC.Trace[index], -1);
            Q1Finding($"LOOKUP-TRACE/{kind}", $"{oracleR.Trace.Length} / {oracleC.Trace.Length} reads; first difference at {at}: "
                + $"R {(at >= 0 ? oracleR.Trace[at] : "<end>")} C {(at >= 0 ? oracleC.Trace[at] : "<end>")}");
        }

        Q1Count($"oracle/{kind}/trace-reads", oracleR.Trace.Length);
        if (Q1SummaryDifference(oracleR.Summary, oracleC.Summary, canonical) is { } rootDifference)
            Q1Finding($"MEMBER-MAP/{kind}", rootDifference);
        // Raw owner identity (no occurrence map): do the two member maps name different owner objects?
        var rawDiffers = oracleR.Summary.MemberSeeds.Any(member => Q1Show(member.Value) != Q1Show(oracleC.Summary.MemberSeeds.GetValueOrDefault(member.Key) ?? new SummarySeed()));
        Q1Count($"oracle/{kind}/member-owner-identity-" + (rawDiffers ? "differs-by-view" : "identical"));
        var foreignR = Q1Owners(oracleR.Summary).Count(owner => !views.ROnly.Contains(owner) && !views.Shared.Contains(owner));
        var foreignC = Q1Owners(oracleC.Summary).Count(owner => !views.COnly.Contains(owner) && !views.Shared.Contains(owner));
        if (foreignR + foreignC > 0) Q1Finding($"FOREIGN-OWNER/{kind}", $"R walk: {foreignR} owners outside the resolved view; C walk: {foreignC} outside the classified view");

        // 2. EVERY BODY BELOW THE ROOT: the same context, the same summary under the occurrence map.
        var bodies = new List<Q1Body>();
        var issues = new List<string>();
        Q1CollectBodies(pair, holder, bodies, issues);
        foreach (var issue in issues) Q1Finding($"BODY-PAIRING/{kind}", issue);
        Q1Count($"oracle/{kind}/bodies", bodies.Count);
        foreach (var body in bodies)
        {
            if (!Q1SameContext(body.RContext, body.CContext))
            {
                Q1Finding($"CONTEXT-DIVERGENCE/{kind}", $"{body.Path}: R at {Q1At(body.RContext)}, C at {Q1At(body.CContext)}");
                continue;
            }

            var facts = SummaryMemo.SourceOf(body.CContext.Facts).Facts(body.CContext.Key);
            Q1Count($"oracle/{kind}/body-" + (facts is null ? "without-facts" : facts.IsProvisional ? "provisional" : ReferenceEquals(facts.Body, body.C) ? "named-view"
                : ReferenceEquals(facts.Body, body.R) ? "names-resolved-view" : "names-another-view"));
            var summaryR = Q1Request(memoR, body.RParent, body.R, null);
            var summaryC = Q1Request(memoC, body.CParent, body.C, null);
            if (Q1SummaryDifference(summaryR.Summary, summaryC.Summary, canonical) is { } difference)
                Q1Finding($"BODY-SUMMARY/{kind}", $"{body.Path}: {difference}");
        }

        // 3. THE ACTUAL RETURN PATHS, each in a memo of its own under the live share conditions.
        //    E: the existing request first. A: the redirect first. Then the exact member reads a consumer makes.
        var memoE = Q1Shared(live);
        var memoA = Q1Shared(live);
        var existing = Q1Request(memoE, holder, pair.R, null, Q1Route.Existing);
        var redirected = Q1Request(memoA, holder, pair.C, exact, Q1Route.Redirect);
        Q1Count($"paths/{kind}/redirect-first-request/{redirected.Path}");
        if (Q1Show(existing.Summary.OutputSeed, canonical) != Q1Show(redirected.Summary.OutputSeed))
            Q1Finding($"LIVE-OUTPUT/{kind}", $"existing: {Q1Show(existing.Summary.OutputSeed, canonical)} redirect: {Q1Show(redirected.Summary.OutputSeed)}");
        if (Q1Show(existing.Summary.OutputSeed, canonical) != Q1Show(oracleR.Summary.OutputSeed, canonical))
            Q1Finding($"EXISTING-VS-ORACLE/{kind}", $"existing: {Q1Show(existing.Summary.OutputSeed, canonical)} oracle: {Q1Show(oracleR.Summary.OutputSeed, canonical)}");
        if (existing.UsedContext != redirected.UsedContext)
            Q1Note($"context-use-differs/{kind}", $"existing request used context: {existing.UsedContext} ({existing.Path}); redirect: {redirected.UsedContext} ({redirected.Path})");
        if (Q1SummaryDifference(redirected.Summary, oracleC.Summary, static owner => owner) is { } impure)
            Q1Finding($"REDIRECT-VS-ORACLE/{kind}", impure);

        var unit = live.CompletingUnit!;
        var reads = new List<(string Path, Algorithm C, CompletedStructureContext At, bool Own)> { ("", pair.C, exact, false) };
        if (unit.Facts(k) is not null) reads.Add(("", pair.C, unit.Context(k), true));
        foreach (var body in bodies)
        {
            if (body.C is Algorithm.Builtin) continue;
            reads.Add((body.Path, body.C, body.CContext, false));
            if (body.CContext.Facts is CompletedStaticStructures && unit.Facts(body.CContext.Key) is not null) reads.Add((body.Path, body.C, unit.Context(body.CContext.Key), true));
        }

        foreach (var read in reads)
        {
            var where = read.Own ? "unit" : "table";
            var pure = Q1Request(memoC, holder, read.C, read.At).Summary;
            var afterExisting = Q1Request(memoE, holder, read.C, read.At);
            var afterRedirect = Q1Request(memoA, holder, read.C, read.At);
            var ownersE = Q1Owners(afterExisting.Summary).ToArray();
            var resolvedOwned = ownersE.Any(views.ROnly.Contains);
            Q1Count($"paths/{kind}/exact-read-after-existing/{where}/{afterExisting.Path}/" + (resolvedOwned ? "returns-R-owned" : "C-owned-or-ownerless"));
            Q1Count($"paths/{kind}/exact-read-after-redirect/{where}/{afterRedirect.Path}/"
                + (Q1Owners(afterRedirect.Summary).Any(views.ROnly.Contains) ? "returns-R-owned" : "C-owned-or-ownerless"));
            if (Q1SummaryDifference(afterRedirect.Summary, pure, static owner => owner) is { } redirectDifference)
                Q1Finding($"READ-AFTER-REDIRECT/{kind}", $"{read.Path} ({where}): {redirectDifference}");
            // Under the occurrence map the existing memo's answer must still be the classified view's own.
            if (Q1SummaryDifference(afterExisting.Summary, pure, canonical) is { } mappedDifference)
                Q1Finding($"READ-AFTER-EXISTING-MAPPED/{kind}", $"{read.Path} ({where}): {mappedDifference}");
            if (Q1SummaryDifference(afterExisting.Summary, pure, static owner => owner) is { } rawDifference)
                Q1Note($"exact-read-returns-resolved-owners/{kind}", $"{read.Path} ({where}, {afterExisting.Path}): {rawDifference}");
        }

        Q1Count($"paths/{kind}/staged-after-existing", memoE.CompletedProviders!.StagedCount);
        Q1Count($"paths/{kind}/staged-after-redirect", memoA.CompletedProviders!.StagedCount);

        // 4. CONTROLS (Q2): what an exact C request returns from a memo that already holds resolved-view results.
        //    P: the whole resolved root first (a contextual hit, before any window). D: one resolved member first
        //    (the window computes, is tainted, keeps nothing, and still returns).
        var memoP = Q1Shared(live, adoptsPublished: false);
        var primedRoot = Q1Request(memoP, holder, pair.R, null, Q1Route.Existing);
        var opensBefore = memoP.Q1Opens;
        var hit = Q1Request(memoP, holder, pair.C, exact);
        Q1Count($"control/{kind}/root-primed/{hit.Path}/" + (ReferenceEquals(hit.Summary, primedRoot.Summary) ? "same-object-as-R-summary" : "another-object")
            + (memoP.Q1Opens == opensBefore ? "/no-window" : "/window") + $"/staged-{memoP.CompletedProviders!.StagedCount}");
        foreach (var body in bodies.Where(body => body.Path.Count(static c => c is '.' or '{' or '[') == 1).Take(3))
        {
            var memoD = Q1Shared(live, adoptsPublished: false);
            var member = Q1Request(memoD, body.RParent, body.R, null, Q1Route.Existing);
            var refused = Q1Request(memoD, holder, pair.C, exact);
            var owners = Q1Owners(refused.Summary).ToArray();
            Q1Count($"control/{kind}/member-primed({member.Path})/{refused.Path}/taints-{(memoD.Q1Taints > 0 ? "some" : "none")}/staged-{memoD.CompletedProviders!.StagedCount}/"
                + (owners.Any(views.ROnly.Contains) ? "returns-R-owned" : "C-owned-or-ownerless"));
            if (!refused.Summary.OutputSeed.IsEmpty && pair.InClass) Q1Finding("CONTROL-OUTPUT-NOT-EMPTY", body.Path);
        }
    }

    private static void Q1Count(string key, int amount) => Q1Census[key] = Q1Census.GetValueOrDefault(key) + amount;

    private static void Q1Path(SummaryWalkMemos memos, Algorithm algorithm, CompletedStructureContext? exactContext, CompletedStructureContext context,
        string path, AlgorithmSummary result)
    {
        var memo = memos.SharedMemo;
        memo.Q1LastPath = path;
        if (q1Busy) return;
        Q1Paths[path] = Q1Paths.GetValueOrDefault(path) + 1;
        if (exactContext is not null && memo.PublishedModules?.HasCompleted(algorithm) == true)
        {
            // An EXACT request for a resolved module view: a second way the resolved view enters a live memo.
            Q1Count("live/exact-request-for-a-resolved-module-view/" + path);
            Q1Note("exact-request-for-a-resolved-module-view", $"{path} at {Q1At(context)}");
        }

        if (!Q1LivePurity || exactContext is null || q1Views.Count == 0) return;
        foreach (var views in q1Views.Values)
        {
            if (!views.COnly.Contains(algorithm)) continue;
            var owners = Q1Owners(result).ToArray();
            var resolvedOwned = owners.Any(views.ROnly.Contains);
            Q1Count($"live/exact-read-of-a-classified-body/{Q1Mode}/{(Q1CaseInClass ? "class" : "outside")}/{path}/" + (resolvedOwned ? "returns-R-owned" : "C-owned-or-ownerless"));
            if (Q1CaseInClass)
            {
                q1Busy = true;
                try
                {
                    var oracle = Q1Request(Q1Unshared(memo), memos.CompletedContext, algorithm, exactContext);
                    Func<Algorithm, Algorithm> map = Q1Mode == Q1Route.Existing ? views.Canonical : static owner => owner;
                    if (Q1SummaryDifference(result, oracle.Summary, map) is { } difference)
                        Q1Finding("LIVE-EXACT-READ", $"{Q1Mode}/{path}: {difference}");
                }
                finally { q1Busy = false; }
            }
            if (resolvedOwned && Q1CaseInClass && Q1Mode != Q1Route.Existing) Q1Module($"{Q1Mode}: exact read returns R-owned ({path})");
            break;
        }
    }
}
