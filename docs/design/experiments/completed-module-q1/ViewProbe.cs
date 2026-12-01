// View-specific memo experiment (December 1, 2026), compiled only in the reproduction script's temporary tree. The
// summary memo keys a contextual result by facts and scope key, never by view (SummaryMemo.ContextualAlgorithmSummaries).
// A walk of a completed module's resolved view R therefore leaves results that a later exact request for its classified
// view C receives (Q1), and the reference they carry is bound by R's node while the requirement names C's: one more
// footprint membership for every settlement that reaches it (the limits experiment). The decision brief lists two ways to
// remove that at its source, and this file builds both beside production:
//   APART  the contextual entries of the two views are kept apart: an entry answers only the body it was computed for.
//   BIND   a contextual hit computed for the other view of a registered module is answered with every owner it names
//          replaced by the requested view's, through the occurrence map of the pair (the structural pairing Q1 checked).
// Production's window bookkeeping sees the stored entry in every mode. Nothing here is a production design.
using System.Diagnostics.CodeAnalysis;

namespace KatLang;

internal static partial class PropertyDependencyGraphBuilder
{
    internal enum Q1MemoMode
    {
        /// <summary>The shipped memo: one contextual entry per facts and scope key, whichever view computed it.</summary>
        Production,

        /// <summary>One contextual entry per facts, scope key and body: the two views of a module never share one.</summary>
        Apart,

        /// <summary>
        /// Production's entries; a hit computed for the other view of a registered module is rebound to the requested one
        /// through the occurrence map of THAT module's pair, and each stored summary and seed is rebound once, so the
        /// rebound copies share parts exactly as the stored ones do.
        /// </summary>
        Bind,

        /// <summary>As <see cref="Bind"/>, through the union of every registered pair's map (a nested module's pair included).</summary>
        BindUnion,

        /// <summary>As <see cref="Bind"/>, with fresh copies at every hit: a part two rebound summaries share is copied twice.</summary>
        BindFresh,
    }

    /// <summary>
    /// The memo of the next run. The probe sets it per arm; a scratch build of the test project starts with the memo
    /// named by the environment variable <c>Q1_MEMO</c> (the compatibility runs), production otherwise.
    /// </summary>
    internal static Q1MemoMode Q1Memo = Enum.TryParse<Q1MemoMode>(Environment.GetEnvironmentVariable("Q1_MEMO"), out var memo) ? memo : Q1MemoMode.Production;

    /// <summary>Record which body computed each contextual entry, and count every hit by its relation to the request.</summary>
    internal static bool Q1ViewCensus;

    /// <summary>Compare every rebound hit (Bind) with the requested view's own summary from a fresh memo without the share.</summary>
    internal static bool Q1BindOracle;

    private static bool q1InBindOracle;

    private static bool Q1Bookkeeping => Q1Memo is not (Q1MemoMode.Production or Q1MemoMode.Apart) || Q1ViewCensus;

    // ── The memo's contextual reads and writes (instrument.py routes every one of them here) ──

    internal static bool Q1ContextualHit(SummaryWalkMemos memos, Dictionary<(StaticLookupFacts Facts, StaticScopeKey Key), AlgorithmSummary> cache,
        (StaticLookupFacts Facts, StaticScopeKey Key) key, Algorithm algorithm, CompletedStructureContext context,
        [MaybeNullWhen(false)] out AlgorithmSummary result, [MaybeNullWhen(false)] out AlgorithmSummary stored)
    {
        var memo = memos.SharedMemo;
        // A fresh ordinary-walk oracle must never consult the candidate's view keys or maps.
        if (memo.Q1OrdinaryOracle)
        {
            var found = cache.TryGetValue(key, out stored);
            result = stored;
            return found;
        }

        if (Q1Memo == Q1MemoMode.Apart)
        {
            if (memo.Q1ByView?.TryGetValue(new(key.Facts, key.Key, algorithm), out stored) == true)
            {
                result = stored;
                if (Q1ViewCensus) Q1Count("views/hit/own-view");
                return true;
            }

            // What production would have answered here: an entry another body computed at the same key.
            if (Q1ViewCensus && memo.Q1ComputedFor?.TryGetValue(key, out var other) == true)
                Q1Count("views/apart/miss-where-production-hits/" + Q1Relation(memo, other, algorithm, out _, out _));
            result = stored = null;
            return false;
        }

        if (!cache.TryGetValue(key, out stored))
        {
            result = null;
            return false;
        }

        result = stored;
        if (!Q1Bookkeeping) return true;
        if (memo.Q1ComputedFor?.TryGetValue(key, out var computedFor) != true || ReferenceEquals(computedFor, algorithm))
        {
            if (Q1ViewCensus) Q1Count("views/hit/own-view");
            return true;
        }

        var relation = Q1Relation(memo, computedFor, algorithm, out var map, out var rebinding);
        if (Q1ViewCensus) Q1Count($"views/hit/{Q1Memo}/{relation}");
        if (Q1Memo is Q1MemoMode.Bind or Q1MemoMode.BindUnion or Q1MemoMode.BindFresh && map is not null)
        {
            result = Q1Rebind(stored, map, rebinding);
            if (Q1BindOracle && !q1InBindOracle) Q1CheckRebound(memos, algorithm, context, result, relation);
        }

        return true;
    }

    internal static void Q1ContextualStore(SummaryMemo memo, Dictionary<(StaticLookupFacts Facts, StaticScopeKey Key), AlgorithmSummary> cache,
        (StaticLookupFacts Facts, StaticScopeKey Key) key, Algorithm algorithm, AlgorithmSummary value)
    {
        if (memo.Q1OrdinaryOracle)
        {
            cache[key] = value;
            return;
        }
        if (Q1ViewCensus || Q1Memo is Q1MemoMode.Bind or Q1MemoMode.BindUnion or Q1MemoMode.BindFresh)
            (memo.Q1ComputedFor ??= new())[key] = algorithm;
        // Apart keeps its entries in its own memo only, as a memo keyed by the body would.
        if (Q1Memo == Q1MemoMode.Apart) (memo.Q1ByView ??= new())[new(key.Facts, key.Key, algorithm)] = value;
        else cache[key] = value;
    }

    /// <summary>Apart's memo key: production's facts and scope key, and the body by reference.</summary>
    internal readonly struct Q1ViewKey(StaticLookupFacts facts, StaticScopeKey key, Algorithm body) : IEquatable<Q1ViewKey>
    {
        private readonly (StaticLookupFacts Facts, StaticScopeKey Key) _context = (facts, key);
        private readonly Algorithm _body = body;
        public bool Equals(Q1ViewKey other) => ReferenceEquals(_body, other._body) && _context.Equals(other._context);
        public override bool Equals(object? obj) => obj is Q1ViewKey other && Equals(other);
        public override int GetHashCode() => HashCode.Combine(_context, System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(_body));
    }

    // ── The occurrence maps of the registered pairs (resolved view to classified view, node by node) ──

    /// <summary>
    /// Rebound summaries and seeds, by the stored object: each is rebound once per map. One per memo, map and direction,
    /// held weakly by the memo (<see cref="q1Rebindings"/>), so it lives exactly as long as the entries it rebinds.
    /// </summary>
    private sealed class Q1Rebinding
    {
        public readonly Dictionary<SummarySeed, SummarySeed> Seeds = new(ReferenceEqualityComparer.Instance);
        public readonly Dictionary<AlgorithmSummary, AlgorithmSummary> Summaries = new(ReferenceEqualityComparer.Instance);
    }

    /// <summary>One registered pair: its occurrence map (Q1ViewsOf) and the inverse map.</summary>
    private sealed class Q1PairMap(Q1Views views)
    {
        public readonly Q1Views Views = views;
        public readonly Dictionary<Algorithm, Algorithm> ToResolved = new(ReferenceEqualityComparer.Instance);
    }

    // The rebindings of each memo, by map (a pair, or null for the union) and direction.
    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<SummaryMemo, Dictionary<(Q1PairMap? Pair, bool ToClassified), Q1Rebinding>> q1Rebindings = new();

    private static Q1Rebinding Q1RebindingOf(SummaryMemo memo, Q1PairMap? pair, bool toClassified)
    {
        var rebindings = q1Rebindings.GetValue(memo, static _ => new());
        if (!rebindings.TryGetValue((pair, toClassified), out var rebinding)) rebindings[(pair, toClassified)] = rebinding = new();
        return rebinding;
    }

    private static readonly HashSet<Algorithm> q1MappedRoots = new(ReferenceEqualityComparer.Instance);
    private static readonly Dictionary<Algorithm, List<Q1PairMap>> q1PairsByNode = new(ReferenceEqualityComparer.Instance);
    // BindUnion: every pair's nodes in one map; a node two pairs map differently is in neither.
    private static readonly Dictionary<Algorithm, Algorithm> q1UnionToClassified = new(ReferenceEqualityComparer.Instance);
    private static readonly Dictionary<Algorithm, Algorithm> q1UnionToResolved = new(ReferenceEqualityComparer.Instance);
    private static readonly HashSet<Algorithm> q1UnionAmbiguous = new(ReferenceEqualityComparer.Instance);

    /// <summary>How often each return path of a live summary request was taken in the run (kept, adopted, …).</summary>
    internal static readonly SortedDictionary<string, long> Q1Paths = new(StringComparer.Ordinal);

    internal static void Q1ViewReset()
    {
        q1MappedRoots.Clear();
        q1PairsByNode.Clear();
        q1UnionToClassified.Clear();
        q1UnionToResolved.Clear();
        q1UnionAmbiguous.Clear();
        Q1Footprints.Clear();
        Q1Paths.Clear();
        q1InBindOracle = false;
    }

    private static void Q1EnsureViewMaps(ModuleUnitRegistry? registry)
    {
        if (registry is null) return;
        foreach (var (resolved, classified) in registry.Q1ExposurePairs)
        {
            if (!q1MappedRoots.Add(resolved)) continue;
            if (resolved is not Algorithm.User root)
            {
                Q1Count("views/map/registered-root-not-user");
                continue;
            }

            var views = Q1ViewsOf(new Q1Pair(root, classified, null, null, false, null));
            if (views.Issues.Count > 0) Q1Count("views/map/pairs-with-pairing-issues");
            var pair = new Q1PairMap(views);
            foreach (var (r, c) in views.ToC)
            {
                if (ReferenceEquals(r, c)) continue;
                if (!pair.ToResolved.TryAdd(c, r)) Q1Count("views/map/classified-node-of-two-resolved-nodes");
                foreach (var node in new[] { r, c })
                {
                    if (!q1PairsByNode.TryGetValue(node, out var pairs)) q1PairsByNode[node] = pairs = [];
                    pairs.Add(pair);
                }

                Q1UnionNode(q1UnionToClassified, r, c);
                Q1UnionNode(q1UnionToResolved, c, r);
            }
        }
    }

    private static void Q1UnionNode(Dictionary<Algorithm, Algorithm> map, Algorithm from, Algorithm to)
    {
        if (q1UnionAmbiguous.Contains(from)) return;
        if (map.TryGetValue(from, out var known) && !ReferenceEquals(known, to))
        {
            map.Remove(from);
            q1UnionAmbiguous.Add(from);
            Q1Count("views/map/union-node-two-pairs-map-differently");
            return;
        }

        map[from] = to;
    }

    /// <summary>
    /// How the body an entry was computed for relates to the requested body, and the owner map that rebinds it with its
    /// rebinding cache (none for <see cref="Q1MemoMode.BindFresh"/>): the map of the first registered pair whose two views
    /// hold the two bodies at one position, or the union map for <see cref="Q1MemoMode.BindUnion"/>.
    /// </summary>
    private static string Q1Relation(SummaryMemo memo, Algorithm computedFor, Algorithm requested, out Func<Algorithm, Algorithm>? map,
        out Q1Rebinding? rebinding)
    {
        Q1EnsureViewMaps(memo.PublishedModules);
        (map, rebinding) = (null, null);
        if (!q1PairsByNode.TryGetValue(computedFor, out var pairs)) return "another-body";
        var matching = pairs.Where(pair => pair.Views.ToC.TryGetValue(computedFor, out var c) && !ReferenceEquals(c, computedFor) && ReferenceEquals(c, requested)
            || pair.ToResolved.TryGetValue(computedFor, out var r) && ReferenceEquals(r, requested)).ToArray();
        if (matching.Length == 0) return "another-body";
        if (matching.Length > 1 && Q1ViewCensus) Q1Count("views/map/hit-held-by-several-pairs");
        var chosen = matching[0];
        var toClassified = chosen.Views.ToC.TryGetValue(computedFor, out var classified) && ReferenceEquals(classified, requested);
        if (Q1Memo == Q1MemoMode.BindUnion)
        {
            var union = toClassified ? q1UnionToClassified : q1UnionToResolved;
            map = owner => union.GetValueOrDefault(owner, owner);
            rebinding = Q1RebindingOf(memo, null, toClassified);
        }
        else
        {
            var own = toClassified ? chosen.Views.ToC : chosen.ToResolved;
            map = owner => own.GetValueOrDefault(owner, owner);
            rebinding = Q1Memo == Q1MemoMode.BindFresh ? null : Q1RebindingOf(memo, chosen, toClassified);
        }

        return toClassified ? "resolved-entry-for-classified-request" : "classified-entry-for-resolved-request";
    }

    private static AlgorithmSummary Q1Rebind(AlgorithmSummary stored, Func<Algorithm, Algorithm> map, Q1Rebinding? rebinding)
    {
        if (rebinding is not null && rebinding.Summaries.TryGetValue(stored, out var known)) return known;
        var copies = rebinding?.Seeds ?? new Dictionary<SummarySeed, SummarySeed>(ReferenceEqualityComparer.Instance);
        var output = stored.OutputSeed.Q1Rebound(map, copies);
        AlgorithmSummary result;
        if (stored.MemberSeeds.Count == 0) result = new AlgorithmSummary(output, AlgorithmSummary.NoMembers);
        else
        {
            var members = new Dictionary<string, SummarySeed>(stored.MemberSeeds.Count, StringComparer.Ordinal);
            foreach (var (name, seed) in stored.MemberSeeds) members.Add(name, seed.Q1Rebound(map, copies));
            result = new AlgorithmSummary(output, members);
        }

        rebinding?.Summaries.Add(stored, result);
        return result;
    }

    /// <summary>
    /// The rebound hit against the requested body's own summary at the same context, computed in a fresh memo without the
    /// share (owners compared by identity, references with their origins, paths, selections and bound owners).
    /// </summary>
    private static void Q1CheckRebound(SummaryWalkMemos memos, Algorithm requested, CompletedStructureContext context, AlgorithmSummary rebound, string relation)
    {
        var (savedBusy, savedOracle) = (q1Busy, q1InBindOracle);
        q1Busy = true;
        q1InBindOracle = true;
        try
        {
            var oracle = Q1Request(Q1Unshared(memos.SharedMemo), memos.CompletedContext, requested, context);
            if (Q1SummaryDifference(rebound, oracle.Summary, static owner => owner) is { } difference)
                Q1Finding("BIND-REBOUND-VS-OWN-SUMMARY", $"{relation}: {difference}");
            else Q1Count("views/bind/rebound-equals-own-summary/" + relation);
        }
        finally { (q1Busy, q1InBindOracle) = (savedBusy, savedOracle); }
    }

    // ── Footprints: the bound-owner memberships settlements read, per materialization (-1: the eager parse) ──

    internal sealed class Q1FootprintCounts
    {
        /// <summary>Memberships a settlement read from its site with the owner among its bound owners.</summary>
        public long Present;

        /// <summary>Memberships read with the owner not among them: the owner is then looked up on the site's chain.</summary>
        public long Absent;

        /// <summary>Of those, owners found on no level of the chain (an off-chain owner: nothing is charged for it).</summary>
        public long Missing;

        /// <summary>Settlements that read a seventeenth membership and are kept for their exact bound owners only.</summary>
        public long Overflows;

        public override string ToString() => $"memberships present {Present}, absent {Absent} (off-chain {Missing}); footprint overflows {Overflows}";
    }

    internal static readonly SortedDictionary<int, Q1FootprintCounts> Q1Footprints = new();

    private static Q1FootprintCounts Q1FootprintOf()
    {
        var index = Q1Materializations - 1;
        if (!Q1Footprints.TryGetValue(index, out var counts)) Q1Footprints[index] = counts = new();
        return counts;
    }

    internal static void Q1MembershipRead(bool present)
    {
        var counts = Q1FootprintOf();
        if (present) counts.Present++;
        else counts.Absent++;
    }

    internal static void Q1MissingOwnerRead() => Q1FootprintOf().Missing++;

    internal static void Q1FootprintOverflow() => Q1FootprintOf().Overflows++;
}
