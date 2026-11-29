using System.Text;
using Xunit.Abstractions;
using static KatLang.PropertyDependencyGraphBuilder;

namespace KatLang.Tests;

/// <summary>
/// SELF-READING MEMBERS (November 28 2026; C# exposure implementation only — no classification, requirement, diagnostic
/// kind, value or Lean rule changes). A member that reads itself, <c>P(i) = P(i) + P(i - 1) + p(i)</c>, forms a component
/// of its own, and the member solve evaluates it twice: first with its own seed still empty, then over the seed that first
/// evaluation made. The second evaluation copied every seed it read into a new flat seed and folded what they held, and its
/// change test folded the member's first seed, the share that held its predecessor, to find it equal: three passes over
/// the member's width, K² / 2 entries each over K members (363.5 MB at K = 2,000 in the self-reads control). That later
/// evaluation now takes the member's own seed folded where the copied union provably equals it: the base reads only
/// members of the level and carries no reference of its own, the own seed holds the base's requirements, and every other
/// seed it reads is the one its share took, a read of the expansion that produced it, or its first part, in an order that
/// writes the same references. The own seed is folded in place exactly where the copied change test folded it, and the
/// member takes a new seed over its sets.
/// Oracle: the solve as before (<see cref="PropertyDependencyGraphBuilder.SelfReadingMembersCopiedForTesting"/>), compared
/// by every member's content with its references IN ORDER and its whole part structure, published metadata, diagnostics,
/// the checkpoint sequence, static work, settlement frames and deterministic counters, never time.
/// <para>RESERVED UNIONS (November 29 2026; implementation only): that fold united a wide predecessor into the one entry of
/// its share's delta, doubling the storage from three slots. Each own-set union into a smaller nonempty set now reserves the
/// union's width first; the reserved-union tests pin the published storage against the ordinary union replayed.</para>
/// </summary>
public sealed class SelfReadingMemberTests(ITestOutputHelper output)
{
    // ── Harness ─────────────────────────────────────────────────────────────

    private static T With<T>(AsyncLocal<bool> seam, Func<T> work)
    {
        var previous = seam.Value;
        seam.Value = true;
        try { return work(); }
        finally { seam.Value = previous; }
    }

    /// <summary>The member solve before SELF-READING MEMBERS.</summary>
    private static T AsBefore<T>(Func<T> work) => With(SelfReadingMembersCopiedForTesting, work);

    /// <summary>The former first-in, first-out schedule (MIXED-CYCLE SCHEDULE's oracle), or the ranked one.</summary>
    private static T Scheduled<T>(bool discoveryOrder, Func<T> work)
        => discoveryOrder ? With(MemberSolveInDiscoveryOrderForTesting, work) : work();

    private sealed record Observed(string Diagnostics, string Metadata, FrontEndTraversalObservations Observations, ulong Sequence);

    /// <summary>A parse with its ordered diagnostics, published metadata, counters and the sequence of every checkpoint kind.</summary>
    private static Observed Parse(string source)
    {
        var sequence = 14695981039346656037UL;
        var observations = new FrontEndTraversalObservations
        {
            CheckpointReached = (kind, _) => sequence = (sequence ^ ((ulong)kind + 1)) * 1099511628211UL,
        };
        var parsed = Parser.ParseObserved(source, options: null, observations);
        var diagnostics = string.Join("\n", parsed.Diagnostics.Select(d => $"{d.Code}/{d.Severity}@{d.Span}: {d.Message}"));
        return new(diagnostics, ExposureSettlementFrameChargeTests.Metadata(parsed.Root), observations, sequence);
    }

    /// <summary>The static work the exposure pass charges the operation's ledger.</summary>
    private static long Work(string source)
    {
        var (resolved, ledger, _) = ExposureSettlementFrameChargeTests.Resolved(source);
        var before = ledger.WorkCharged;
        _ = PropertyExposureResolver.Resolve(resolved);
        return ledger.WorkCharged - before;
    }

    /// <summary>The summary memo of a standalone summary build of <paramref name="root"/>.</summary>
    private static SummaryMemo Memo(Algorithm root)
    {
        var memo = StandaloneSummaries.MemoFor(root);
        BuildSummaries(root, AnalyzedStaticStructures.ForBoundAst(root), memo);
        return memo;
    }

    private static IEnumerable<AlgorithmSummary> AllSummaries(SummaryMemo memo)
        => (memo.IndependentAlgorithmSummaries?.Values ?? Enumerable.Empty<AlgorithmSummary>())
            .Concat(memo.ContextualAlgorithmSummaries?.Values ?? Enumerable.Empty<AlgorithmSummary>());

    /// <summary>The member seeds of the one summary that declares <paramref name="member"/>.</summary>
    private static IReadOnlyDictionary<string, SummarySeed> MembersOf(SummaryMemo memo, string member)
        => Assert.Single(AllSummaries(memo), summary => summary.MemberSeeds.ContainsKey(member)).MemberSeeds;

    /// <summary>Every summary of <paramref name="root"/> in production and in the solve as before, paired.</summary>
    private static List<(string Where, SummarySeed Production, SummarySeed AsBefore)> Summaries(Algorithm root, bool discoveryOrder)
    {
        var production = Scheduled(discoveryOrder, () => Memo(root));
        var expected = Scheduled(discoveryOrder, () => AsBefore(() => Memo(root)));
        var pairs = new List<(string, SummarySeed, SummarySeed)>();
        void Add(string where, AlgorithmSummary left, AlgorithmSummary right)
        {
            pairs.Add((where + " output", left.OutputSeed, right.OutputSeed));
            Assert.Equal(right.MemberSeeds.Count, left.MemberSeeds.Count);
            foreach (var (name, seed) in right.MemberSeeds)
                pairs.Add((where + " member " + name, left.MemberSeeds[name], seed));
        }

        Assert.Equal(expected.IndependentAlgorithmSummaries?.Count ?? 0, production.IndependentAlgorithmSummaries?.Count ?? 0);
        Assert.Equal(expected.ContextualAlgorithmSummaries?.Count ?? 0, production.ContextualAlgorithmSummaries?.Count ?? 0);
        foreach (var (algorithm, summary) in expected.IndependentAlgorithmSummaries ?? [])
            Add("independent", production.IndependentAlgorithmSummaries![algorithm], summary);
        foreach (var (key, summary) in expected.ContextualAlgorithmSummaries ?? [])
            Add("contextual", production.ContextualAlgorithmSummaries![key], summary);
        return pairs;
    }

    /// <summary>
    /// Two seeds hold the same content — the same required names, visible names and owner-qualified parameters, and the
    /// same references, each with its origin, path, bound owners and selection, in the SAME order — and the same whole
    /// part structure.
    /// </summary>
    private static void AssertSameContentOrderAndShape(SummarySeed production, SummarySeed expected, string where)
    {
        Assert.True(MixedCycleOrderedHoldingTests.Structure(expected) == MixedCycleOrderedHoldingTests.Structure(production),
            $"{where}: {MixedCycleOrderedHoldingTests.Structure(expected)} -> {MixedCycleOrderedHoldingTests.Structure(production)}");
        production = production.Clone();
        expected = expected.Clone();
        Assert.True(expected.RequiredAncestorOwnedParameterNames.SetEquals(production.RequiredAncestorOwnedParameterNames), where);
        Assert.True(expected.VisiblePropertyDependencyNames.SetEquals(production.VisiblePropertyDependencyNames), where);
        Assert.True(expected.OwnerQualifiedParameters.SetEquals(production.OwnerQualifiedParameters), where);
        // The content key carries the reference's bound owners.
        static (string, object?, object?, bool, PendingSelection?) Identity(SummaryReference reference)
            => reference is PendingReference anchored
                ? (anchored.ContentKey, anchored.Origin.Facts, anchored.Origin.Key, anchored.OpenPath, anchored.Selection)
                : (reference.ContentKey, null, null, false, null);
        Assert.True(expected.PendingReferences.Select(Identity).SequenceEqual(production.PendingReferences.Select(Identity)), where);
    }

    /// <summary>
    /// Production agrees with the solve as before, under the same schedule, on the outcome, the schedule, the checkpoint
    /// sequence, the settlement frames, part work, level evaluations and navigation, the static work, every decision of
    /// the other member-solve routes, and every summary in content, reference order and part structure.
    /// </summary>
    private static (Observed Production, Observed AsBefore) AssertSameOutcome(string source, bool discoveryOrder = false)
    {
        var production = Scheduled(discoveryOrder, () => Parse(source));
        Assert.Equal("", production.Diagnostics);
        var expected = Scheduled(discoveryOrder, () => AsBefore(() => Parse(source)));
        Assert.Equal(expected.Diagnostics, production.Diagnostics);
        Assert.Equal(expected.Metadata, production.Metadata);
        Assert.Equal(expected.Sequence, production.Sequence);
        var (p, e) = (production.Observations, expected.Observations);
        Assert.Equal(e.SummaryMemberEvaluations, p.SummaryMemberEvaluations);
        Assert.Equal(e.SummaryMemberReaderNotifications, p.SummaryMemberReaderNotifications);
        Assert.Equal(e.CancellationCheckpointsOf(FrontEndCancellationCheckpoint.SummaryChannel),
            p.CancellationCheckpointsOf(FrontEndCancellationCheckpoint.SummaryChannel));
        Assert.Equal(e.RequiredAncestorSettlementFrames, p.RequiredAncestorSettlementFrames);
        Assert.Equal(e.SettlementSeedPartWork, p.SettlementSeedPartWork);
        Assert.Equal(e.RequiredAncestorLevelEvaluations, p.RequiredAncestorLevelEvaluations);
        Assert.Equal(e.RequiredAncestorReaderNotifications, p.RequiredAncestorReaderNotifications);
        Assert.Equal(e.MemberNavigationFolds, p.MemberNavigationFolds);
        Assert.Equal(e.MemberNavigationEntriesRead, p.MemberNavigationEntriesRead);
        Assert.Equal(e.SummaryMemberExpansionHeldParts, p.SummaryMemberExpansionHeldParts);
        Assert.Equal(e.MemberEntriesCopied, p.MemberEntriesCopied);
        Assert.Equal(e.MemberBudgetFoldEntries, p.MemberBudgetFoldEntries);
        Assert.Equal(e.SummaryMemberShareFolds, p.SummaryMemberShareFolds);
        Assert.Equal(e.SummaryMemberPathShares, p.SummaryMemberPathShares);
        Assert.Equal(e.SummaryMemberCompleteSeeds, p.SummaryMemberCompleteSeeds);
        Assert.Equal(e.SummaryMemberDominatingReads, p.SummaryMemberDominatingReads);
        Assert.Equal(e.SummaryMemberOrderedHolders, p.SummaryMemberOrderedHolders);
        Assert.Equal(e.SummaryMemberOrderedFoldEntries, p.SummaryMemberOrderedFoldEntries);
        Assert.Equal(e.SummaryMemberChangeTestsWithoutFold, p.SummaryMemberChangeTestsWithoutFold);
        Assert.Equal(e.SummaryMemberKeptHoldersWithoutFold, p.SummaryMemberKeptHoldersWithoutFold);
        Assert.Equal(e.DependencyAlgorithmSummaryComputations, p.DependencyAlgorithmSummaryComputations);
        Assert.Equal(0, e.SummaryMemberSelfDominatingReads);
        Assert.Equal(0, e.SummaryMemberSelfReadFolds);
        Assert.Equal(0, e.SummaryMemberSelfReadCopies);
        Assert.Equal(Scheduled(discoveryOrder, () => AsBefore(() => Work(source))), Scheduled(discoveryOrder, () => Work(source)));
        Assert.InRange(p.SummaryMemberExpansions, 0, e.SummaryMemberExpansions);
        Assert.Equal(e.SummaryMemberExpansions, p.SummaryMemberExpansions + p.SummaryMemberSelfDominatingReads);
        Assert.InRange(p.SummaryMemberSelfReadFolds, 0, p.SummaryMemberSelfDominatingReads);
        var root = SourceProvenance.ParseValid(source).Root;
        foreach (var (where, left, right) in Summaries(root, discoveryOrder))
            AssertSameContentOrderAndShape(left, right, where);
        return (production, expected);
    }

    private static string Names(string prefix, int from, int to)
        => string.Join(", ", Enumerable.Range(from, to - from + 1).Select(i => $"{prefix}{i}"));

    private static string Arguments(int count) => string.Join(", ", Enumerable.Range(1, count));

    // ── Shapes ──────────────────────────────────────────────────────────────

    /// <summary>
    /// <c>F(p1, …, pK)</c> declaring <c>Lib</c> and the members <c>P(i) = member(i)</c>, then <paramref name="extra"/> and the
    /// output row.
    /// </summary>
    private static string Level(int members, Func<int, string> member, string row, string extra = "")
    {
        var source = new StringBuilder($"F({Names("p", 1, members)}) = {{\nLib = {{\npublic X = 1\npublic Y = 2\n}}\n");
        for (var i = 1; i <= members; i++)
            source.Append($"P{i} = {member(i)}\n");
        source.Append(extra).Append(row).Append($"\n}}\nF({Arguments(members)})\n");
        return source.ToString();
    }

    /// <summary>
    /// The self-reads control: <c>P1 = P1 + p1 + Lib.X</c> and <c>P(i) = P(i) + P(i - 1) + p(i)</c> (the self-read after
    /// the predecessor with <paramref name="selfAfter"/>), read by the output <c>P(K)</c>.
    /// </summary>
    internal static string SelfReads(int k, bool selfAfter = false, string extra = "")
        => Level(k, i => i == 1 ? "P1 + p1 + Lib.X" : selfAfter ? $"P{i - 1} + P{i} + p{i}" : $"P{i} + P{i - 1} + p{i}", $"P{k}", extra);

    // The entries the members P9 … PK of the self-reads control hold once folded: their parameters and Lib.X.
    private static long FoldedWidths(int k) => Enumerable.Range(9, k - 8).Sum(i => (long)i + 1);

    // ── The self-reads control ──────────────────────────────────────────────

    /// <summary>
    /// The self-reads control in both operand orders. Every member after P1 (whose base carries the path) takes its own
    /// seed on its second evaluation: P2 … P8 a flat share that copied their small predecessor, P9 … PK the share that holds
    /// it, folded in place where the copied change test folded it — exactly the width each publishes. The second evaluations
    /// copy nothing else, so the expansion entries no longer grow with the width while the solve as before copies K² / 2;
    /// the outcome, schedule, checkpoints, frames, part work, static work and every summary are the oracle's.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void SelfReadingMembers_FoldTheirOwnSeedOnce_AndCopyNothingElse(bool selfAfter)
    {
        var entries = new List<long>();
        var copied = new List<long>();
        foreach (var k in new[] { 64, 128, 256 })
        {
            var source = SelfReads(k, selfAfter);
            var (production, asBefore) = AssertSameOutcome(source);
            var (h, b) = (production.Observations, asBefore.Observations);
            Assert.Equal(k - 1, h.SummaryMemberSelfDominatingReads);
            Assert.Equal(1, h.SummaryMemberSelfReadCopies);
            Assert.Equal(k - 8, h.SummaryMemberSelfReadFolds);
            Assert.Equal(FoldedWidths(k), h.SummaryMemberSelfReadFoldEntries);

            // The fold entries are the published width of the members that folded, and nothing else is copied.
            var members = MembersOf(Memo(SourceProvenance.ParseValid(source).Root), "P1");
            Assert.Equal(FoldedWidths(k), Enumerable.Range(9, k - 8).Sum(i => (long)members[$"P{i}"].OwnEntryCount));
            for (var i = 1; i <= k; i++)
                Assert.Null(members[$"P{i}"].AbsorbedPartsWithoutFolding);
            entries.Add(h.SummaryMemberExpansionEntries);
            copied.Add(b.SummaryMemberExpansionEntries);
            output.WriteLine($"selfAfter={selfAfter} K={k}: expansions {b.SummaryMemberExpansions} -> {h.SummaryMemberExpansions}, "
                + $"expansion entries {b.SummaryMemberExpansionEntries} -> {h.SummaryMemberExpansionEntries}, "
                + $"self reads {h.SummaryMemberSelfDominatingReads}, folds {h.SummaryMemberSelfReadFolds} of {h.SummaryMemberSelfReadFoldEntries} entries");
        }

        Assert.Equal(entries[0], entries[2]);
        Assert.InRange((double)copied[2] / copied[1], 3.0, 5.0);
    }

    [Theory]
    [InlineData(24)]
    [InlineData(96)]
    public void FlatMemberWithManyDistinctPredecessors_ProvesContainmentInLinearWork(int width)
    {
        var predecessors = string.Join(" + ", Enumerable.Range(1, width).Select(i => $"P{i}"));
        var source = Level(width, i => $"p{i}", "S", $"S = S + {predecessors}\n");
        var (production, _) = AssertSameOutcome(source);
        var observations = production.Observations;
        Assert.Equal(1, observations.SummaryMemberSelfDominatingReads);
        Assert.InRange(observations.SummaryMemberSelfReadProofEntries, width, 2L * (width + 1));
    }

    /// <summary>
    /// Each member of the self-reads control publishes the seed it had, folded where the copied change test folded it: every
    /// published member seed is flat and a seed object of its own, and the members retain the same distinct seeds and set
    /// entries as before.
    /// </summary>
    [Fact]
    public void SelfReadingMembers_RetainTheSameSeedsAsBefore()
    {
        const int k = 96;
        var root = SourceProvenance.ParseValid(SelfReads(k)).Root;
        var production = MembersOf(Memo(root), "P1");
        var asBefore = MembersOf(AsBefore(() => Memo(root)), "P1");
        var (seeds, entries) = Retained(Enumerable.Range(1, k).Select(i => production[$"P{i}"]));
        var (seedsBefore, entriesBefore) = Retained(Enumerable.Range(1, k).Select(i => asBefore[$"P{i}"]));
        Assert.Equal(seedsBefore, seeds);
        Assert.Equal(entriesBefore, entries);
        Assert.Equal(k, Enumerable.Range(1, k).Select(i => production[$"P{i}"]).Distinct(ReferenceEqualityComparer.Instance).Count());
    }

    /// <summary>What member seeds retain: the distinct seeds they are and hold, and the entries of their distinct own sets.</summary>
    private static (int Seeds, long Entries) Retained(IEnumerable<SummarySeed> members)
    {
        var seen = new HashSet<SummarySeed>(ReferenceEqualityComparer.Instance);
        var sets = new HashSet<object>(ReferenceEqualityComparer.Instance);
        var pending = new Stack<SummarySeed>(members);
        long entries = 0;
        while (pending.TryPop(out var seed))
        {
            if (!seen.Add(seed))
                continue;
            foreach (var (set, count) in seed.OwnSetObjects())
            {
                if (sets.Add(set))
                    entries += count;
            }

            foreach (var part in seed.AbsorbedPartsWithoutFolding ?? [])
                pending.Push(part);
        }

        return (seen.Count, entries);
    }

    // ── Reserved unions ─────────────────────────────────────────────────────

    // The storage a set gets for exactly this many entries: what HashSet<T>.EnsureCapacity reserves.
    private static int StorageFor(int width) => new HashSet<OwnerQualifiedParameter>(width).Capacity;

    // A member seed's own owner-qualified set, read without folding.
    private static HashSet<OwnerQualifiedParameter> QualifiedOf(SummarySeed seed)
        => Assert.IsType<HashSet<OwnerQualifiedParameter>>(seed.OwnQualifiedParametersWithoutFolding);

    /// <summary>
    /// RESERVED UNIONS. Each member of the self-reads control that folds its share in place (P9 … PK, in both operand
    /// orders) unites its predecessor's wide owner-qualified set into the one entry of its delta. The union reserves the
    /// union's width first, so each member publishes storage of exactly its width, in the order of the ordinary union: the
    /// ordinary union, replayed here from a one-entry set, doubles from three slots and keeps up to twice the width. The
    /// solve is otherwise the copied solver's.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void SelfReadingMembers_FoldIntoStorageOfTheirWidth(bool selfAfter)
    {
        const int k = 160;
        var source = SelfReads(k, selfAfter);
        var (production, _) = AssertSameOutcome(source);
        Assert.Equal(k - 8, production.Observations.SummaryMemberSelfReadFolds);

        var members = MembersOf(Memo(SourceProvenance.ParseValid(source).Root), "P1");
        long kept = 0, ordinary = 0;
        for (var i = 9; i <= k; i++)
        {
            var qualified = QualifiedOf(members[$"P{i}"]);
            Assert.Equal(i, qualified.Count);
            Assert.Equal(StorageFor(i), qualified.Capacity);
            var replay = new HashSet<OwnerQualifiedParameter> { qualified.First() };
            replay.UnionWith(QualifiedOf(members[$"P{i - 1}"]));
            Assert.Equal(replay.ToArray(), qualified.ToArray());
            kept += qualified.Capacity;
            ordinary += replay.Capacity;
        }

        output.WriteLine($"selfAfter={selfAfter} K={k}: published slots {kept}, the ordinary union's {ordinary}");
        Assert.InRange(kept, 1, ordinary * 4 / 5);
    }

    /// <summary>
    /// RESERVED UNIONS: the in-place fold of a share — a one-entry delta holding one wide flat member, the shape of every
    /// fold above — allocates about the storage it keeps, under half of what the ordinary union of the same sets allocates
    /// growing from the delta's three slots (a coarse in-process bound: the two allocations differ about threefold).
    /// </summary>
    [Fact]
    public void TheFoldOfAShare_AllocatesAboutTheStorageItKeeps()
    {
        var owner = new Algorithm.User(null, [], [], [], new OutputBundle([]));
        // A small fold and union first, so that neither measurement pays for compiling its path.
        var warm = new SummarySeed(ownerQualifiedParameters: [new OwnerQualifiedParameter("w0", owner)]);
        warm.AbsorbReference(new SummarySeed(ownerQualifiedParameters: [.. Enumerable.Range(1, 20).Select(i => new OwnerQualifiedParameter($"w{i}", owner))]));
        warm.FoldInPlace();
        new HashSet<OwnerQualifiedParameter> { new("w0", owner) }.UnionWith(QualifiedOf(warm));

        var wide = new SummarySeed(ownerQualifiedParameters: [.. Enumerable.Range(1, 2_000).Select(i => new OwnerQualifiedParameter($"p{i}", owner))]);
        var share = new SummarySeed(ownerQualifiedParameters: [new OwnerQualifiedParameter("p0", owner)]);
        share.AbsorbReference(wide);
        var plain = new HashSet<OwnerQualifiedParameter> { new("p0", owner) };
        var widest = QualifiedOf(wide);

        var before = GC.GetAllocatedBytesForCurrentThread();
        share.FoldInPlace();
        var folded = GC.GetAllocatedBytesForCurrentThread() - before;
        before = GC.GetAllocatedBytesForCurrentThread();
        plain.UnionWith(widest);
        var united = GC.GetAllocatedBytesForCurrentThread() - before;

        var kept = QualifiedOf(share);
        Assert.Equal(plain.ToArray(), kept.ToArray());
        Assert.Equal(StorageFor(2_001), kept.Capacity);
        output.WriteLine($"fold {folded} B, ordinary union {united} B; slots {kept.Capacity} and {plain.Capacity}");
        Assert.InRange(folded, 1, united / 2);
    }

    /// <summary>
    /// RESERVED UNIONS: the controls, each with the copied solver's outcome and summaries. The overlapping control
    /// <c>P(i) = P(i) + P(i - 1) + p1 + p(i)</c> folds a delta that shares p1 with its share's member: the reservation
    /// counts p1 once, so its members keep exactly their width. The acyclic chain of two predecessors (no member reads
    /// itself) qualifies each member's parameter into a set of its own before copying the predecessor into it; the same
    /// reservation gives each member storage of its width. The multi-predecessor control
    /// <c>P(i) = P(i) + P(i - 1) + P(i - 2) + p(i)</c> still copies both predecessors on each first visit, K² entries over
    /// K members, into the copy of the first one's storage (the runtime copies a whole set), and its later visits take those
    /// flat seeds: nothing there unites into a smaller set.
    /// </summary>
    [Fact]
    public void ReservedUnions_KeepTheirControls()
    {
        const int k = 96;
        var overlap = Level(k, i => i == 1 ? "P1 + p1 + Lib.X" : $"P{i} + P{i - 1} + p1 + p{i}", $"P{k}");
        Assert.Equal(k - 8, AssertSameOutcome(overlap).Production.Observations.SummaryMemberSelfReadFolds);
        var acyclic = Level(k, i => i == 1 ? "p1 + Lib.X" : i == 2 ? "P1 + p2" : $"P{i - 1} + P{i - 2} + p{i}", $"P{k}");
        Assert.Equal(0, AssertSameOutcome(acyclic).Production.Observations.SummaryMemberSelfDominatingReads);
        foreach (var source in new[] { overlap, acyclic })
        {
            var members = MembersOf(Memo(SourceProvenance.ParseValid(source).Root), "P1");
            for (var i = 9; i <= k; i++)
            {
                var qualified = QualifiedOf(members[$"P{i}"]);
                Assert.Equal(i, qualified.Count);
                Assert.Equal(StorageFor(i), qualified.Capacity);
            }
        }

        string TwoPredecessors(int width)
            => Level(width, i => i == 1 ? "P1 + p1 + Lib.X" : i == 2 ? "P2 + P1 + p2" : $"P{i} + P{i - 1} + P{i - 2} + p{i}", $"P{width}");
        var entries = new List<long>();
        foreach (var width in new[] { k / 2, k })
        {
            var observations = AssertSameOutcome(TwoPredecessors(width)).Production.Observations;
            Assert.Equal(width - 1, observations.SummaryMemberSelfDominatingReads);
            Assert.Equal(0, observations.SummaryMemberSelfReadFolds);
            entries.Add(observations.SummaryMemberExpansionEntries);
        }

        Assert.InRange((double)entries[1] / entries[0], 3.0, 5.0);
    }

    // ── Identity and mutability ─────────────────────────────────────────────

    /// <summary>
    /// IDENTITY. A member whose base has the content of a self-reading member's (<c>Q = P40 + P39 + p40</c>) reuses that
    /// member's second expansion. That expansion is now a new seed over the self-reading member's folded sets: a seed object
    /// of its own, as the copied one was, with the same content, reference order and flat shape. Nothing writes through the
    /// shared sets: a consumer's accumulation into a clone leaves both members as they were.
    /// </summary>
    [Fact]
    public void AnExpansionReusedFromASelfReadingMember_IsASeedOfItsOwn_OverItsSets()
    {
        const int k = 48;
        var source = SelfReads(k, extra: "Q = P40 + P39 + p40\n");
        var (production, _) = AssertSameOutcome(source);
        Assert.Equal(k - 1, production.Observations.SummaryMemberSelfDominatingReads);

        var root = SourceProvenance.ParseValid(source).Root;
        var members = MembersOf(Memo(root), "Q");
        var copied = MembersOf(AsBefore(() => Memo(root)), "Q");
        Assert.False(ReferenceEquals(members["Q"], members["P40"]));
        Assert.Null(members["Q"].AbsorbedPartsWithoutFolding);
        Assert.True(members["Q"].SharesOwnSetsWith(members["P40"]));
        Assert.False(copied["Q"].SharesOwnSetsWith(copied["P40"]));
        AssertSameContentOrderAndShape(members["Q"], copied["Q"], "Q");

        var width = members["P40"].OwnEntryCount;
        var accumulated = members["Q"].Clone();
        accumulated.UnionWith(new SummarySeed(["outer"]));
        Assert.Equal(width, members["P40"].OwnEntryCount);
        Assert.Equal(width, members["Q"].OwnEntryCount);
        Assert.DoesNotContain("outer", members["P40"].Clone().RequiredAncestorOwnedParameterNames);
    }

    // ── Where the own seed does not decide ─────────────────────────────────

    /// <summary>
    /// PATH-BEARING FALLBACKS. A base that carries a path of its own (<c>P(i) = P(i) + P(i - 1) + Lib.Y + p(i)</c>) anchors it
    /// in the copied union, which the own seed's sets do not decide, and a flat own seed made by an expansion of two reads
    /// takes the copied union when a read written before it carries a reference in its own sets (<c>C = A + C + B</c> with
    /// A path-bearing). Both copy exactly as before, and the same flat case without the path takes the own seed.
    /// </summary>
    [Fact]
    public void PathBearingSeeds_FallBackToTheCopiedUnion()
    {
        const int k = 40;
        var (pathBase, pathBaseBefore) = AssertSameOutcome(Level(k, i => i == 1 ? "P1 + p1 + Lib.X" : $"P{i} + P{i - 1} + Lib.Y + p{i}", $"P{k}"));
        Assert.Equal(0, pathBase.Observations.SummaryMemberSelfDominatingReads);
        Assert.Equal(k, pathBase.Observations.SummaryMemberSelfReadCopies);
        Assert.Equal(pathBaseBefore.Observations.SummaryMemberExpansionEntries, pathBase.Observations.SummaryMemberExpansionEntries);

        string Pair(string a) => $"F({Names("p", 1, 12)}) = {{\nLib = {{\npublic X = 1\n}}\nA = {a}\n"
            + $"B = {string.Join(" + ", Enumerable.Range(7, 6).Select(i => $"p{i}"))}\nC = A + C + B + p1\nC\n}}\nF({Arguments(12)})\n";
        var withPath = AssertSameOutcome(Pair("p1 + p2 + p3 + Lib.X")).Production.Observations;
        Assert.Equal(0, withPath.SummaryMemberSelfDominatingReads);
        Assert.Equal(1, withPath.SummaryMemberSelfReadCopies);
        var withoutPath = AssertSameOutcome(Pair("p1 + p2 + p3")).Production.Observations;
        Assert.Equal(1, withoutPath.SummaryMemberSelfDominatingReads);
        Assert.Equal(0, withoutPath.SummaryMemberSelfReadCopies);
        Assert.Equal(0, withoutPath.SummaryMemberSelfReadFolds);
    }

    /// <summary>
    /// A GENUINE DEPENDENCY CHANGE. Under the former first-in, first-out schedule a self-reading member S is evaluated
    /// while the mixed cycle A ↔ B it reads is still changing: its second evaluation reads a new seed of A that its share
    /// did not take — a wide A it holds, or a small one it copied into a flat seed — so it copies as before and finds a
    /// change, and only its third evaluation, over the flat seed that copy made, takes its own seed. Under the ranked
    /// schedule the cycle converges first, and a member that reads itself inside the mixed cycle is never taken. Both keep
    /// the oracle's outcome and summaries.
    /// </summary>
    [Theory]
    [InlineData(12)]
    [InlineData(1)]
    public void AGenuineDependencyChange_TakesTheCopiedUnion_AndThenTheOwnSeed(int width)
    {
        var source = $"F(a, b, s, {Names("p", 1, width)}) = {{\nLib = {{\npublic X = 1\n}}\n"
            + $"A = B + Lib.X + a + {string.Join(" + ", Enumerable.Range(1, width).Select(i => $"p{i}"))}\n"
            + "B = A + b\nS = S + A + s\nS\n}\n"
            + $"F({Arguments(width + 3)})\n";
        var (fifo, _) = AssertSameOutcome(source, discoveryOrder: true);
        Assert.Equal(1, fifo.Observations.SummaryMemberSelfReadCopies);
        Assert.Equal(1, fifo.Observations.SummaryMemberSelfDominatingReads);
        Assert.Equal(0, fifo.Observations.SummaryMemberSelfReadFolds);

        var (ranked, _) = AssertSameOutcome(source);
        Assert.Equal(0, ranked.Observations.SummaryMemberSelfReadCopies);
        Assert.Equal(1, ranked.Observations.SummaryMemberSelfDominatingReads);
        Assert.Equal(width > 1 ? 1 : 0, ranked.Observations.SummaryMemberSelfReadFolds);
        Assert.InRange(fifo.Observations.SummaryMemberEvaluations, ranked.Observations.SummaryMemberEvaluations + 1, long.MaxValue);

        var inside = $"F(a, b, {Names("p", 1, 12)}) = {{\nLib = {{\npublic X = 1\n}}\n"
            + $"A = A + B + Lib.X + a + {string.Join(" + ", Enumerable.Range(1, 12).Select(i => $"p{i}"))}\n"
            + $"B = A + b\nA\n}}\nF({Arguments(14)})\n";
        Assert.Equal(0, AssertSameOutcome(inside).Production.Observations.SummaryMemberSelfDominatingReads);
    }

    /// <summary>
    /// The self-reads control under the former schedule: every member's first evaluation now sees its predecessor's share
    /// before that one's second evaluation, so the shares copy small predecessors and hold older ones, and the own seed is
    /// still the one its share took. The member solve keeps the oracle's outcome and summaries and takes the same own seeds
    /// as under the ranked schedule.
    /// </summary>
    [Fact]
    public void TheFormerSchedule_TakesTheSameOwnSeeds()
    {
        const int k = 64;
        var (fifo, _) = AssertSameOutcome(SelfReads(k), discoveryOrder: true);
        var (ranked, _) = AssertSameOutcome(SelfReads(k));
        Assert.Equal(k - 1, fifo.Observations.SummaryMemberSelfDominatingReads);
        Assert.Equal(ranked.Observations.SummaryMemberExpansions, fifo.Observations.SummaryMemberExpansions);
        Assert.Equal(ranked.Observations.SummaryMemberExpansionEntries, fifo.Observations.SummaryMemberExpansionEntries);
    }

    // ── Controls ────────────────────────────────────────────────────────────

    /// <summary>
    /// Levels without a member that reads itself alone — the chorded and closed mixed cycles, the acyclic path chain and its
    /// readers, a member navigating its own owner — take no own seed and copy exactly as before.
    /// </summary>
    [Fact]
    public void LevelsWithoutSelfReadingMembers_AreUnchanged()
    {
        const int k = 48;
        string Chain(int i) => i == 2 ? "P1 + p2" : $"P{i - 1} + P{i - 2} + p{i}";
        var sources = new[]
        {
            Level(k, i => (i == 1 ? $"P{k} + p1 + Lib.X" : Chain(i)) + (i % 8 == 0 && i + 4 <= k ? $" + P{i + 4}" : ""), "Lib.X"),
            MixedCycleMemberScheduleTests.ClosedChain(k),
            Level(k, i => i == 1 ? "p1 + Lib.X" : Chain(i), "Lib.X"),
            Level(k, i => i == 1 ? "p1 + Lib.X" : Chain(i), $"R{k}", string.Concat(Enumerable.Range(1, k).Select(i => $"R{i} = P{i} + Lib.Y\n"))),
            Level(k, i => i == 1 ? "p1" : Chain(i), "X", $"X = F.P{k}\n"),
        };
        foreach (var source in sources)
        {
            var (production, asBefore) = AssertSameOutcome(source);
            var (h, b) = (production.Observations, asBefore.Observations);
            Assert.Equal(0, h.SummaryMemberSelfDominatingReads);
            Assert.Equal(0, h.SummaryMemberSelfReadCopies);
            Assert.Equal(b.SummaryMemberExpansions, h.SummaryMemberExpansions);
            Assert.Equal(b.SummaryMemberExpansionEntries, h.SummaryMemberExpansionEntries);
        }
    }

    // ── Generated levels ────────────────────────────────────────────────────

    /// <summary>
    /// UNEQUAL SELF-READING MEMBERS. Generated levels dense in members that read themselves — first, last or anywhere in the
    /// base, sometimes twice — beside predecessors of every width (flat, shares, copies of small ones, aliases), paths,
    /// escaping and opened names, owner and outer parameters, mixed cycles, readers and navigation from outside, in both
    /// declaration orders: every program keeps the oracle's outcome, schedule, checkpoints, frames, part work, static work
    /// and summaries; both the own seed and the copied fallback are taken.
    /// </summary>
    [Fact]
    public void GeneratedSelfReadingLevels_KeepTheSeedsAsBefore()
    {
        long taken = 0, folds = 0, compared = 0, copies = 0, fallbacks = 0;
        foreach (var source in SelfReadingLevels(160, seed: 70707))
        {
            if (Parser.Parse(source).Diagnostics.Count != 0)
                continue;
            var (production, _) = AssertSameOutcome(source);
            var o = production.Observations;
            taken += o.SummaryMemberSelfDominatingReads;
            folds += o.SummaryMemberSelfReadFolds;
            copies += o.SummaryMemberSelfReadCopies;
            if (o.SummaryMemberSelfReadCopies > 0)
                fallbacks++;
            compared++;
        }

        output.WriteLine($"{compared} levels: own seeds taken {taken}, folded {folds}; copied unions {copies} in {fallbacks} levels");
        Assert.InRange(compared, 100, long.MaxValue);
        Assert.InRange(taken, 100, long.MaxValue);
        Assert.InRange(folds, 1, long.MaxValue);
        Assert.InRange(fallbacks, 1, long.MaxValue);
        Assert.InRange(copies, fallbacks, long.MaxValue);
    }

    /// <summary>The generator of the scratch differential (seed 70707 there): see the test above.</summary>
    internal static IEnumerable<string> SelfReadingLevels(int count, int seed)
    {
        var random = new Random(seed);
        for (var n = 0; n < count; n++)
        {
            var wide = random.Next(3) == 0;
            var parameters = Enumerable.Range(1, wide ? 10 + random.Next(30) : 1 + random.Next(12)).Select(i => $"p{i}").ToArray();
            var members = 3 + random.Next(wide ? 40 : 24);
            var opened = random.Next(10) < 2;
            var nested = random.Next(10) < 3;
            var detached = nested && random.Next(2) == 0;
            var selfRate = 0.3 + random.NextDouble() * 0.6;
            var cycles = random.Next(3) == 0 ? 0.05 + random.NextDouble() * 0.15 : 0.0;
            var paths = random.Next(4) == 0 ? 0.0 : 0.03 + random.NextDouble() * 0.15;
            var escaping = random.Next(4) == 0 ? 0.1 : 0.0;
            var outer = nested && random.Next(2) == 0;
            var reversed = random.Next(10) < 4;
            var readers = random.Next(3) == 0;
            var owner = nested ? "F.G" : "F";
            string Pick(params string[] items) => items[random.Next(items.Length)];
            string Param() => outer && random.Next(3) == 0 ? Pick("q1", "q2", "q3") : Pick(parameters);
            string Atom(int i)
            {
                var r = random.NextDouble();
                if (r < 0.45 && i > 1)
                {
                    var back = random.NextDouble() < 0.75 ? 1 + random.Next(3) : 1 + random.Next(i - 1);
                    return $"M{i - Math.Min(back, i - 1)}";
                }
                if (r < 0.45 + cycles) return $"M{1 + random.Next(members)}";
                if (r < 0.75) return Param();
                if (r < 0.75 + paths)
                    return random.Next(10) < 2 ? $"{owner}.M{1 + random.Next(members)}" : Pick("Lib.X", "Lib.Y", "Lib.W(1)", "Lib.V");
                if (r < 0.75 + paths + escaping) return Pick("E1", "E2");
                if (opened && r < 0.9) return Pick("Z", "Z2");
                return (random.Next(9) + 1).ToString();
            }

            var lines = new List<string>();
            if (opened) lines.Add("open O");
            lines.AddRange(["Lib = {", $"public X = {Param()} + 1", "public Y = 2", $"public W(a) = a + {Pick([.. parameters, "3"])}", "public V = X + Y", "}"]);
            if (opened) lines.AddRange(["O = {", $"public Z = {Param()}", "public Z2 = 5", "}"]);
            var declarations = new List<string>();
            for (var i = 1; i <= members; i++)
            {
                var atoms = Enumerable.Range(0, 1 + random.Next(4)).Select(_ => Atom(i)).ToList();
                if (random.NextDouble() < selfRate)
                {
                    var at = random.Next(3) switch { 0 => 0, 1 => atoms.Count, _ => random.Next(atoms.Count + 1) };
                    atoms.Insert(at, $"M{i}");
                    if (random.Next(10) == 0) atoms.Add($"M{i}");
                }
                declarations.Add($"{(detached && random.Next(2) == 0 ? "public " : "")}M{i} = {string.Join(" + ", atoms)}");
            }

            if (reversed) declarations.Reverse();
            lines.AddRange(declarations);
            if (readers)
                for (var r = 1 + random.Next(4); r > 0; r--)
                    lines.Add($"R{r} = M{1 + random.Next(members)} + {Pick("Lib.Y", "1", Param())}");
            lines.Add(string.Join(" + ", Enumerable.Range(0, 1 + random.Next(3)).Select(_ => $"M{1 + random.Next(members)}")));
            var arguments = string.Join(", ", parameters.Select(_ => random.Next(9) + 1));
            var signature = string.Join(", ", parameters);
            var body = string.Join("\n", lines);
            var roots = escaping > 0 ? "E1 = 5\nE2 = 6\n" : "";
            if (!nested)
            {
                yield return $"{roots}F({signature}) = {{\n{body}\n}}\nF({arguments})\n";
                continue;
            }

            var inner = random.Next(2) == 0 ? parameters : parameters[..(1 + random.Next(parameters.Length))];
            var innerArguments = string.Join(", ", inner.Select(_ => random.Next(9) + 1));
            var outerSignature = outer ? "q1, q2, q3, " + signature : signature;
            var outerArguments = outer ? "1, 2, 3, " + arguments : arguments;
            var program = new StringBuilder($"{roots}F({outerSignature}) = {{\nG({string.Join(", ", inner)}) = {{\n{body}\n}}\nG({innerArguments})\n}}\n");
            if (detached)
                for (var q = 1 + random.Next(3); q > 0; q--)
                    program.Append($"Q{q} = F.G.M{1 + random.Next(members)}\n");
            yield return program.Append($"F({outerArguments})\n").ToString();
        }
    }

    // ── Cancellation and the work bound ─────────────────────────────────────

    /// <summary>
    /// CANCELLATION: an evaluation that takes its own seed observes the copied expansion's one summary-channel checkpoint
    /// before it folds anything. A token cancelled at the checkpoint of the first own seed that holds parts escapes with that
    /// token, records nothing after it (that seed stays unfolded), and leaves nothing behind: a fresh parse publishes the
    /// uncancelled metadata.
    /// </summary>
    [Fact]
    public void CancellationAtAnOwnSeed_EscapesWithTheToken_AndLeavesNothingBehind()
    {
        var source = SelfReads(48);
        var uncancelled = Parse(source);
        long target = -1;
        FrontEndTraversalObservations probe = null!;
        probe = new FrontEndTraversalObservations
        {
            CheckpointReached = (kind, ordinal) =>
            {
                // The own seed of P9 is the first that holds parts: P2 … P8 took theirs before it.
                if (kind == FrontEndCancellationCheckpoint.SummaryChannel && target < 0 && probe.SummaryMemberSelfDominatingReads == 8)
                    target = ordinal;
            },
        };
        Parser.ParseObserved(source, options: null, probe);
        Assert.InRange(target, 1, uncancelled.Observations.CancellationCheckpointsOf(FrontEndCancellationCheckpoint.SummaryChannel));

        using var cancellation = new CancellationTokenSource();
        long readsAtCancel = -1, foldsAtCancel = -1;
        FrontEndTraversalObservations observations = null!;
        observations = new FrontEndTraversalObservations
        {
            CheckpointReached = (kind, ordinal) =>
            {
                if (kind != FrontEndCancellationCheckpoint.SummaryChannel || ordinal != target || cancellation.IsCancellationRequested)
                    return;
                readsAtCancel = observations.SummaryMemberSelfDominatingReads;
                foldsAtCancel = observations.SummaryMemberSelfReadFolds;
                cancellation.Cancel();
            },
        };

        var error = Assert.Throws<OperationCanceledException>(() => Parser.ParseObserved(
            source, new RunOptions { SourceProcessingCancellationToken = cancellation.Token }, observations));

        Assert.Equal(cancellation.Token, error.CancellationToken);
        Assert.Equal(target, observations.CancellationCheckpointsOf(FrontEndCancellationCheckpoint.SummaryChannel));
        Assert.Equal(8, readsAtCancel);
        Assert.Equal(0, foldsAtCancel);
        Assert.Equal(8, observations.SummaryMemberSelfDominatingReads);
        Assert.Equal(0, observations.SummaryMemberSelfReadFolds);
        Assert.Equal(uncancelled.Metadata, Parse(source).Metadata);
    }

    /// <summary>
    /// The work bound is resource policy (SETTLEMENT FRAME CHARGE): the self-reads control in both operand orders is admitted
    /// at exactly the charge of the solve as before and refused one unit below it.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void TheWorkBound_AdmitsAtTheChargeAsBefore_AndRefusesOneUnitBelow(bool selfAfter)
    {
        var source = SelfReads(48, selfAfter);

        long Run(long? limit)
        {
            var (resolved, ledger, _) = ExposureSettlementFrameChargeTests.Resolved(source,
                limits => limit.HasValue ? limits with { MaxEvaluations = limit.Value } : limits);
            _ = PropertyExposureResolver.Resolve(resolved);
            return ledger.WorkCharged;
        }

        var charge = AsBefore(() => Run(null));
        Assert.Equal(charge, Run(null));
        Assert.Equal(charge, Run(charge));
        Assert.Throws<StaticQueryLimitExceededException>(() => Run(charge - 1));
    }
}
