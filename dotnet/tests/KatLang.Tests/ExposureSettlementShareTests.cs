using System.Reflection;

namespace KatLang.Tests;

using SettlementShare = PropertyExposureResolver.SettlementShare;
using SummaryScope = PropertyExposureResolver.SummaryScope;

/// <summary>
/// The exposure pass's run-scoped settlement share (<c>PropertyExposureResolver.SettlementShare</c>): a
/// completed nested settlement that saw no cycle cut, read no summary of the level in progress and does
/// not depend on its site is kept for the whole resolution, so a chain of N members opened from one
/// another is settled in a constant number of frames per link instead of N(N + 3). Implementation only:
/// every classification is the unshared settlement's (C#-only; Lean models no exposure analysis).
///
/// <para>The oracle is deterministic work (<see cref="FrontEndTraversalObservations"/>) and exact
/// classification, never elapsed time. The opened-member rings are the witness of the cycle-cut rule:
/// no other family reaches a cut-only frame (in the reproducer B family every cycle passes through a
/// level summary, which ends the walk), so a share that kept cut results passes every other test.</para>
///
/// <para>The bound owners in a settlement key are a <see cref="BoundOwnerSet"/>. A chain whose every link's member
/// owns a parameter, lifted or written, binds one more owner at every link, so no exact key repeats; such links read
/// none of those owners, and the share answers them by footprint (<see cref="ExposureSettlementFootprintTests"/>):
/// their frames are linear too. The owner visits are bounded by the frame count on the tested chains.</para>
/// </summary>
public sealed class ExposureSettlementShareTests
{
    internal static string RootChain(int length, string last = "5")
        => ExposureOpenChainComplexityTests.Chain("open", length, last, "") + ExposureOpenChainComplexityTests.Reader("open", "") + "R";

    /// <summary>
    /// A ring of <paramref name="size"/> libraries whose public members read one another through <c>open</c>s inside
    /// <c>O(x)</c>, with the owner's input entering at member <paramref name="entry"/>, each member read through an open
    /// (<c>A{i}</c>) and dotted (<c>C{i}</c>).
    /// </summary>
    internal static string OpenedMemberRing(int size, int entry)
    {
        var source = new System.Text.StringBuilder("O(x) = {\n");
        for (var i = 0; i < size; i++)
            source.Append($"    L{i} = {{\n        open L{(i + 1) % size}\n        public V{i} = V{(i + 1) % size}{(i == entry ? " + x" : "")}\n        1\n    }}\n");
        for (var i = 0; i < size; i++)
            source.Append($"    A{i} = {{\n        open L{i}\n        V{i}\n    }}\n    C{i} = L{i}.V{i}\n");
        return source.Append("    1\n}\n1").ToString();
    }

    private static string Source(string shape, int length) => shape switch
    {
        "open" => ExposureOpenChainComplexityTests.NestedOwnerChain(length),
        "dotted" => ExposureOpenChainComplexityTests.NestedOwnerChain(length, "dotted"),
        "mixed" => ExposureOpenChainComplexityTests.NestedOwnerChain(length, "mixed"),
        "root" => RootChain(length),
        "captured" => ExposureOpenChainComplexityTests.NestedOwnerChain(length, last: "p"),
        _ => throw new ArgumentOutOfRangeException(nameof(shape)),
    };

    // ── The five chain shapes ───────────────────────────────────────────────

    /// <summary>
    /// Each link's level settles its own member's reference by walking the links below it; the walk below
    /// a link is the same from every link above it, so each later level reuses it after one frame. Formerly
    /// N(N + 3) frames: 4,006,000 at 2,000 captured links, now under 16,000.
    /// </summary>
    [Theory]
    [InlineData("open")]
    [InlineData("dotted")]
    [InlineData("mixed")]
    [InlineData("root")]
    [InlineData("captured")]
    public void ChainShapes_SettleInLinearFrames_WithUnchangedClassification(string shape)
    {
        foreach (var length in new[] { 16, 32, 64, 128, 256, 512, 1000, 2000 })
        {
            var observations = new FrontEndTraversalObservations();
            var root = ExposureOpenChainComplexityTests.Exposed(Source(shape, length), observations);
            var level = shape == "root" ? root : ExposureOpenChainComplexityTests.Member(root, "O").Value;
            var captured = shape == "captured";
            ExposureOpenChainComplexityTests.AssertRequires(ExposureOpenChainComplexityTests.Member(level, "R"),
                captured ? [("p", 0)] : []);
            for (var i = 1; i <= length; i++)
            {
                ExposureOpenChainComplexityTests.AssertRequires(ExposureOpenChainComplexityTests.Member(level, $"P{i}"));
                ExposureOpenChainComplexityTests.AssertRequires(ExposureOpenChainComplexityTests.Member(level, $"P{i}", $"A{i}"),
                    captured ? [("p", 1)] : []);
                if (shape == "mixed")
                    ExposureOpenChainComplexityTests.AssertRequires(ExposureOpenChainComplexityTests.Member(level, $"P{i}", $"Local{i}"));
            }

            Assert.InRange(observations.RequiredAncestorSettlementFrames, 1, 16L * length);
            // One reuse per link level below the first walk, and nothing kept that was never complete.
            Assert.InRange(observations.SettlementShareHits, length - 4, length);
            Assert.InRange(observations.SettlementShareStores, 1, observations.RequiredAncestorSettlementFrames);
            Assert.Equal(0, observations.SettlementShareStaleViews);
        }
    }

    // ── Cycle cuts ──────────────────────────────────────────────────────────

    /// <summary>
    /// A ring of k libraries whose public members read one another through <c>open</c>s (no level summary on
    /// the cycle, so every nested settlement reads only final summaries), with the owner's input entering at
    /// one member, read through an open AND dotted from the owner. Inside one settlement the inner members of
    /// the ring see a cycle cut and hold a partial union; a share that kept such a result would hand a later
    /// reader of that member the partial set and classify it exported. Every member and reader requires <c>x</c>.
    /// </summary>
    [Theory]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(5)]
    public void OpenedMemberRing_CycleCutResultsAreNeverShared(int size)
    {
        for (var entry = 0; entry < size; entry++)
        {
            var owner = ExposureOpenChainComplexityTests.Member(ExposureOpenChainComplexityTests.Exposed(OpenedMemberRing(size, entry), new()), "O").Value;
            for (var i = 0; i < size; i++)
            {
                ExposureOpenChainComplexityTests.AssertRequires(ExposureOpenChainComplexityTests.Member(owner, $"L{i}", $"V{i}"), ("x", 1));
                ExposureOpenChainComplexityTests.AssertRequires(ExposureOpenChainComplexityTests.Member(owner, $"A{i}"), ("x", 0));
                ExposureOpenChainComplexityTests.AssertRequires(ExposureOpenChainComplexityTests.Member(owner, $"C{i}"), ("x", 0));
            }
        }
    }

    // ── Owner identity ──────────────────────────────────────────────────────

    /// <summary>
    /// The same opened chain under two owners whose parameters are both named <c>p</c>: the share keys
    /// settlements by level and bound-owner identity, so each reader still requires its OWN owner's input.
    /// </summary>
    [Fact]
    public void SameNamedParametersOfTwoOwners_StayApart()
    {
        const int Length = 24;
        var chain = ExposureOpenChainComplexityTests.Chain("open", Length, "p", "    ") + ExposureOpenChainComplexityTests.Reader("open", "    ");
        var source = "O(p) = {\n" + chain + "    R\n}\nQ(p) = {\n" + chain + "    R\n}\nO(1) + Q(20)";
        var observations = new FrontEndTraversalObservations();
        var root = ExposureOpenChainComplexityTests.Exposed(source, observations);
        foreach (var owner in new[] { "O", "Q" })
        {
            var level = ExposureOpenChainComplexityTests.Member(root, owner).Value;
            ExposureOpenChainComplexityTests.AssertRequires(ExposureOpenChainComplexityTests.Member(level, "R"), ("p", 0));
            for (var i = 1; i <= Length; i++)
                ExposureOpenChainComplexityTests.AssertRequires(ExposureOpenChainComplexityTests.Member(level, $"P{i}", $"A{i}"), ("p", 1));
        }

        Assert.InRange(observations.RequiredAncestorSettlementFrames, 1, 2 * 16L * Length);
        Assert.Equal((1 + Length - 1 + 20 + Length - 1).ToString(System.Globalization.CultureInfo.InvariantCulture),
            Assert.IsType<RunResult.Success>(KatLangEngine.Run(source)).ToDisplayString());
    }

    [Fact]
    public void RetargetedFactView_InvalidatesPreviouslySharedChainSettlements()
    {
        const int Length = 32;
        var source = ExposureOpenChainComplexityTests.NestedOwnerChain(Length, last: "p");
        var detected = ParameterDetector.DetectPrevalidated(SourceProvenance.ParseSyntaxValidRoot(source));
        Assert.Empty(detected.Diagnostics);
        var diagnostics = new DiagnosticBag();
        var resolved = Assert.IsType<Algorithm.User>(ImplicitArgumentResolver.ResolvePrevalidated(detected, observations: null, diagnostics));
        Assert.Empty(diagnostics);
        var publication = resolved.CompletedStructure!;
        var facts = publication.Facts;
        var entry = publication.Entry!;

        var observations = new FrontEndTraversalObservations();
        observations.RequiredAncestorSettlementObserver = _ =>
        {
            if (observations.SettlementShareHits == 0)
                return;

            // Keep every lookup answer the same while advancing the actual view read by the settlement.
            // Do this after the first reuse so later link levels still encounter entries from the old view.
            var version = facts.ViewVersion;
            facts.Retarget(entry, resolved with { });
            Assert.Equal(version + 1, facts.ViewVersion);
            observations.RequiredAncestorSettlementObserver = null;
        };

        var root = PropertyExposureResolver.Resolve(resolved, observations);
        Assert.True(observations.SettlementShareStaleViews > 0);
        var owner = ExposureOpenChainComplexityTests.Member(root, "O").Value;
        ExposureOpenChainComplexityTests.AssertRequires(ExposureOpenChainComplexityTests.Member(owner, "R"), ("p", 0));
        for (var i = 1; i <= Length; i++)
            ExposureOpenChainComplexityTests.AssertRequires(ExposureOpenChainComplexityTests.Member(owner, $"P{i}", $"A{i}"), ("p", 1));
    }

    // ── The share itself ────────────────────────────────────────────────────

    /// <summary>A fact view whose version the test moves; the share reads nothing else of a view.</summary>
    private sealed class VersionedFacts : StaticLookupFacts
    {
        public int Version;
        internal override int ViewVersion => Version;
        internal override StaticScopeKey PreludeKey => throw new NotSupportedException();
        internal override IEnumerable<StaticScopeKey> Scopes => [];
        internal override CompletedStaticStructures.BodyFacts? Facts(StaticScopeKey key) => null;
        internal override StaticScopeKey? Child(StaticScopeKey parent, Algorithm body, Pattern? pattern = null) => null;
        internal override void EnsureUsable() { }
    }

    private static readonly IReadOnlyDictionary<string, RequirementSet> NoSummaries
        = new Dictionary<string, RequirementSet>();

    /// <summary>A level at <paramref name="depth"/>: the share reads a level's identity and depth only.</summary>
    private static SummaryScope LevelAt(int depth)
    {
        var level = new SummaryScope(parent: null, propertyScope: null!, NoSummaries);
        for (var i = 0; i < depth; i++)
            level = new SummaryScope(level, propertyScope: null!, NoSummaries);
        return level;
    }

    /// <summary>A distinct owner algorithm: bound owners are told apart by reference, never by content.</summary>
    private static Algorithm Owner() => SourceProvenance.ParseValid("1").Root;

    private static BoundOwnerSet? Owners(params Algorithm[] owners) => BoundOwnerSet.With(current: null, owners, observations: null);

    private static SettlementShare.Settled Settled(
        int siteDepth = SummaryScope.NoOwnerLookup, bool readLive = false, bool inconsistentViews = false,
        params (StaticLookupFacts Facts, int Version)[] views)
        => new(default, siteDepth, readLive, views, inconsistentViews);

    /// <summary>
    /// A kept settlement answers only while every completed-fact view it consulted is at the version it read:
    /// a changed view drops the entry (it is computed again), and the entry does not return with the version.
    /// Without the check the second lookup would answer from the view's former contents.
    /// </summary>
    [Fact]
    public void KeptSettlement_IsDroppedWhenAViewItConsultedChanges()
    {
        var observations = new FrontEndTraversalObservations();
        var share = new SettlementShare(observations, capacity: 3);
        var level = LevelAt(1);
        var facts = new VersionedFacts();
        var other = new VersionedFacts();
        var key = SettlementShareTestKeys.TextKey("reference", level, bound: null);
        share.Store(key, Settled(views: [(facts, facts.ViewVersion), (other, other.ViewVersion)]));

        Assert.True(share.TryGet(key, out var kept));
        Assert.Equal(2, kept!.Views.Length);

        other.Version++;
        Assert.False(share.TryGet(key, out _));
        other.Version--;
        Assert.False(share.TryGet(key, out _));

        Assert.Equal(1, observations.SettlementShareStores);
        Assert.Equal(1, observations.SettlementShareHits);
        Assert.Equal(1, observations.SettlementShareStaleViews);

        // The dropped entry released its room: the full share keeps the recomputed settlement.
        share.Store(key, Settled(views: [(facts, facts.ViewVersion), (other, other.ViewVersion)]));
        Assert.True(share.TryGet(key, out _));
        Assert.Equal(2, observations.SettlementShareStores);
    }

    /// <summary>
    /// SITE SETTLEMENTS (QUALIFIED ROUTES; owner decision of December 10 2026): a reference settlement that depends on its
    /// site — here a lookup landed below its level, so the share refuses it — is kept for the resolution under its exact
    /// reference, level, site and bound owners, and answers that key only: never another site at the same depth, never
    /// other bound owners. It weighs what the share charges a settlement of the reference and answers while every view it
    /// consulted stands; a changed view drops it and releases its weight, and it does not return with the version. A
    /// settlement that read a live summary or saw a view at two versions is never kept, a kept key keeps its first entry,
    /// and the table stops at its capacity.
    /// </summary>
    [Fact]
    public void SiteSettlement_AnswersItsExactKeyOnly_AndIsDroppedWhenAViewItConsultedChanges()
    {
        var level = LevelAt(1);
        var site = new SummaryScope(level, propertyScope: null!, NoSummaries);
        var sibling = new SummaryScope(level, propertyScope: null!, NoSummaries);
        var facts = new VersionedFacts();
        var landed = Settled(siteDepth: 2, views: [(facts, facts.ViewVersion)]);
        Assert.False(landed.StandsFromEverySite(level));

        var table = new SettlementShare.SiteSettlementTable();
        var key = new SettlementShare.SiteKey("reference", level, site, Bound: null);
        var length = "reference".Length;
        var weight = SettlementShare.RetainedWeight(SettlementShareTestKeys.TextKey("reference", level, bound: null), landed);
        Assert.True(table.Keep(key, landed, length, capacity: weight));
        Assert.Equal(weight, table.Retained);
        Assert.False(table.Keep(key, Settled(siteDepth: 2), length, capacity: long.MaxValue));

        Assert.True(table.TryGet(key, out var kept, out var stale));
        Assert.Same(landed, kept);
        Assert.False(stale);
        Assert.False(table.TryGet(key with { Site = sibling }, out _, out stale));
        Assert.False(stale);
        Assert.False(table.TryGet(key with { Bound = Owners(Owner()) }, out _, out stale));
        Assert.False(stale);

        facts.Version++;
        Assert.False(table.TryGet(key, out _, out stale));
        Assert.True(stale);
        Assert.Equal(0, table.Count);
        Assert.Equal(0, table.Retained);
        facts.Version--;
        Assert.False(table.TryGet(key, out _, out stale));
        Assert.False(stale);

        Assert.Throws<InvalidOperationException>(() => table.Keep(key, Settled(siteDepth: 2, readLive: true), length, long.MaxValue));
        Assert.Throws<InvalidOperationException>(() => table.Keep(key, Settled(siteDepth: 2, inconsistentViews: true), length, long.MaxValue));
        Assert.False(table.Keep(key, landed, length, capacity: weight - 1));
        Assert.Equal(0, table.Count);
    }

    /// <summary>
    /// What may be kept: a result that read no live summary, saw every view at one version, and whose site
    /// lookups all landed at or above its level. A landing below the level, or an owner the site's chain does
    /// not hold (<see cref="int.MaxValue"/>), depends on the site and is refused.
    /// </summary>
    [Fact]
    public void OnlyASettlementThatStandsFromEverySite_IsKept()
    {
        var level = LevelAt(2);
        Assert.True(Settled().StandsFromEverySite(level));
        Assert.True(Settled(siteDepth: 0).StandsFromEverySite(level));
        Assert.True(Settled(siteDepth: 2).StandsFromEverySite(level));
        Assert.False(Settled(siteDepth: 3).StandsFromEverySite(level));
        Assert.False(Settled(siteDepth: int.MaxValue).StandsFromEverySite(level));
        Assert.False(Settled(readLive: true).StandsFromEverySite(level));
        Assert.False(Settled(inconsistentViews: true).StandsFromEverySite(level));

        var observations = new FrontEndTraversalObservations();
        var share = new SettlementShare(observations);
        var key = SettlementShareTestKeys.TextKey("reference", level, bound: null);
        Assert.Throws<InvalidOperationException>(() => share.Store(key, Settled(siteDepth: 3)));
        Assert.Throws<InvalidOperationException>(() => share.Store(key, Settled(readLive: true)));
        Assert.False(share.TryGet(key, out _));
        Assert.Equal(0, observations.SettlementShareStores);

        // The key is the settlement's own: another level or another bound-owner set is another entry.
        share.Store(key, Settled(siteDepth: 2));
        Assert.True(share.TryGet(key, out _));
        Assert.False(share.TryGet(key with { Level = LevelAt(2) }, out _));
        Assert.False(share.TryGet(key with { Bound = Owners(Owner()) }, out _));
        Assert.False(share.TryGet(key with { Content = "other" }, out _));
    }

    /// <summary>
    /// The share retains a bounded weight for keys and fact-view records, and
    /// keeps nothing more once it is full, so a program whose settlements never repeat a key cannot make it
    /// grow with the frames. A full share still answers what it holds.
    /// </summary>
    [Fact]
    public void FullShare_KeepsNothingMore_AndStillAnswers()
    {
        var level = LevelAt(0);
        var observations = new FrontEndTraversalObservations();
        var share = new SettlementShare(observations, capacity: 3);
        var keys = Enumerable.Range(0, 5).Select(i => SettlementShareTestKeys.TextKey($"k{i}", level, bound: null)).ToArray();
        foreach (var key in keys)
            share.Store(key, Settled());

        Assert.Equal(3, observations.SettlementShareStores);
        Assert.True(share.TryGet(keys[0], out _));
        Assert.True(share.TryGet(keys[2], out _));
        Assert.False(share.TryGet(keys[3], out _));
        Assert.False(share.TryGet(keys[4], out _));

        // The combined content and bound-owner key length crosses a weight boundary at 64 characters. Bound owners are
        // charged one character each and one per separator, whatever ids this process has issued.
        var weighed = new FrontEndTraversalObservations();
        var narrow = new SettlementShare(weighed, capacity: 2);
        narrow.Store(SettlementShareTestKeys.TextKey(new string('c', 64), level, bound: null), Settled());
        narrow.Store(SettlementShareTestKeys.TextKey("x", level, bound: null), Settled());
        Assert.Equal(1, weighed.SettlementShareStores);
        var owners = new[] { Owner(), Owner(), Owner() };
        var boundLength = 5;
        Assert.Equal(boundLength, Owners(owners)!.StableKeyLength);
        var content = new string('c', 64 - boundLength);
        var boundKey = SettlementShareTestKeys.TextKey(content, level, Owners(owners));
        Assert.Equal(1, SettlementShareTestKeys.TextKey(content[1..], level, Owners(owners)).Weight);
        Assert.Equal(2, boundKey.Weight);
        narrow = new SettlementShare(observations: null, capacity: 1);
        narrow.Store(boundKey, Settled());
        Assert.False(narrow.TryGet(boundKey, out _));

        var withViews = new SettlementShare(observations: null, capacity: 2);
        var facts = new VersionedFacts();
        var other = new VersionedFacts();
        withViews.Store(keys[0], Settled(views: [(facts, facts.ViewVersion), (other, other.ViewVersion)]));
        Assert.False(withViews.TryGet(keys[0], out _));
        withViews.Store(keys[1], Settled(views: [(facts, facts.ViewVersion)]));
        withViews.Store(keys[2], Settled());
        Assert.True(withViews.TryGet(keys[1], out _));
        Assert.False(withViews.TryGet(keys[2], out _));
    }

    // ── Bound owners ────────────────────────────────────────────────────────

    /// <summary>
    /// The bound owners of a settlement are one immutable set (<see cref="BoundOwnerSet"/>), equal by content:
    /// the same owners make the same key however the set was built, an owner is told apart by reference, and
    /// extending a set with owners it already holds returns the set itself. Two distinct sets are compared
    /// owner by owner only when their counts and fingerprints agree.
    /// </summary>
    [Fact]
    public void BoundOwnerSets_AreEqualByContent_AndComparedInFullOnlyWhenTheyAgree()
    {
        var observations = new FrontEndTraversalObservations();
        var a = SourceProvenance.ParseValid("1").Root;
        var b = a with { };
        var c = a with { };
        Assert.NotSame(a, b);
        Assert.Equal(a, b);
        Assert.Equal(a, c);
        var justA = BoundOwnerSet.With(current: null, [a], observations)!;
        var ab = BoundOwnerSet.With(justA, [b], observations)!;
        var ba = BoundOwnerSet.With(BoundOwnerSet.With(current: null, [b], observations), [a], observations)!;
        var abc = BoundOwnerSet.With(ab, [c, a], observations)!;

        Assert.Null(BoundOwnerSet.With(current: null, [], observations));
        Assert.Same(ab, BoundOwnerSet.With(ab, [a, b], observations));
        Assert.Same(ab, BoundOwnerSet.With(ab, [], observations));
        Assert.Equal(1, justA.Count);
        Assert.Equal(2, ab.Count);
        Assert.Equal(3, abc.Count);
        Assert.True(ab.Contains(a));
        Assert.True(ab.Contains(b));
        Assert.False(ab.Contains(c));
        // Extending a set leaves it as it was.
        Assert.False(justA.Contains(b));

        // One visit per owner offered to a set, whether or not the set already held it.
        var offered = observations.SettlementBoundOwnerVisits;
        Assert.Equal(8, offered);

        Assert.NotSame(ab, ba);
        Assert.True(ab.Equals(ba));
        Assert.Equal(ab.GetHashCode(), ba.GetHashCode());
        // The one comparison in full: two distinct sets of the same owners.
        Assert.Equal(offered + 2, observations.SettlementBoundOwnerVisits);

        Assert.True(ab.Equals(ab));
        Assert.False(ab.Equals(null));
        Assert.False(ab.Equals(justA));
        Assert.False(ab.Equals(abc));
        Assert.False(ab.Equals(Owners(a, c)));
        Assert.Equal(offered + 2, observations.SettlementBoundOwnerVisits);

        // A key holding either of the equal sets is one key.
        var level = LevelAt(0);
        var share = new SettlementShare(observations: null);
        share.Store(SettlementShareTestKeys.TextKey("reference", level, ab), Settled());
        Assert.True(share.TryGet(SettlementShareTestKeys.TextKey("reference", level, ba), out _));
        Assert.False(share.TryGet(SettlementShareTestKeys.TextKey("reference", level, justA), out _));
        Assert.False(share.TryGet(SettlementShareTestKeys.TextKey("reference", level, bound: null), out _));
    }

    [Fact]
    public void BoundOwnerSets_VerifyMembershipOnFingerprintCollision()
    {
        var owner = Owner();
        var left = Owners(owner, Owner())!;
        var right = Owners(owner, Owner())!;
        // Force a fingerprint collision without making production hashing configurable.
        foreach (var name in new[] { "_xor", "_sum" })
        {
            var field = typeof(BoundOwnerSet).GetField(name, BindingFlags.Instance | BindingFlags.NonPublic)!;
            field.SetValue(right, field.GetValue(left));
        }

        Assert.Equal(left.GetHashCode(), right.GetHashCode());
        Assert.False(left.Equals(right));
        Assert.False(right.Equals(left));
    }

    internal static string LiftedOwnerDefinition(int length, string owner)
        => $"{owner}(p) = {{\n" + ExposureOpenChainComplexityTests.Chain("open", length, "p + q", "    ")
            + ExposureOpenChainComplexityTests.Reader("open", "    ") + "    R(0)\n}\n";

    /// <summary>
    /// A chain whose terminal reads a name no level binds: every link's member lifts a parameter of its own, so the
    /// settlement walk binds one more owner at every link and no exact key ever repeats. No link reads any of those
    /// owners, so each walk below a link is answered by the footprint of the walk kept before it: 6N − 9 frames at the
    /// root and 8N − 6 in the owner, exactly the frames of the unlifted root and captured-terminal chains (formerly N²
    /// and N(N + 3)). Each extension visits the incoming reference's own owners instead of enumerating the accumulated
    /// set.
    /// </summary>
    [Theory]
    [InlineData("root-p")]
    [InlineData("open-pq")]
    public void LiftedTerminalChain_SettlesInLinearFrames_AndBoundOwnerVisitsStayWithinThem(string shape)
    {
        foreach (var length in new[] { 32, 64, 128, 512 })
        {
            var source = shape == "root-p" ? RootChain(length, last: "p") : LiftedOwnerDefinition(length, "O") + "O(1)";
            var observations = new FrontEndTraversalObservations();
            var root = ExposureOpenChainComplexityTests.Exposed(source, observations);

            var frames = observations.RequiredAncestorSettlementFrames;
            Assert.Equal(shape == "root-p" ? 6L * length - 9 : 8L * length - 6, frames);
            Assert.Equal(shape == "root-p" ? length - 3 : length - 2, observations.SettlementShareHits);
            Assert.Equal(observations.SettlementShareHits, observations.SettlementShareCandidateHits);
            Assert.Equal(observations.SettlementShareHits, observations.SettlementShareCandidateVisits);
            // The nested shape reads its owner's p (absent) at three frames per link; the root shape reads none.
            Assert.Equal(shape == "root-p" ? 0 : 3L * length, observations.SettlementFootprintWork);
            Assert.InRange(observations.SettlementBoundOwnerVisits, 1, frames);

            if (shape != "open-pq")
                continue;

            // The lifted input q is each member's own parameter: what escapes is the owner's p, exactly as
            // in the captured-terminal chain.
            var owner = ExposureOpenChainComplexityTests.Member(root, "O").Value;
            ExposureOpenChainComplexityTests.AssertRequires(ExposureOpenChainComplexityTests.Member(owner, "R"), ("p", 0));
            for (var i = 1; i <= length; i++)
            {
                ExposureOpenChainComplexityTests.AssertRequires(ExposureOpenChainComplexityTests.Member(owner, $"P{i}"));
                ExposureOpenChainComplexityTests.AssertRequires(ExposureOpenChainComplexityTests.Member(owner, $"P{i}", $"A{i}"), ("p", 1));
            }
        }
    }

    /// <summary>
    /// The audit's reproduction (2026-11-14, § 1.10): <c>P{i} = { public A(x) = P{i-1}.A(1) + 1 }</c> over
    /// <c>P0 = { public A(x) = x + 1 }</c>, root row <c>0</c>. Every link's member OWNS a written parameter;
    /// <paramref name="argument"/> <c>"x"</c> makes every link also read and forward it.
    /// </summary>
    internal static string ExplicitParameterMemberChain(int length, string argument = "1")
    {
        var source = new System.Text.StringBuilder("P0 = { public A(x) = x + 1 }\n");
        for (var i = 1; i <= length; i++)
            source.Append($"P{i} = {{ public A(x) = P{i - 1}.A({argument}) + 1 }}\n");
        return source.Append("0\n").ToString();
    }

    /// <summary>
    /// A member chain whose links own a parameter, written here, read or not, binds one more owner at every link
    /// exactly as the lifted-terminal chain does, so no exact settlement key repeats (formerly D² frames). No link
    /// reads a bound owner — each member's parameter is its own, and nothing escapes any link — so every footprint is
    /// empty and each top-level settlement reuses the walk below its own link after three frames: exactly 4D − 4
    /// frames, D − 2 share hits, one footprint compared per hit and none read, and 2D − 1 bound-owner visits. The
    /// frames are charged to the operation (<see cref="ExposureSettlementFrameChargeTests"/>).
    /// </summary>
    [Theory]
    [InlineData("1")]
    [InlineData("x")]
    public void ExplicitParameterMemberChain_SettlesInLinearFrames(string argument)
    {
        foreach (var length in new[] { 16, 128, 512, 2048 })
        {
            var observations = new FrontEndTraversalObservations();
            var root = ExposureOpenChainComplexityTests.Exposed(ExplicitParameterMemberChain(length, argument), observations);

            Assert.Equal(4L * length - 4, observations.RequiredAncestorSettlementFrames);
            Assert.Equal(length - 2, observations.SettlementShareHits);
            Assert.Equal(length - 2, observations.SettlementShareCandidateHits);
            Assert.Equal(length - 2, observations.SettlementShareCandidateVisits);
            Assert.Equal(3L * length - 2, observations.SettlementShareStores);
            Assert.Equal(0, observations.SettlementFootprintWork);
            Assert.Equal(2L * length - 1, observations.SettlementBoundOwnerVisits);

            for (var i = 0; i <= length; i++)
            {
                ExposureOpenChainComplexityTests.AssertRequires(ExposureOpenChainComplexityTests.Member(root, $"P{i}"));
                ExposureOpenChainComplexityTests.AssertRequires(ExposureOpenChainComplexityTests.Member(root, $"P{i}", "A"));
            }
        }
    }

    [Fact]
    public void LiftedTerminalChain_AllocationGrowthStaysBelowCubic()
    {
        static long Allocated(int length)
        {
            var source = RootChain(length, last: "p");
            var observations = new FrontEndTraversalObservations();
            var before = GC.GetAllocatedBytesForCurrentThread();
            ExposureOpenChainComplexityTests.Exposed(source, observations);
            return GC.GetAllocatedBytesForCurrentThread() - before;
        }

        Allocated(32);
        var small = Allocated(128);
        var large = Allocated(512);
        Assert.True(large < 24 * small, $"Allocated {small:N0} and {large:N0} bytes at 128 and 512 links.");
    }

    /// <summary>
    /// An earlier lifted chain competes with a later captured chain for the share's capacity (the admission weights of
    /// <see cref="SettlementShare.Key.Weight"/>): the captured chain still settles in linear frames. Before footprints
    /// the lifted chain alone stored one entry per frame of its quadratic walk; it now settles in linear frames too.
    /// </summary>
    [Fact]
    public void LiftedChain_DoesNotCrowdLaterCapturedChainOutOfTheShare()
    {
        const int liftedLength = 150;
        const int capturedLength = 250;
        var lifted = LiftedOwnerDefinition(liftedLength, "Lifted");
        var captured = ExposureOpenChainComplexityTests.NestedOwnerChain(capturedLength, last: "p");
        var observations = new FrontEndTraversalObservations();

        var parsed = Parser.ParseObserved(lifted + captured, options: null, observations);

        Assert.Empty(parsed.Diagnostics);
        var owner = ExposureOpenChainComplexityTests.Member(parsed.Root, "O").Value;
        ExposureOpenChainComplexityTests.AssertRequires(ExposureOpenChainComplexityTests.Member(owner, "R"), ("p", 0));
        Assert.InRange(observations.RequiredAncestorSettlementFrames, 1, 8L * liftedLength + 8 * capturedLength + 32);
    }

    // ── Reproducible admission (2026-11-20) ─────────────────────────────────────

    /// <summary>
    /// A reference key's admission charge is the length of its key text with every process-wide id in it — the origin's
    /// requirement identity and each bound owner's id — written at its widest, 19 digits: a function of the reference's
    /// structure, never shorter than the key itself, and what the share's key carries.
    /// </summary>
    [Fact]
    public void ReferenceKeyCharge_IsItsKeyWithEveryIdAtItsWidest()
    {
        var root = SourceProvenance.ParseValid("F(a) = a\nG(b) = b\n0").Root;
        var (owner, other) = (root.Properties[0].Value, root.Properties[1].Value);
        var context = AnalyzedStaticStructures.ForBoundAst(root);
        var widestId = new string('9', SummaryReference.StableIdWidth);
        Assert.Equal(long.MaxValue.ToString(System.Globalization.CultureInfo.InvariantCulture).Length, widestId.Length);
        foreach (var openPath in new[] { false, true })
        foreach (var selection in Enum.GetValues<PendingSelection>())
        foreach (var members in new string[][] { [], ["Sub"], ["Sub", "Q1234567890"] })
        foreach (var bound in new Algorithm[][] { [], [owner], [owner, other] })
        {
            var reference = new PendingReference("Head", members, context, bound, openPath, selection);
            var origin = selection == PendingSelection.Lexical
                ? $"completed:{widestId}:{openPath}"
                : $"completed:{widestId}:{openPath}:{selection}";
            var widest = SummaryReference.KeyParts([
                SummaryReference.KeyParts([origin, "Head", SummaryReference.KeyParts(members)]),
                string.Join(",", bound.Select(_ => widestId))]);
            Assert.Equal(widest.Length, reference.StableContentKeyLength);
            Assert.InRange(reference.ContentKey.Length, 1, reference.StableContentKeyLength);
            var key = new SettlementShare.Key(reference, LevelAt(0), Bound: null);
            Assert.Same(reference.ContentKey, key.Content);
            Assert.Equal(reference.StableContentKeyLength, key.ContentLength);
        }

        // A raw path has no origin id; its bound owners are still ids.
        var raw = new SummaryReference("A", ["B"], [owner]);
        Assert.Equal(SummaryReference.KeyParts([SummaryReference.KeyParts(["", "A", SummaryReference.KeyParts(["B"])]), widestId]).Length,
            raw.StableContentKeyLength);

        // Virtual widths may exceed the longest actual string. They must still put such a key over capacity.
        var length = SummaryReference.StableBoundOwnersKeyLength(int.MaxValue);
        Assert.Equal(20L * int.MaxValue - 1, length);
        Assert.True(new SettlementShare.Key("x", LevelAt(0), Owners(owner), length).Weight > SettlementShare.DefaultCapacity);
    }

    /// <summary>
    /// What the share retains is a function of the program: the lifted and captured chains retain the same weight before
    /// and after the process issues unrelated owner identities and scope keys. The weights formerly counted the ids'
    /// decimal digits, so ten million such ids took this program from 9,341 to 15,720 units, and at a capacity of 9,456
    /// units from 2,324 kept settlements and 9,074 frames to 1,110 and 70,612 (measured with a scratch capacity).
    /// </summary>
    [Fact]
    public void RetainedWeight_DoesNotDependOnIdsIssuedEarlier()
    {
        var source = LiftedOwnerDefinition(150, "Lifted") + ExposureOpenChainComplexityTests.NestedOwnerChain(250, last: "p");
        (long Weight, long Stores, long Frames) Settle()
        {
            var observations = new FrontEndTraversalObservations();
            Assert.Empty(Parser.ParseObserved(source, options: null, observations).Diagnostics);
            return (observations.SettlementShareRetainedWeight, observations.SettlementShareStores, observations.RequiredAncestorSettlementFrames);
        }

        var before = Settle();
        var template = SourceProvenance.ParseValid("1").Root;
        for (var i = 0; i < 200_000; i++)
        {
            OwnerQualifiedParameter.OwnerKey(template with { });
            _ = new StaticScopeKey(parent: null, template);
        }

        Assert.Equal(before, Settle());
        Assert.Equal((8_678L, 2_792L, 3_188L), before);
    }
}
