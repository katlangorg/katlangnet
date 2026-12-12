using System.Globalization;
using System.Text;
using KatLang.ParserFuzz;
using static KatLang.ParserFuzz.ConsultedLevelReentryFamily;

namespace KatLang.Tests;

using Landing = ExposureConsultedLevelLandingTests;
using Mode = PropertyExposureResolver.SettlementShareMode;

/// <summary>
/// The consulted-level re-entry family (<see cref="ConsultedLevelReentryFamily"/>; THE CONSULTED LEVEL IS A LANDING,
/// <c>docs/design/language-rules/evaluator-and-hosting.md</c>): generated programs in which a reader inside <c>L</c>
/// selects <c>L</c>'s member <c>D</c> through <c>L</c>'s name, a transparent alias or the enclosing <c>M</c>'s name, and a
/// later reader selects it from outside, each with a control whose binding is owned at an outer level. The base holds
/// 27 re-entry cases; the extensions add 9 qualified re-entry cases (<c>M.L.D</c>), the absence series (the landing
/// tests' hand-written deeper program, verbatim, then with <c>SettlementShare.MaxFootprint</c> absent owners and one
/// more), one recovery tree, the shared-settlement series (the series' program with <c>M</c>'s own reader <c>Z</c>,
/// at 15, 16 and 17 absent owners), the bound-owner series (the qualified member reader's program inside 13 to 16
/// enclosing owners whose parameters <c>U</c> reads) and the mixed-footprint series (that program inside 8 enclosing
/// owners, with <c>D</c> also reading 6, 7 or 8 absent owners in a branch no run takes). The frontend fuzz seed
/// <c>px_consulted_level_reentry</c> is one case, verbatim (<see cref="FrontEndCaptureOwnerDepthInvariantTests"/> keeps
/// the seed file itself).
///
/// <para><b>Admission</b> (every case): the frontend fuzz target's applicable checks pass, the program reports exactly
/// its constructed diagnostics (none for a clean case), every settlement share mode publishes the unshared settlement's
/// diagnostics and metadata with no requirement that no level of its chain can supply
/// (<see cref="ExposureConsultedLevelLandingTests"/>'s harness), and C#'s classification of every declaration, those
/// written inside expressions included, is the constructed one. Both engines return the constructed value of a clean
/// case and refuse the recovery tree with its diagnostics.</para>
///
/// <para><b>Lean.</b> <c>lean/CoreTests/ConsultedLevelReentryFamily.lean</c> holds each clean case's unmodified
/// front-end tree and requires Lean's own derivation (<c>derivedExposures</c>, from the tree with its carried metadata
/// erased) to state the constructed classification of every declaration. <c>MayCaptureCallsLeanArtifactTests</c> lists
/// the same trees, so the Q-59 comparison with C#'s carried metadata and its three controls run on them in
/// <c>lean/KatLangArityLaws/ExposureJudgmentCorpus.lean</c>. The recovery tree is outside that domain: the exposure
/// judgment concerns elaborated source, and Lean has no surface front end to recover with, so its pins are C#'s alone.</para>
///
/// <para><b>What the suite cannot show</b>: that the landing is what the re-entry cases depend on. That needs a build
/// without it, which is a scratch experiment (<c>docs/design/differential-observations.md</c>, "Consulted-level
/// re-entry family", records the receipts). On 2026-12-04 removing the landing gave the outside reader <c>z@-1</c>
/// in 43 cases in both sharing modes: 39 earlier ones and the four bound-owner re-entry cases, at every count. Two
/// shared-settlement cases, at 15 and 16 owners, also gained that capture in ExactBoundOwners alone: that share keeps
/// one settlement per key, so the inside reader's, which only the missing landing lets it keep, replaces <c>Z</c>'s
/// there and answers <c>X</c>, while Footprint keeps both and <c>Z</c>'s answers first. All 47 outer-binding controls
/// kept their classification. On 2026-12-06 it gave that capture in 46 cases in both sharing modes, the three
/// mixed-footprint re-entry cases among them, with no exact entry replaced in that series, and in the same two in
/// ExactBoundOwners alone. All 50 controls kept their classification, and Lean's Q-59 comparison of the regenerated
/// landing-removed trees reported exactly the 45 clean cases that change in Footprint. With the landing no case
/// replaces an exact entry (one settlement per exact key, the owner decision of 2026-12-06).</para>
/// </summary>
public sealed class ConsultedLevelReentryFamilyTests
{
    private const string ArtifactPath = "lean/CoreTests/ConsultedLevelReentryFamily.lean";
    private const string SeedId = "clr/root-level/name-member/row-name";
    private const string HandwrittenId = "clr/wrapped-both/qualified-nested/deeper-qualified";

    /// <summary>
    /// The cases Lean derives: every case but the recovery tree. Since the owner decision of 2026-12-09 (Option B) 57 of
    /// them are refused before they run, for their never-passing reads alone
    /// (<see cref="ConsultedLevelReentryCase.ExpectedNeverPassingReads"/>); the front end still publishes their trees and
    /// classifications.
    /// </summary>
    private static readonly IReadOnlyList<ConsultedLevelReentryCase> CleanCases = [.. Cases.Where(static c => !c.Recovering)];

    /// <summary>
    /// The front end reported nothing but never-passing reads (owner decision of 2026-12-09, Option B), a pass that runs
    /// after the exposure resolution and changes none of the observations or metadata these series compare.
    /// </summary>
    private static void AssertAtMostNeverPassingReads(IEnumerable<Diagnostic> diagnostics)
        => Assert.All(diagnostics, static diagnostic => Assert.True(SourceProvenance.IsNeverPassingRead(diagnostic), diagnostic.Message));

    public static TheoryData<string> CaseIds()
    {
        var data = new TheoryData<string>();
        foreach (var reentryCase in Cases)
            data.Add(reentryCase.Id);
        return data;
    }

    private static ConsultedLevelReentryCase CaseById(string id) => Cases.Single(reentryCase => reentryCase.Id == id);

    private static bool InBase(ConsultedLevelReentryCase c) => c.Route != Route.Qualified && !c.Recovering;

    // ── The family ──────────────────────────────────────────────────────────

    /// <summary>
    /// The family's shape. The base: every (route, inside reader, outside reader) of its first three routes and inside
    /// readers once among the re-entry cases, each binding and the outside alias spread over the levels of every other
    /// factor. Qualified re-entry: every base (inside reader, outside reader) once, always wrapped, each outside route
    /// once per inside reader and per outside reader. The absence series: the hand-written shape at no absent owner, a
    /// full absence record and one owner past it. One recovery tree. The shared-settlement series: the absence series'
    /// shape with <c>M</c>'s own reader at 15, 16 and 17 absent owners. The bound-owner series: the qualified member
    /// reader's shape with the deeper outside reader inside 13 to 16 enclosing owners. The mixed-footprint series: that
    /// shape inside 8 enclosing owners with 6, 7 and 8 absent owners, last. Every
    /// re-entry case has one control that differs from it in the binding alone, and the base comes first.
    /// </summary>
    [Fact]
    public void TheFamily_TakesEveryShapeOnce_WithOneOuterBindingControlEach()
    {
        Assert.Equal(100, Cases.Count);
        Assert.Equal(Cases.Count, Cases.Select(static c => c.Id).Distinct(StringComparer.Ordinal).Count());
        Assert.Equal(Cases.Count, Cases.Select(static c => c.LeanName).Distinct(StringComparer.Ordinal).Count());
        Assert.Equal(Cases.Count, Cases.Select(static c => c.Source).Distinct(StringComparer.Ordinal).Count());
        Assert.Equal(54, Cases.TakeWhile(InBase).Count());
        Assert.Equal(54, Cases.Count(InBase));

        var reentry = Cases.Where(static c => !c.IsControl).ToList();
        var controls = Cases.Where(static c => c.IsControl).ToList();
        Assert.Equal(50, reentry.Count);
        Assert.All(reentry, static c => Assert.True(c.ReadsLevelBinder));
        Assert.All(controls, static c => Assert.False(c.ReadsLevelBinder));
        Assert.Equal(reentry.Select(static c => c with { Binding = Binding.WrappedOuter }), controls);

        // The base.
        Route[] baseRoutes = [Route.Name, Route.AliasInside, Route.AliasOutside];
        InsideReader[] baseHolders = [InsideReader.Member, InsideReader.Argument, InsideReader.List];
        var baseReentry = reentry.Where(InBase).ToList();
        Assert.Equal(27, baseReentry.Count);
        Assert.Equal(27, baseReentry.Select(static c => (c.Route, c.Inside, c.Outside)).Distinct().Count());
        Assert.All(baseReentry, static c => Assert.True(c.AbsentOwners == 0 && c.OutsideRoute != OutsideRoute.Qualified));
        foreach (var binding in new[] { Binding.RootLevel, Binding.WrappedLevel, Binding.WrappedBoth })
        {
            var ofBinding = baseReentry.Where(c => c.Binding == binding).ToList();
            Assert.Equal(9, ofBinding.Count);
            foreach (var route in baseRoutes)
                Assert.Equal(3, ofBinding.Count(c => c.Route == route));
            foreach (var inside in baseHolders)
                Assert.Equal(3, ofBinding.Count(c => c.Inside == inside));
            foreach (var outside in Enum.GetValues<OutsideReader>())
                Assert.Equal(3, ofBinding.Count(c => c.Outside == outside));
            Assert.Equal(3, ofBinding.Count(static c => c.OutsideRoute == OutsideRoute.Alias));
        }

        foreach (var route in baseRoutes)
            Assert.Equal(3, baseReentry.Count(c => c.Route == route && c.OutsideRoute == OutsideRoute.Alias));
        foreach (var inside in baseHolders)
            Assert.Equal(3, baseReentry.Count(c => c.Inside == inside && c.OutsideRoute == OutsideRoute.Alias));
        foreach (var outside in Enum.GetValues<OutsideReader>())
            Assert.Equal(3, baseReentry.Count(c => c.Outside == outside && c.OutsideRoute == OutsideRoute.Alias));

        // Qualified re-entry: M.L.D needs M, so every binding is wrapped.
        var qualified = reentry.Where(static c => c.Route == Route.Qualified && !c.InAbsenceSeries && c.BoundOwners == 0).ToList();
        Assert.Equal(9, qualified.Count);
        Assert.Equal(9, qualified.Select(static c => (c.Inside, c.Outside)).Distinct().Count());
        Assert.All(qualified, c => Assert.Contains(c.Inside, baseHolders));
        Assert.All(qualified, static c => Assert.True(c.AbsentOwners == 0 && !c.Recovering));
        Assert.Equal(5, qualified.Count(static c => c.Binding == Binding.WrappedLevel));
        Assert.Equal(4, qualified.Count(static c => c.Binding == Binding.WrappedBoth));
        foreach (var outsideRoute in Enum.GetValues<OutsideRoute>())
        {
            Assert.Equal(3, qualified.Count(c => c.OutsideRoute == outsideRoute));
            foreach (var inside in baseHolders)
                Assert.Equal(1, qualified.Count(c => c.OutsideRoute == outsideRoute && c.Inside == inside));
            foreach (var outside in Enum.GetValues<OutsideReader>())
                Assert.Equal(1, qualified.Count(c => c.OutsideRoute == outsideRoute && c.Outside == outside));
        }

        Assert.All(Cases.Where(static c => c.Route == Route.Qualified || c.OutsideRoute == OutsideRoute.Qualified),
            static c => Assert.True(c.Wrapped, c.Id));

        // The absence series: the hand-written shape, with no absent owner, a full record and one owner past it.
        const int full = PropertyExposureResolver.SettlementShare.MaxFootprint;
        var series = reentry.Where(static c => c.InAbsenceSeries && !c.ReaderInM).ToList();
        Assert.Equal([0, full, full + 1], series.Select(static c => c.AbsentOwners));
        Assert.All(series, static c => Assert.Equal(
            (Binding.WrappedBoth, Route.Qualified, OutsideReader.Deeper, OutsideRoute.Qualified, false),
            (c.Binding, c.Route, c.Outside, c.OutsideRoute, c.Recovering)));
        Assert.All(Cases.Where(static c => c.AbsentOwners > 0 && !c.InMixedFootprintSeries), static c => Assert.True(c.InAbsenceSeries, c.Id));

        // The recovery tree.
        var recovery = Assert.Single(reentry, static c => c.Recovering);
        Assert.Equal((Binding.RootLevel, Route.Name, InsideReader.Member, OutsideReader.Member, OutsideRoute.Name, 0),
            (recovery.Binding, recovery.Route, recovery.Inside, recovery.Outside, recovery.OutsideRoute, recovery.AbsentOwners));

        // The shared-settlement series: the absence series' shape with M's own reader.
        var shared = reentry.Where(static c => c.ReaderInM).ToList();
        Assert.Equal([full - 1, full, full + 1], shared.Select(static c => c.AbsentOwners));
        Assert.All(shared, static c => Assert.True(c.InAbsenceSeries && c.Binding == Binding.WrappedBoth && !c.Recovering, c.Id));
        Assert.Equal(6, Cases.Count(static c => c.ReaderInM));
        Assert.All(Cases.SkipLast(14).TakeLast(6), static c => Assert.True(c.ReaderInM, c.Id));

        // The bound-owner series: the qualified member reader's shape with the deeper outside reader. Its counts put the
        // root's footprint below, at and past the limit in the re-entry case, and in the control one owner later.
        var bound = reentry.Where(static c => c.BoundOwners > 0 && !c.InMixedFootprintSeries).ToList();
        Assert.Equal([full - 3, full - 2, full - 1, full], bound.Select(static c => c.BoundOwners));
        Assert.All(bound, static c => Assert.Equal(
            (Binding.WrappedBoth, Route.Qualified, InsideReader.Member, OutsideReader.Deeper, OutsideRoute.Qualified, 0, false, false),
            (c.Binding, c.Route, c.Inside, c.Outside, c.OutsideRoute, c.AbsentOwners, c.Recovering, c.ReaderInM)));
        Assert.Equal(8, Cases.Count(static c => c.BoundOwners > 0 && !c.InMixedFootprintSeries));
        Assert.All(Cases.SkipLast(6).TakeLast(8), static c => Assert.True(c.BoundOwners > 0 && c.AbsentOwners == 0, c.Id));
        Assert.All(Cases.Where(static c => c.BoundOwners > 0), static c => Assert.False(c.DeclaresApply, c.Id));

        // The mixed-footprint series: that shape inside half as many enclosing owners, with absent owners read too, last.
        // Its counts put the root's present and missing memberships together at and past the limit in the re-entry case,
        // and in the control one owner later.
        const int half = full / 2;
        var mixed = reentry.Where(static c => c.InMixedFootprintSeries).ToList();
        Assert.Equal([half - 2, half - 1, half], mixed.Select(static c => c.AbsentOwners));
        Assert.All(mixed, static c => Assert.Equal(
            (Binding.WrappedBoth, Route.Qualified, InsideReader.Member, OutsideReader.Deeper, OutsideRoute.Qualified, half, false, false),
            (c.Binding, c.Route, c.Inside, c.Outside, c.OutsideRoute, c.BoundOwners, c.Recovering, c.ReaderInM)));
        Assert.Equal(6, Cases.Count(static c => c.InMixedFootprintSeries));
        Assert.All(Cases.TakeLast(6), static c => Assert.True(c.InMixedFootprintSeries, c.Id));
        Assert.Equal(98, CleanCases.Count);
    }

    /// <summary>
    /// The seed and the hand-written program are kept and are cases: the tracked frontend seed's text is exactly the
    /// re-entry case whose factors are all at their first level, which is the landing tests' row-reader shape, and the
    /// absence series starts at the landing tests' deeper shape, verbatim. Every other case is a different program to
    /// the front end: no two cases publish the same parse and requirement fingerprints, and the readers the landing
    /// protects sit at six different positions, and at five more inside the enclosing owners of the bound-owner and
    /// mixed-footprint series.
    /// </summary>
    [Fact]
    public void TheFamily_HoldsTheSeedVerbatim_AndReachesDifferentCases()
    {
        var path = Path.Combine(RepoRoot.Find(), "dotnet", "fuzz", "KatLang.ParserFuzz", "FrontendTestcases", "px_consulted_level_reentry");
        var seedCase = CaseById(SeedId);
        Assert.Equal(File.ReadAllBytes(path), Encoding.UTF8.GetBytes(seedCase.Source));
        Assert.Equal(Landing.ReentryShape("row reader"), seedCase.Source);
        Assert.Equal((Binding.RootLevel, Route.Name, InsideReader.Member, OutsideReader.Row, OutsideRoute.Name),
            (seedCase.Binding, seedCase.Route, seedCase.Inside, seedCase.Outside, seedCase.OutsideRoute));
        Assert.Same(Cases[0], seedCase);

        var handwritten = CaseById(HandwrittenId);
        Assert.Equal(Landing.ReentryShape("deeper levels"), handwritten.Source);
        Assert.Same(Cases.First(static c => c.InAbsenceSeries), handwritten);

        var metadata = Cases.Select(static c => Landing.Parse(c.Source, Mode.Footprint).Metadata).ToList();
        Assert.Equal(Cases.Count, metadata.Distinct(StringComparer.Ordinal).Count());

        var protectedReaders = Cases.Where(static c => !c.IsControl && c.BoundOwners == 0)
            .Select(static c => string.Join("/", c.ExpectedDeclarations.Single(d => d.Name == "X").Path))
            .Distinct(StringComparer.Ordinal)
            .Order(StringComparer.Ordinal)
            .ToList();
        Assert.Equal(["#/#/X", "#/M/#/X", "#/M/P/R/X", "#/M/P/X", "#/P/R/X", "#/P/X"], protectedReaders);

        // The readers of the bound-owner and mixed-footprint series: P.R.X in M, inside each count of enclosing owners.
        var enclosed = Cases.Where(static c => !c.IsControl && c.BoundOwners > 0).ToList();
        Assert.All(enclosed, static c => Assert.Equal(
            "#/" + string.Concat(Enumerable.Range(1, c.BoundOwners).Select(static k => FormattableString.Invariant($"W{k}/"))) + "M/P/R/X",
            string.Join("/", c.ExpectedDeclarations.Single(d => d.Name == "X").Path)));
        Assert.Equal(5, enclosed.Select(static c => c.BoundOwners).Distinct().Count());
    }

    /// <summary>
    /// THE ABSENCE SERIES CROSSES THE RECORD'S LIMIT (<c>SettlementShare.MaxFootprint</c>; a record one entry past it is
    /// unavailable, never truncated, and holds from its own site alone), observed through the share's own counter of
    /// frames whose absence record became unavailable (<see cref="FrontEndTraversalObservations.SettlementAbsenceOverflows"/>)
    /// in every share mode. Each absent owner <c>Qk</c> is one entry of every record that reads <c>D</c>'s walk. In a
    /// control those records list the owners alone: none overflows at <c>MaxFootprint</c> owners, and records overflow
    /// one owner later. In a re-entry case the outside reader's records also list <c>L</c>, whose <c>z</c> is on no level
    /// of its chain, so they overflow already at <c>MaxFootprint</c>; the settlements whose site <c>L</c>'s chain holds
    /// list the owners alone, like the control's, and overflow only at <c>MaxFootprint + 1</c>, so more frames overflow
    /// there. The inside reader's settlement, keyed at <c>M</c> and computed from <c>L</c>, is one of them: an
    /// instrumented scratch build logged its record full (16 entries, kept) at <c>MaxFootprint</c> and unavailable at
    /// <c>MaxFootprint + 1</c> (the differential-observations receipts). Removing the outside read isolates the
    /// inside reader's contribution to the counter. Removing both reads supplies a baseline at the same owner count.
    /// </summary>
    [Fact]
    public void TheAbsenceSeries_CrossesTheRecordLimit_BetweenItsFullAndPastCases()
    {
        var series = Cases.Where(static c => c.InAbsenceSeries && !c.ReaderInM).ToDictionary(static c => (c.IsControl, c.AbsentOwners));
        const int full = PropertyExposureResolver.SettlementShare.MaxFootprint;
        foreach (var mode in new[] { Mode.Footprint, Mode.ExactBoundOwners, Mode.Unshared })
        {
            Assert.Equal(0L, Overflows(false, 0));
            Assert.Equal(0L, Overflows(true, 0));
            Assert.Equal(0L, Overflows(true, full));
            Assert.True(Overflows(true, full + 1) > 0, $"{mode}: no record of the control overflows past the limit");
            var atLimit = Overflows(false, full);
            Assert.True(atLimit > 0, $"{mode}: no record that lists L as well overflows at the limit");
            Assert.True(Overflows(false, full + 1) > atLimit, $"{mode}: expected additional overflows past the limit");

            var insideAtLimit = WithoutOutsideRead(full);
            var insidePastLimit = WithoutOutsideRead(full + 1);
            Assert.Equal(0L, CountOverflows(insideAtLimit));
            Assert.True(CountOverflows(insidePastLimit) > 0, $"{mode}: the inside read never overflowed");
            const string insideRead = "public B = M.L.D + w";
            Assert.Contains(insideRead, insidePastLimit, StringComparison.Ordinal);
            Assert.Equal(0L, CountOverflows(insidePastLimit.Replace(insideRead, "public B = w", StringComparison.Ordinal)));

            long Overflows(bool control, int absent)
                => CountOverflows(series[(control, absent)].Source);

            long CountOverflows(string source)
            {
                var published = Landing.Parse(source, mode);
                AssertAtMostNeverPassingReads(published.Diagnostics);
                return published.Observations.SettlementAbsenceOverflows;
            }
        }

        string WithoutOutsideRead(int owners)
        {
            const string outsideRead = "public X = M.L.D + r";
            var source = series[(false, owners)].Source;
            Assert.Contains(outsideRead, source, StringComparison.Ordinal);
            return source.Replace(outsideRead, "public X = r", StringComparison.Ordinal);
        }
    }

    /// <summary>
    /// THE SHARED-SETTLEMENT SERIES: A REUSED UNAVAILABLE RESULT IS ABSORBED, AND AN UNAVAILABLE RECORD ANSWERS NO OTHER
    /// SITE. <c>M</c>'s level is settled before <c>L</c>'s and <c>P</c>'s, so <c>M</c>'s own reader <c>Z</c> computes the
    /// settlement of <c>D</c>'s walk from <c>M</c> first, and the share keeps it. The outside reader <c>X</c> asks for
    /// the same key from the same site and, in Footprint and ExactBoundOwners, takes that settlement with its absence
    /// record. The inside reader asks for the key from <c>L</c>. It is refused when the record names <c>L</c> (every
    /// re-entry case) or is unavailable, and it takes the settlement otherwise. The record lists the absent owners, and
    /// in the re-entry case <c>L</c> too: it is unavailable from <c>MaxFootprint</c> owners in the re-entry case and
    /// past them in the control. Each case is compared with the same program whose <c>Z</c> does not read <c>D</c>
    /// (<c>public Z = m</c>), in every share mode:
    /// <list type="bullet">
    /// <item>the three modes count the same overflows, and <c>Z</c>'s read adds some exactly when the record it settles is
    /// unavailable. In the sharing modes the frames that become unavailable through <c>X</c> took the record from the
    /// share; in Unshared each computed it again;</item>
    /// <item>in the sharing modes <c>Z</c>'s read adds fewer frames than there are owners, because <c>X</c> (and in the
    /// admitted control the inside reader) no longer walks them. In Unshared it adds more;</item>
    /// <item>in Footprint the reuse adds an exact-key hit exactly when the record is unavailable: the settlement's footprint
    /// counts the same owners, so it is past <c>MaxFootprint</c> too, and the share keeps the settlement for its exact
    /// bound owners. A settlement at the limit is a footprint candidate. ExactBoundOwners keeps no candidates;</item>
    /// <item>in the sharing modes <c>Z</c>'s read adds exactly one absence refusal, the inside reader's, when the record
    /// names <c>L</c> or is unavailable. Otherwise it adds none, and the inside reader's taking the settlement removes
    /// frames.</item>
    /// </list>
    /// An instrumented scratch build logged each of these reuses with the record it carried (the differential-observations
    /// receipts).
    /// </summary>
    [Fact]
    public void TheSharedSettlementSeries_AbsorbsTheReusedRecord_AndAnswersNoOtherSiteWhenItIsUnavailable()
    {
        const int full = PropertyExposureResolver.SettlementShare.MaxFootprint;
        const string thirdRead = "public Z = M.L.D + m";
        var series = Cases.Where(static c => c.ReaderInM).ToDictionary(static c => (c.IsControl, c.AbsentOwners));
        Assert.Equal(6, series.Count);
        foreach (var ((control, owners), sharedCase) in series)
        {
            var unavailable = owners > (control ? full : full - 1);
            var refused = !control || unavailable;
            Assert.Contains(thirdRead, sharedCase.Source, StringComparison.Ordinal);
            var unread = sharedCase.Source.Replace(thirdRead, "public Z = m", StringComparison.Ordinal);
            var unreadReference = Landing.Parse(unread, Mode.Unshared);
            var overflows = new List<long>();
            foreach (var mode in new[] { Mode.Footprint, Mode.ExactBoundOwners, Mode.Unshared })
            {
                var label = $"{sharedCase.Id}, {mode}";
                var reader = Landing.Parse(sharedCase.Source, mode);
                var baseline = mode == Mode.Unshared ? unreadReference : Landing.Parse(unread, mode);
                AssertAtMostNeverPassingReads(reader.Diagnostics);
                AssertAtMostNeverPassingReads(baseline.Diagnostics);
                Assert.Equal(unreadReference.Metadata, baseline.Metadata);
                var withRead = reader.Observations;
                var withoutRead = baseline.Observations;
                overflows.Add(withRead.SettlementAbsenceOverflows);
                if (unavailable)
                    Assert.True(withRead.SettlementAbsenceOverflows > withoutRead.SettlementAbsenceOverflows,
                        $"{label}: {withRead.SettlementAbsenceOverflows} overflows, {withoutRead.SettlementAbsenceOverflows} without Z's read");
                else
                {
                    Assert.Equal(0L, withRead.SettlementAbsenceOverflows);
                    Assert.Equal(0L, withoutRead.SettlementAbsenceOverflows);
                }
                var frames = withRead.RequiredAncestorSettlementFrames - withoutRead.RequiredAncestorSettlementFrames;
                Assert.Equal(0L, withoutRead.SettlementAbsenceRefusals);
                if (mode == Mode.Unshared)
                {
                    Assert.True(frames > owners, $"{label}: Z's read added {frames} frames");
                    Assert.Equal(0L, withRead.SettlementShareHits);
                    continue;
                }

                Assert.True(frames < owners, $"{label}: Z's read added {frames} frames");
                Assert.True((refused ? 1 : 0) == withRead.SettlementAbsenceRefusals, $"{label}: {withRead.SettlementAbsenceRefusals} refusals");
                if (!refused)
                    Assert.True(frames < 0, $"{label}: the inside reader did not take Z's settlement ({frames} frames)");
                if (mode == Mode.ExactBoundOwners)
                {
                    Assert.Equal(0L, withRead.SettlementShareCandidateHits);
                    continue;
                }

                var exactHits = withRead.SettlementShareHits - withRead.SettlementShareCandidateHits
                    - (withoutRead.SettlementShareHits - withoutRead.SettlementShareCandidateHits);
                Assert.True((unavailable ? 1 : 0) == exactHits, $"{label}: Z's read added {exactHits} exact-key hits");
            }

            Assert.All(overflows, count => Assert.Equal(overflows[0], count));
        }
    }

    /// <summary>
    /// THE BOUND-OWNER SERIES: A REUSED SETTLEMENT PASSES ITS FOOTPRINT'S LIMIT WHILE EVERY ABSENCE RECORD STAYS COMPLETE.
    /// The inside reader <c>B</c> is <c>L</c>'s output, <c>L(1)</c> is in <c>M</c>'s, and <c>M(1)</c> and each enclosing
    /// owner's call are the output of the owner around them, so <c>B</c>'s reference to <c>M.L.D</c> is settled again at
    /// every level above <c>L</c> with the owners it has left as its BOUND owners. There <c>D</c>'s walk reads the
    /// membership of each bound owner whose parameter <c>U</c> reads: at the root every enclosing owner, <c>M</c> and, in
    /// a re-entry case, <c>L</c>. Each is present, so none is an entry of an absence record. The level settles
    /// <c>D</c>'s walk once through <c>L</c>'s output and takes that settlement again for the reference itself, under the
    /// same bound owners (an instrumented scratch build logged both; the differential-observations receipts). In every
    /// share mode and at every count:
    /// <list type="bullet">
    /// <item>no frame's absence record becomes unavailable, and no kept settlement is tested against a record or refused
    /// for one: the series passes the footprint's limit alone;</item>
    /// <item>in Footprint the reuse is an exact-key hit exactly when the root's footprint is past
    /// <c>SettlementShare.MaxFootprint</c>: from <c>MaxFootprint - 1</c> enclosing owners in the re-entry case and from
    /// <c>MaxFootprint</c> in the control, which reads one membership fewer. Up to the limit the settlement is a
    /// footprint candidate. One more enclosing owner puts the next level's footprint past the limit too, and adds the
    /// same number of exact-key hits;</item>
    /// <item>the same program whose <c>U</c> does not read the enclosing owners' parameters binds the same owners and
    /// reads the membership of <c>M</c> and, in a re-entry case, <c>L</c> alone: it has no exact-key hit at any count,
    /// so the limit counts memberships read, never owners bound;</item>
    /// <item>ExactBoundOwners keeps no candidates, Unshared keeps nothing, and all three publish the same metadata (the
    /// admission theory).</item>
    /// </list>
    /// </summary>
    [Fact]
    public void TheBoundOwnerSeries_PassesTheFootprintLimit_WhileEveryAbsenceRecordStaysComplete()
    {
        const int full = PropertyExposureResolver.SettlementShare.MaxFootprint;
        var series = Cases.Where(static c => c.BoundOwners > 0 && !c.InMixedFootprintSeries).ToDictionary(static c => (c.IsControl, c.BoundOwners));
        Assert.Equal(8, series.Count);
        var exactKeyHits = new Dictionary<(bool Control, int Owners), long>();
        foreach (var ((control, owners), boundCase) in series)
        {
            // What D's walk reads at the root: every enclosing owner, M and, where U reads z, L.
            var memberships = owners + (control ? 1 : 2);
            var reads = string.Concat(Enumerable.Range(1, owners).Select(static k => FormattableString.Invariant($" + v{k}"))) + " } }";
            Assert.Contains(reads, boundCase.Source, StringComparison.Ordinal);
            var unread = boundCase.Source.Replace(reads, " } }", StringComparison.Ordinal);
            var unreadReference = Landing.Parse(unread, Mode.Unshared);
            foreach (var mode in new[] { Mode.Footprint, Mode.ExactBoundOwners, Mode.Unshared })
            {
                var label = $"{boundCase.Id}, {mode}";
                var reader = Landing.Parse(boundCase.Source, mode);
                var baseline = mode == Mode.Unshared ? unreadReference : Landing.Parse(unread, mode);
                AssertAtMostNeverPassingReads(reader.Diagnostics);
                AssertAtMostNeverPassingReads(baseline.Diagnostics);
                Assert.Equal(unreadReference.Metadata, baseline.Metadata);
                foreach (var observed in new[] { reader.Observations, baseline.Observations })
                {
                    Assert.Equal(0L, observed.SettlementAbsenceOverflows);
                    Assert.Equal(0L, observed.SettlementAbsenceRefusals);
                }

                // No reuse in the series tests an absence record: the settlements taken again have an empty one.
                Assert.Equal(0L, reader.Observations.SettlementAbsenceTests);
                if (mode == Mode.Unshared)
                {
                    Assert.Equal(0L, reader.Observations.SettlementShareHits);
                    continue;
                }

                Assert.True(reader.Observations.SettlementShareHits > 0, $"{label}: nothing was reused");
                if (mode == Mode.ExactBoundOwners)
                {
                    Assert.Equal(0L, reader.Observations.SettlementShareCandidateHits);
                    continue;
                }

                var hits = reader.Observations.SettlementShareHits - reader.Observations.SettlementShareCandidateHits;
                Assert.True((memberships > full) == (hits > 0), $"{label}: {hits} exact-key hits at {memberships} memberships");
                Assert.Equal(0L, baseline.Observations.SettlementShareHits - baseline.Observations.SettlementShareCandidateHits);
                exactKeyHits.Add((control, owners), hits);
            }
        }

        // The re-entry case is one membership past the limit at full - 1 owners and two at full; the control one at full.
        var first = exactKeyHits[(false, full - 1)];
        Assert.Equal(2 * first, exactKeyHits[(false, full)]);
        Assert.Equal(first, exactKeyHits[(true, full)]);
    }

    /// <summary>
    /// THE MIXED-FOOTPRINT SERIES: A REUSED SETTLEMENT PASSES ITS FOOTPRINT'S LIMIT ONLY WITH BOTH KINDS OF MEMBERSHIP. It
    /// is the bound-owner series' program inside <c>MaxFootprint / 2</c> enclosing owners, whose <c>D</c> also reads the
    /// member <c>V</c> of every absent owner <c>Qk</c> in a branch no run takes. At the program's root <c>D</c>'s walk
    /// reads, as in the bound-owner series, the present membership of every enclosing owner, <c>M</c> and, in a re-entry
    /// case, <c>L</c>, and also the missing membership of every <c>Qk</c>, which no level of either reader's chain holds:
    /// each is an entry of the absence record too, which stays complete. The root reuses that settlement as in the
    /// bound-owner series (an instrumented scratch build logged the exact-key reuse at 7 absent owners with a footprint
    /// of 10 present and 7 missing memberships and a record of the 7 owners; the differential-observations receipts).
    /// In every share mode and at every count:
    /// <list type="bullet">
    /// <item>no frame's absence record becomes unavailable and no kept settlement is refused for one, while in the sharing
    /// modes reuses are tested against records that hold the absent owners;</item>
    /// <item>in Footprint the reuse is an exact-key hit exactly when the root's present and missing memberships together
    /// are past <c>SettlementShare.MaxFootprint</c>: from <c>MaxFootprint / 2 - 1</c> absent owners in the re-entry case
    /// and at <c>MaxFootprint / 2</c> in the control, which reads one present membership fewer. At the limit the
    /// settlement is a footprint candidate. One more absent owner puts the next level's footprint past the limit too,
    /// and adds the same number of exact-key hits;</item>
    /// <item>removing the <c>vk</c> reads leaves the missing memberships plus <c>M</c>'s and, in a re-entry case,
    /// <c>L</c>'s. Removing the <c>Qk.V</c> reads instead leaves only the present memberships. Both twins reuse
    /// footprint candidates at every count. Only the twin that reads <c>Qk.V</c> checks a nonempty absence record;</item>
    /// <item>Footprint and ExactBoundOwners publish the unshared settlement's metadata, ExactBoundOwners keeps no
    /// candidates and Unshared keeps nothing, for every case and both of its twins.</item>
    /// </list>
    /// </summary>
    [Fact]
    public void TheMixedFootprintSeries_PassesTheFootprintLimit_OnlyWithBothKindsOfMembership()
    {
        const int full = PropertyExposureResolver.SettlementShare.MaxFootprint;
        const int half = full / 2;
        var series = Cases.Where(static c => c.InMixedFootprintSeries).ToDictionary(static c => (c.IsControl, c.AbsentOwners));
        Assert.Equal(6, series.Count);
        var exactKeyHits = new Dictionary<(bool Control, int Owners), long>();
        foreach (var ((control, absent), mixedCase) in series)
        {
            // What D's walk reads at the root: every enclosing owner, M and, where U reads z, L present; every Qk missing.
            var present = mixedCase.BoundOwners + (control ? 1 : 2);
            Assert.True(present < full && absent < full, mixedCase.Id);
            var boundReads = string.Concat(Enumerable.Range(1, mixedCase.BoundOwners).Select(static k => FormattableString.Invariant($" + v{k}"))) + " } }";
            var absentReads = "if(false, " + string.Join(" + ", Enumerable.Range(1, absent).Select(static k => FormattableString.Invariant($"Q{k}.V"))) + ", 0)";
            Assert.Contains(boundReads, mixedCase.Source, StringComparison.Ordinal);
            Assert.Contains(absentReads, mixedCase.Source, StringComparison.Ordinal);
            string[] twins =
            [
                mixedCase.Source.Replace(boundReads, " } }", StringComparison.Ordinal),
                mixedCase.Source.Replace(absentReads, "0", StringComparison.Ordinal),
            ];
            var reference = Landing.Parse(mixedCase.Source, Mode.Unshared);
            var twinReferences = twins.Select(static twin => Landing.Parse(twin, Mode.Unshared)).ToArray();
            foreach (var mode in new[] { Mode.Footprint, Mode.ExactBoundOwners, Mode.Unshared })
            {
                var label = $"{mixedCase.Id}, {mode}";
                var reader = mode == Mode.Unshared ? reference : Landing.Parse(mixedCase.Source, mode);
                var twinReaders = mode == Mode.Unshared ? twinReferences : [.. twins.Select(twin => Landing.Parse(twin, mode))];
                AssertAtMostNeverPassingReads(reader.Diagnostics);
                Assert.Equal(reference.Metadata, reader.Metadata);
                for (var t = 0; t < twins.Length; t++)
                {
                    AssertAtMostNeverPassingReads(twinReaders[t].Diagnostics);
                    Assert.Equal(twinReferences[t].Metadata, twinReaders[t].Metadata);
                }

                foreach (var observed in twinReaders.Select(static twin => twin.Observations).Prepend(reader.Observations))
                {
                    Assert.Equal(0L, observed.SettlementAbsenceOverflows);
                    Assert.Equal(0L, observed.SettlementAbsenceRefusals);
                    if (mode == Mode.Unshared)
                    {
                        Assert.Equal(0L, observed.SettlementShareStores);
                        Assert.Equal(0L, observed.SettlementShareHits);
                        Assert.Equal(0L, observed.SettlementAbsenceTests);
                    }
                    else
                    {
                        Assert.True(observed.SettlementShareHits > 0, $"{label}: expected reuse in the case and each twin");
                        if (mode == Mode.ExactBoundOwners)
                            Assert.Equal(0L, observed.SettlementShareCandidateHits);
                    }
                }

                if (mode == Mode.Unshared)
                    continue;

                Assert.True(reader.Observations.SettlementAbsenceTests > 0, $"{label}: expected a check of the absent owners");
                Assert.True(twinReaders[0].Observations.SettlementAbsenceTests > 0, $"{label}: the twin still reads Qk.V");
                Assert.Equal(0L, twinReaders[1].Observations.SettlementAbsenceTests);
                if (mode == Mode.ExactBoundOwners)
                    continue;

                var hits = ExactKeyHits(reader.Observations);
                Assert.True((present + absent > full) == (hits > 0),
                    $"{label}: {hits} exact-key hits at {present} present and {absent} missing memberships");
                Assert.All(twinReaders, twin => Assert.Equal(0L, ExactKeyHits(twin.Observations)));
                exactKeyHits.Add((control, absent), hits);
            }
        }

        // The re-entry case is one membership past the limit at half - 1 absent owners and two at half; the control one at half.
        var first = exactKeyHits[(false, half - 1)];
        Assert.Equal(2 * first, exactKeyHits[(false, half)]);
        Assert.Equal(first, exactKeyHits[(true, half)]);

        static long ExactKeyHits(FrontEndTraversalObservations observed)
            => observed.SettlementShareHits - observed.SettlementShareCandidateHits;
    }

    /// <summary>
    /// THE HOST-BUILT CONTROL: A HOST LEVEL'S NAMES REACH NO RECORD. An absence record can also hold a looked-up NAME,
    /// which the resolver notes only for a requirement without an owner: the parameter of a level a host built directly
    /// (<see cref="ScopeCtx"/> without an owner). The shared-settlement series' program is elaborated as the body of
    /// <c>H(n1, …, nK)</c>, with <c>D</c> passing every <c>nk</c> to <c>Apply</c>, and that body is then exposed again as
    /// the root of a tree whose host level only NAMES them (<see cref="ScopeCtx.Parameters"/>). Under <c>H</c> every
    /// <c>nk</c> is a requirement of <c>D</c> that each reader's chain supplies. Under the host level the exposure run
    /// sees no binder at all: it judges the tree through its analysed static structure, in which a level without an
    /// owner has no parameters. So <c>D</c> requires <c>z</c> and <c>m</c> alone, every share mode publishes the same
    /// metadata, and at <c>MaxFootprint + 1</c> names no record overflows, although one that listed them beside
    /// <c>L</c> would. An ownerless host level supplies no such requirement through this entry. Tests of records built
    /// directly cover name entries (<c>ExposureSettlementFootprintTests</c>); an instrumented scratch build logged
    /// no name lookup on either tree (the differential-observations receipts). Whether the evaluator lets a reader use
    /// a member that requires a host level's name is a different question, the host-parent corpus's (HP-05, HP-18).
    /// </summary>
    [Fact]
    public void AHostBuiltLevel_BindsNoName_SoNoNameReachesAnAbsenceRecord()
    {
        const int full = PropertyExposureResolver.SettlementShare.MaxFootprint;
        foreach (var count in new[] { full - 1, full, full + 1 })
        {
            var names = Enumerable.Range(1, count).Select(static k => FormattableString.Invariant($"n{k}")).ToArray();
            var shared = Cases.Single(static c => c.ReaderInM && !c.IsControl && c.AbsentOwners == full - 1);
            var absentReads = string.Join(", ", Enumerable.Range(1, shared.AbsentOwners).Select(static k => FormattableString.Invariant($"Q{k}.V")));
            Assert.Contains($"Apply([{absentReads}])", shared.Source, StringComparison.Ordinal);
            // The series' program without its absent owners, reading the names instead, as H's body.
            var program = shared.Source[shared.Source.IndexOf("M(m) = {", StringComparison.Ordinal)..]
                .Replace($"Apply([{absentReads}])", $"Apply([{string.Join(", ", names)}])", StringComparison.Ordinal);
            var source = $"H({string.Join(", ", names)}) = {{\n  Apply(f) = 0\n"
                + string.Concat(program.TrimEnd('\n').Split('\n').Select(static line => "  " + line + "\n"))
                + $"}}\nH({string.Join(", ", names.Select(static _ => "0"))})\n";

            (string, int)[] ownedRequirements = [("m", 1), .. names.Select(static name => (name, 2)), ("z", 0)];
            var expectedD = ".H.M.L." + Describe("D", ownedRequirements) + "\n";
            string? ownedMetadata = null;
            string? hostMetadata = null;
            foreach (var mode in new[] { Mode.Unshared, Mode.Footprint, Mode.ExactBoundOwners })
            {
                // Under H: every name is D's requirement, one level above m.
                var owned = Expose(ExposureSettlementFrameChargeTests.Resolved(source).Resolved, mode);
                Assert.Contains(expectedD, owned.Metadata, StringComparison.Ordinal);
                Assert.Equal(ownedMetadata ??= owned.Metadata, owned.Metadata);
                Assert.Equal(0L, owned.Observations.SettlementAbsenceOverflows);

                // Under a host level that names them: no binder, so no requirement and no record entry.
                var root = ExposureSettlementFrameChargeTests.Resolved(source).Resolved;
                var body = Assert.IsType<Algorithm.User>(Assert.Single(root.Properties, static p => p.Name == "H").Value);
                var hosted = Expose(new Algorithm.User(new ScopeCtx(null, [], [], names), [], body.Opens, body.Properties, body.Output), mode);
                Assert.Contains($".M.L.D|{PropertyExposure.LocalOnlyCapturedAncestorParameters}|m,z|m@1,z@0\n", hosted.Metadata, StringComparison.Ordinal);
                Assert.Contains($".M.Z|{PropertyExposure.LocalOnlyCapturedAncestorParameters}|m|m@0\n", hosted.Metadata, StringComparison.Ordinal);
                Assert.Contains($".M.P.R.X|{PropertyExposure.LocalOnlyCapturedAncestorParameters}|m,r|m@2,r@0\n", hosted.Metadata, StringComparison.Ordinal);
                Assert.All(names, name => Assert.DoesNotContain(name, hosted.Metadata, StringComparison.Ordinal));
                Assert.Equal(0L, hosted.Observations.SettlementAbsenceOverflows);
                Assert.Equal(hostMetadata ??= hosted.Metadata, hosted.Metadata);
            }
        }

        static (string Metadata, FrontEndTraversalObservations Observations) Expose(Algorithm root, Mode mode)
        {
            var previous = PropertyExposureResolver.SettlementShareModeForTesting.Value;
            PropertyExposureResolver.SettlementShareModeForTesting.Value = mode;
            try
            {
                var observations = new FrontEndTraversalObservations();
                return (ExposureSettlementFrameChargeTests.Metadata(PropertyExposureResolver.Resolve(root, observations)), observations);
            }
            finally
            {
                PropertyExposureResolver.SettlementShareModeForTesting.Value = previous;
            }
        }
    }

    // ── Admission ───────────────────────────────────────────────────────────

    /// <summary>
    /// Every case passes the frontend target, reports exactly its constructed diagnostics, publishes the unshared
    /// settlement in every share mode with nothing unsupplied, and publishes the constructed classification of every
    /// declaration: the outside reader never requires <c>L</c>'s <c>z</c>, and keeps <c>m</c> when <c>M</c> binds it.
    /// </summary>
    [Theory]
    [MemberData(nameof(CaseIds))]
    public void EveryCase_IsAdmitted_AndPublishesTheConstructedClassification(string id)
    {
        var reentryCase = CaseById(id);
        FrontEndInvariants.Check(reentryCase.Source);
        var published = Landing.AssertEveryModeIsTheUnsharedSettlement(reentryCase.Source);
        Assert.Equal(reentryCase.ExpectedDiagnostics, published.Diagnostics.Select(static d => $"{d.Code} {d.Span}"));
        // A never-passing read names its member, its owner and the parameter it needs.
        Assert.Equal(reentryCase.ExpectedNeverPassingReads.Select(static read => (read.Member, read.Owner, read.Parameter)),
            reentryCase.Recovering ? [] : published.Diagnostics.Select(NeverPassingRead));

        // Compare in written order. Elaboration can reorder declarations, and two aliases named A can have different owners.
        var expected = reentryCase.ExpectedDeclarations.Select(static d => Describe(d.Name, d.Requirements));
        var walker = new ClassificationWalker();
        walker.VisitAlgorithm(published.Root);
        Assert.Equal(expected, walker.Declarations.Values);
    }

    /// <summary>
    /// Both engines and the async twin return the constructed value of every clean case, and refuse the recovery tree
    /// before evaluation with its constructed diagnostics. A case with a never-passing read (owner decision of
    /// 2026-12-09, Option B) is refused before evaluation with its constructed reads, and the evaluator, run on its
    /// published tree directly, still returns the constructed value: what every engine returned until that decision.
    /// </summary>
    [Theory]
    [MemberData(nameof(CaseIds))]
    public async Task EveryCase_RunsToTheConstructedValue_OnBothEngines(string id)
    {
        var reentryCase = CaseById(id);
        if (reentryCase.ExpectedNeverPassingReads.Count > 0)
        {
            foreach (var result in await Landing.EveryEngine(reentryCase.Source))
            {
                var failure = Assert.IsType<RunResult.ParseFailure>(result);
                Assert.Equal(reentryCase.ExpectedDiagnostics, failure.Errors.Select(static e => $"{e.Code} {e.Span}"));
            }

            var evaluated = SourceProvenance.ParseAllowingNeverPassingReads(reentryCase.Source).Evaluate();
            Assert.True(evaluated.IsOk, evaluated.IsOk ? "" : evaluated.Error.ToString());
            Assert.Equal(reentryCase.ExpectedValue, SixRouteAgreement.Neutral(evaluated.Value));
            return;
        }

        if (reentryCase.Recovering)
        {
            foreach (var result in await Landing.EveryEngine(reentryCase.Source))
            {
                var failure = Assert.IsType<RunResult.ParseFailure>(result);
                Assert.Equal(reentryCase.ExpectedDiagnostics, failure.Errors.Select(static e => $"{e.Code} {e.Span}"));
            }

            return;
        }

        foreach (var result in await Landing.BothEngines(reentryCase.Source))
            Assert.Equal(reentryCase.ExpectedValue, Landing.Outcome(result));
    }

    // A never-passing read's report as its member, owner and parameter.
    private static (string Member, string Owner, string Parameter) NeverPassingRead(Diagnostic diagnostic)
    {
        Assert.True(SourceProvenance.IsNeverPassingRead(diagnostic), diagnostic.Message);
        var message = diagnostic.Message;
        var parameter = message.Split("depends on parameter '")[1].Split('\'')[0];
        var owner = message.Split("' of `")[1].Split('`')[0];
        return (message.Split('\'')[1], owner, parameter);
    }

    // A constructed declaration as the walker below describes a published one: name, exposure, required names, captures.
    private static string Describe(string name, IReadOnlyList<(string Name, int Depth)> requirements)
    {
        var exposure = requirements.Count == 0 ? PropertyExposure.Exported : PropertyExposure.LocalOnlyCapturedAncestorParameters;
        var names = requirements.Select(static r => r.Name).Distinct().Order(StringComparer.Ordinal);
        var captures = requirements.OrderBy(static r => r.Name, StringComparer.Ordinal).ThenBy(static r => r.Depth)
            .Select(static r => FormattableString.Invariant($"{r.Name}@{r.Depth}"));
        return $"{name}|{exposure}|{string.Join(",", names)}|{string.Join(",", captures)}";
    }

    // Every declaration's published classification, those written inside expressions included, by the harness's one
    // requirement walk.
    private sealed class ClassificationWalker : PublishedRequirementWalker
    {
        public SortedDictionary<SourcePosition, string> Declarations { get; } = [];

        protected override void VisitRequirements(Property property)
        {
            var names = property.RequiredAncestorParameters.Order(StringComparer.Ordinal);
            var captures = (property.CaptureRequirements ?? [])
                .OrderBy(static c => c.Name, StringComparer.Ordinal).ThenBy(static c => c.OwnerDepth)
                .Select(static c => FormattableString.Invariant($"{c.Name}@{c.OwnerDepth}"));
            var position = Assert.Single(property.DeclarationSpans).Start;
            Declarations.Add(position, $"{property.Name}|{property.Exposure}|{string.Join(",", names)}|{string.Join(",", captures)}");
        }
    }

    // ── The Lean module ─────────────────────────────────────────────────────

    /// <summary>
    /// The generated Lean module holds, for every clean case, the encoding of the SAME elaborated tree C# published, with
    /// a guard written from the constructed classification — the expectation C# is checked against above, never an
    /// observation.
    /// </summary>
    [Fact]
    public void GeneratedLeanModule_HoldsEveryCaseWithItsConstructedClassification()
    {
        var expected = GenerateLeanModule();
        var path = Path.Combine(RepoRoot.Find(), ArtifactPath);
        ArtifactRegeneration.VerifyOrRegenerate(RegenerationFlags.ConsultedLevelReentryFamily, ArtifactPath,
            regenerate: () => expected,
            verify: () =>
            {
                var actual = File.ReadAllText(path).ReplaceLineEndings("\n");
                Assert.True(expected == actual, SemanticExplorerLeanArtifactTests.DescribeFirstDifference(expected, actual));
            },
            afterRegenerating: "build CoreTests and KatLangArityLaws to check the Lean side");
    }

    /// <summary>
    /// One derivation guard and one never-passing guard per clean case, and the count guard; every constructed
    /// declaration is in its case's derivation guard, every constructed never-passing read in its refusal guard, and the
    /// recovery tree has none.
    /// </summary>
    [Fact]
    public void GeneratedLeanModule_GuardsEveryDeclarationOfEveryCase()
    {
        var module = GenerateLeanModule();
        Assert.Equal(2 * CleanCases.Count + 1, module.Split('\n').Count(static line => line.StartsWith("#guard ", StringComparison.Ordinal)));
        Assert.All(CleanCases, reentryCase =>
        {
            var guard = Guard(reentryCase);
            Assert.Contains(guard, module, StringComparison.Ordinal);
            Assert.Equal(reentryCase.ExpectedDeclarations.Count, guard.Split('\n').Count(static line => line.StartsWith("    ", StringComparison.Ordinal)));
            Assert.Contains(RefusalGuard(reentryCase), module, StringComparison.Ordinal);
        });
        Assert.All(Cases.Where(static c => c.Recovering), reentryCase => Assert.DoesNotContain(reentryCase.LeanName, module, StringComparison.Ordinal));
    }

    private static string GenerateLeanModule()
    {
        var reentry = CleanCases.Count(static c => !c.IsControl);
        var recovery = Cases.Count - CleanCases.Count;
        var refused = CleanCases.Count(static c => c.ExpectedNeverPassingReads.Count > 0);
        const int full = PropertyExposureResolver.SettlementShare.MaxFootprint;
        var builder = new StringBuilder();
        builder.Append(string.Create(CultureInfo.InvariantCulture, $$"""
            import KatLang
            import CoreTests.ExposureJudgment

            /-!
            GENERATED by ConsultedLevelReentryFamilyTests from ConsultedLevelReentryFamily: never edit by hand.
            Regenerate with KATLANG_REGENERATE_CONSULTED_LEVEL_REENTRY_FAMILY=1 and the filter
            ConsultedLevelReentryFamilyTests.GeneratedLeanModule, then build CoreTests and KatLangArityLaws.

            THE CONSULTED-LEVEL RE-ENTRY FAMILY. `L(z)` opens `T.U`, and `U`, declared in `L`'s member `T`, reads a
            binding by its bare name. A reader inside `L` selects `L`'s member `D` through `L`'s name, a transparent
            alias `A = L` or the enclosing `M`'s name (`M.L.D`), written as `B`'s value, in a block held by a call
            argument or a list item, or in `L`'s own member `N(w)`, and a later reader outside `L` selects `D` from an
            output row's block, a sibling's member or a member one level further down. In the {{reentry}} re-entry
            cases the binding is `L`'s own `z` (alone or beside an enclosing `m`): the base takes every inside route,
            inside holder and outside reader together once, qualified re-entry every holder and outside reader with
            `M.L.D`, and the absence series is the landing tests' hand-written deeper program, then with `D` also
            reading {{full}} owners (a full absence record) and {{full + 1}} (one past it) that no reader's chain holds. The
            shared-settlement series adds `M`'s own reader `Z = M.L.D + m` to that program at {{full - 1}}, {{full}} and
            {{full + 1}} owners. The bound-owner series sets the qualified member/deeper program inside {{full - 3}} to {{full}}
            enclosing owners `Wk(vk)` whose parameters `U` also reads, each owner's output its call of the next, so the
            inside reader's reference is settled again above `L` with those owners bound and their memberships read.
            The mixed-footprint series sets that program inside {{full / 2}} enclosing owners, with `D` also reading
            {{full / 2 - 2}} to {{full / 2}} absent owners in a branch no run takes (`if(false, Q1.V + …, 0)`), so the
            root's footprint holds present and missing memberships together.
            In every control `U` reads `m` and omits `z`. Both sides of the bound-owner and mixed-footprint pairs also
            read every `vk`.
            The frontend fuzz seed `px_consulted_level_reentry` is the case `{{SeedId}}`, verbatim.

            Generated {{Cases.Count}}, admitted {{Cases.Count}}, checked {{CleanCases.Count}}. Every case passes the
            frontend fuzz target, reports exactly its constructed diagnostics, publishes the unshared settlement's
            metadata in every share mode with no unsupplied requirement, and publishes the constructed classification
            of every declaration on the C# side. The {{recovery}} recovery cases (four front-end diagnostics each) are
            not here: the exposure judgment concerns elaborated source, and Lean has no surface front end. Each tree
            below is an unmodified front-end tree (LeanAstEncoder), and each first guard requires Lean's own
            derivation (`derivedExposures`, which erases the carried metadata) to state the same constructed
            classification of every declaration: exported or local-only, the required names and the owner positions.
            Each second guard requires Lean's never-passing judgment (`neverPassingReads`; owner decision of
            2026-12-09, Option B) to refuse exactly the constructed reads that can never pass where they are written:
            `D`'s read of each absent owner's `Qk.V`, and in a re-entry case the outside reader's read of `D` and `M`'s
            reader `Z`'s. The {{refused}} cases that hold one are refused before they run, on the C# side too, with the
            classification above all the same.
            MayCaptureCallsCorpus lists the same trees, and KatLangArityLaws/ExposureJudgmentCorpus.lean compares the
            derivation with the carried metadata and runs its three controls on each. See
            docs/design/differential-observations.md, "Consulted-level re-entry family".
            -/

            namespace ConsultedLevelReentryFamily
            open KatLang
            open ExposureJudgmentGuards (exported requires csharpPrelude)

            /-- Lean's own derivation of `program` states exactly `expected`: every derived declaration is a constructed
                one, with the same verdict, names and owner positions, and every constructed declaration is derived.
                Declarations are compared by display path, so a block the walk reaches twice is one entry. -/
            def derivesExactly (program : Expr) (expected : List MemberExposure) : Bool :=
              match derivedExposures program csharpPrelude with
              | some members => members.all expected.contains && expected.all members.contains
              | none => false

            /-- Lean's never-passing judgment refuses exactly `expected` in `program`: the same reads, by member and by the
                owner and parameter of the requirement that can never be met there, each as often. -/
            def refusesExactly (program : Expr) (expected : List (Ident × Option Ident × Ident)) : Bool :=
              match neverPassingReads program csharpPrelude with
              | some reads =>
                  let found := reads.map fun read => (read.member, read.reason)
                  let wanted := expected.map fun (member, owner, parameter) =>
                    (member, NavigationSourceDomain.NeverPassingReason.requirement owner parameter)
                  found.length == wanted.length && found.all fun entry => found.count entry == wanted.count entry
              | none => false


            """).ReplaceLineEndings("\n"));

        foreach (var reentryCase in CleanCases)
        {
            builder.Append(CultureInfo.InvariantCulture, $"-- {reentryCase.Id}\n");
            foreach (var line in reentryCase.Source.TrimEnd('\n').Split('\n'))
                builder.Append("--   ").Append(line).Append('\n');
            var root = SourceProvenance.ParseAllowingNeverPassingReads(reentryCase.Source).Root;
            builder.Append(CultureInfo.InvariantCulture, $"def {reentryCase.LeanName} : Expr :=\n  {LeanAstEncoder.EncodeProgram(root)}\n");
            builder.Append(Guard(reentryCase)).Append(RefusalGuard(reentryCase)).Append('\n');
        }

        SemanticExplorerLeanArtifactTests.AppendCountGuard(builder, "familyCaseIds", [.. CleanCases.Select(static c => c.Id)], 98,
            "The generated clean cases: the base's re-entry cases and their outer-binding controls, then qualified re-entry, the absence series, the shared-settlement series, the bound-owner series and the mixed-footprint series, each re-entry cases first.");
        builder.Append("end ConsultedLevelReentryFamily\n");
        return builder.ToString();
    }

    private static string RefusalGuard(ConsultedLevelReentryCase reentryCase)
        => $"#guard refusesExactly {reentryCase.LeanName} ["
            + string.Join(", ", reentryCase.ExpectedNeverPassingReads.Select(static read =>
                $"({LeanAstEncoder.QuoteString(read.Member)}, some {LeanAstEncoder.QuoteString(read.Owner)}, {LeanAstEncoder.QuoteString(read.Parameter)})"))
            + "]\n";

    private static string Guard(ConsultedLevelReentryCase reentryCase)
    {
        var entries = reentryCase.ExpectedDeclarations.Select(static d =>
        {
            var path = "[" + string.Join(", ", d.Path.Select(LeanAstEncoder.QuoteString)) + "]";
            return d.Requirements.Count == 0
                ? $"    exported {path}"
                : $"    requires {path} [" + string.Join(", ", d.Requirements.Select(static r =>
                    FormattableString.Invariant($"({LeanAstEncoder.QuoteString(r.Name)}, {r.Depth})"))) + "]";
        });
        return $"#guard derivesExactly {reentryCase.LeanName} [\n" + string.Join(",\n", entries) + "\n  ]\n";
    }
}
