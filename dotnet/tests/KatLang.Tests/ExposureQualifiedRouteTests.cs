using System.Text;
using KatLang.ParserFuzz;
using Xunit.Abstractions;

namespace KatLang.Tests;

using Mode = PropertyExposureResolver.SettlementShareMode;

/// <summary>
/// QUALIFIED ROUTES (December 10 2026; C# exposure implementation only — no classification, requirement, diagnostic kind,
/// value or Lean rule changes). The fixture is the Q-59 round-1 shape: the level <c>L(z)</c> of <c>M(m)</c> inside K
/// enclosing owners <c>W1(v1)</c> … <c>WK(vK)</c>, whose reader <c>B</c> reaches <c>D</c> by the fully qualified route
/// <c>W1.….WK.M.L.D</c> (<see cref="Route"/>). The program is valid, linear in K and evaluates to 4 (its re-entry variant's
/// outside reader <c>X</c> can never pass where it is written, so since the never-passing read, owner decision of 2026-12-09,
/// Option B, that variant is refused before it runs, at <c>X</c>'s <c>M.L.D</c>, with the same settlement), yet its settlement
/// frames grew as K⁴ / 2 (7,792 at K = 8, 77,412 at 16, 924,114 at 33) and from K = 34 the static work bound refused it;
/// the same level read by the short route <c>M.L.D</c> took 20 K + 84 frames. Each write of the route inside the route's
/// own members binds one owner fewer, so every write was a settlement key of its own, walked while the others ran, and
/// each walk settled the members above it from the route's head again. Three changes:
/// <list type="bullet">
/// <item>ONE KEY PER RESOLUTION: within a resolution a reference is keyed by its resolution key and its effective bound
/// owners, not by its content, so a completed settlement answers every write of the reference. Another write of a
/// reference in progress is walked once more, unless a second write is being walked already (THE SECOND WRITE); every
/// other one is a cycle cut.</item>
/// <item>SITE SETTLEMENTS: a whole reference settlement that depends on its site, which the run's share cannot keep, is
/// kept for the resolution under its exact reference, level, site and bound owners.</item>
/// <item>DIRECT TERMS: a component's equation discovery keeps each direct reference settlement that reads a seed of the
/// component, and takes it for every later vertex that holds the same reference.</item>
/// </list>
/// The route now settles in 10 K² + 43 K + 56 frames (12 K² + 54 K + 60 once its footprint passes
/// <c>SettlementShare.MaxFootprint</c>), and K = 34 and K = 40 are accepted. Oracles: the former walk (the three seams
/// together, <see cref="FormerWalk{T}"/>) and each change switched off on its own, the exact-bound-owner share and the
/// unshared settlement, compared by published diagnostics, the elaborated tree's fingerprint and every property's
/// metadata; run values; deterministic counters, never time.
/// </summary>
public sealed class ExposureQualifiedRouteTests(ITestOutputHelper output)
{
    // ── Harness ─────────────────────────────────────────────────────────────

    internal static T With<T>(AsyncLocal<bool> seam, Func<T> work)
    {
        var previous = seam.Value;
        seam.Value = true;
        try { return work(); }
        finally { seam.Value = previous; }
    }

    /// <summary>
    /// The walk until 2026-12-10: every reference keyed by its content, no site settlement kept, every direct term of a
    /// discovery walked once per vertex. On every program of the maintained corpora it takes the frames, discovery frames
    /// and component completions the commit before the change took.
    /// </summary>
    internal static T FormerWalk<T>(Func<T> work)
        => With(PropertyExposureResolver.ReferenceKeysByContentForTesting,
            () => With(PropertyExposureResolver.SiteSettlementsPerRunForTesting,
                () => With(PropertyExposureResolver.ComponentTermsPerVertexForTesting, work)));

    private static T InMode<T>(Mode mode, Func<T> work)
    {
        var previous = PropertyExposureResolver.SettlementShareModeForTesting.Value;
        PropertyExposureResolver.SettlementShareModeForTesting.Value = mode;
        try { return work(); }
        finally { PropertyExposureResolver.SettlementShareModeForTesting.Value = previous; }
    }

    private static T WithCapacity<T>(int capacity, Func<T> work)
    {
        var previous = PropertyExposureResolver.ResidualCacheCapacityForTesting.Value;
        PropertyExposureResolver.ResidualCacheCapacityForTesting.Value = capacity;
        try { return work(); }
        finally { PropertyExposureResolver.ResidualCacheCapacityForTesting.Value = previous; }
    }

    private sealed record Parsed(string Diagnostics, string Metadata, FrontEndTraversalObservations Observations)
    {
        public long Frames => Observations.RequiredAncestorSettlementFrames;
    }

    /// <summary>
    /// The eager parse of <paramref name="source"/>: its diagnostics; the parse fingerprint (the elaborated tree with the
    /// exposure of every declaration, those inside expressions included), the requirement fingerprint and every
    /// property's exposure, required names and capture depths; and the counters.
    /// </summary>
    private static Parsed Parse(string source, Mode mode = Mode.Footprint)
        => InMode(mode, () =>
        {
            var observations = new FrontEndTraversalObservations();
            var parsed = Parser.ParseObserved(source, options: null, observations);
            var diagnostics = string.Join("\n", parsed.Diagnostics.Select(d => $"{d.Code}/{d.Severity}@{d.Span}: {d.Message}"));
            var metadata = FrontEndFingerprint.ComputeParseResult(parsed.Root, parsed.Diagnostics)
                + "\n" + FrontEndMemoryProbe.RequirementFingerprint(parsed.Root)
                + "\n" + ExposureSettlementFrameChargeTests.Metadata(parsed.Root);
            return new Parsed(diagnostics, metadata, observations);
        });

    private static void AssertSamePublication(Parsed expected, Parsed actual, string label)
    {
        Assert.True(expected.Diagnostics == actual.Diagnostics, $"{label}: the diagnostics differ");
        Assert.True(expected.Metadata == actual.Metadata, $"{label}: the published tree or metadata differs");
    }

    private static readonly Mode[] Modes = [Mode.Footprint, Mode.ExactBoundOwners, Mode.Unshared];

    private static readonly (string Name, AsyncLocal<bool> Seam)[] Seams =
    [
        ("reference keys by content", PropertyExposureResolver.ReferenceKeysByContentForTesting),
        ("twin writes cut at once", PropertyExposureResolver.TwinWritesCutAtOnceForTesting),
        ("site settlements per run", PropertyExposureResolver.SiteSettlementsPerRunForTesting),
        ("component terms per vertex", PropertyExposureResolver.ComponentTermsPerVertexForTesting),
        ("second writes nested", PropertyExposureResolver.SecondWritesNestedForTesting),
    ];

    // ── The fixture ─────────────────────────────────────────────────────────

    /// <summary>
    /// The Q-59 round-1 program: <c>L(z)</c>, whose opened <c>T.U</c> reads <c>m</c>, every <c>vk</c> and, in the
    /// re-entry variant, <c>z</c>, inside <c>M(m)</c> inside <paramref name="owners"/> enclosing owners
    /// <c>Wk(vk)</c>. The inside reader <c>B</c> reaches <c>D</c> by the fully qualified route
    /// (<paramref name="qualified"/>) or by <c>M.L.D</c>, the matched short-route control; the outside reader <c>X</c>
    /// always by <c>M.L.D</c>. Every owner's output is the call of the owner inside it, and the program's value is 4.
    /// </summary>
    internal static string Route(int owners, bool qualified, bool reentry)
    {
        var reads = (reentry ? "z + m" : "m") + string.Concat(Enumerable.Range(1, owners).Select(j => $" + v{j}"));
        var inside = qualified ? string.Join(".", Enumerable.Range(1, owners).Select(j => $"W{j}")) + ".M.L.D" : "M.L.D";
        string[] body =
        [
            "L(z) = {",
            "  open T.U",
            "  T = { public U = { public C = 1",
            $"    {reads} }} }}",
            "  public D = C + 0",
            $"  public B = {inside}",
            "  B",
            "}",
            "P(p) = {",
            "  R(r) = {",
            "    public X = M.L.D + r",
            "    r",
            "  }",
            "  R(p)",
            "}",
            "L(1) + P(3)",
        ];
        var source = new StringBuilder();
        var indent = "";
        for (var j = 1; j <= owners; j++)
        {
            source.Append($"{indent}W{j}(v{j}) = {{\n");
            indent += "  ";
        }

        source.Append($"{indent}M(m) = {{\n");
        foreach (var line in body)
            source.Append($"{indent}  {line}\n");
        source.Append($"{indent}}}\n{indent}M(1)\n");
        for (var j = owners; j >= 1; j--)
        {
            indent = indent[2..];
            source.Append($"{indent}}}\n{indent}W{j}({j})\n");
        }

        return source.ToString();
    }

    /// <summary>
    /// The diagnostics <see cref="Route"/> publishes: none, or in the re-entry variant the refusal of the outside reader's
    /// <c>M.L.D</c>, whose <c>D</c> reads <c>L</c>'s <c>z</c> and is written in <c>R</c>, where no call of <c>L</c> can be
    /// active (the never-passing read, owner decision of 2026-12-09, Option B). It is judged on the finished tree: the
    /// settlement is unchanged.
    /// </summary>
    internal static string RouteDiagnostics(string source, bool reentry)
    {
        if (!reentry)
            return "";
        var (line, column) = OutsideReader(source);
        return $"LocalOnlyProperty/Error@[{line}:{column}, {line}:{column + 5}): Property 'D' on `M.L` is local-only because it "
            + "depends on parameter 'z' of `L`, and no call of `L` can be active where this read is written.";
    }

    /// <summary>The position of the outside reader's <c>M.L.D</c> in <see cref="Route"/>'s source.</summary>
    private static (int Line, int Column) OutsideReader(string source)
    {
        var lines = source.Split('\n');
        var index = Array.FindIndex(lines, static line => line.Contains("public X = M.L.D + r", StringComparison.Ordinal));
        return (index + 1, lines[index].IndexOf("M.L.D", StringComparison.Ordinal) + 1);
    }

    /// <summary>
    /// The first K at which a settlement of the route reads more memberships than a footprint holds
    /// (<c>SettlementShare.MaxFootprint</c>): every enclosing owner, <c>M</c> and, in the re-entry variant, <c>L</c>.
    /// From there a component's equations decline the level's seeds and each is walked.
    /// </summary>
    private static int PastTheFootprint(bool reentry)
        => PropertyExposureResolver.SettlementShare.MaxFootprint - (reentry ? 1 : 0);

    /// <summary>The fully qualified route's exact frames at K enclosing owners.</summary>
    private static long QualifiedFrames(int k, bool reentry, Mode mode)
    {
        var past = k >= PastTheFootprint(reentry);
        long n = k;
        if (mode == Mode.Unshared)
            return past ? (4 * n * n * n + 55 * n * n + 191 * n) / 2 + 98 : (4 * n * n * n + 49 * n * n + 153 * n) / 2 + 78;
        var onlyFootprint = mode == Mode.Footprint && !reentry ? 5 : 0;
        return (past ? 12 * n * n + 54 * n + 65 : 10 * n * n + 43 * n + 61) - onlyFootprint;
    }

    /// <summary>The short route's exact frames at K enclosing owners.</summary>
    private static long ShortFrames(int k, bool reentry, Mode mode)
    {
        var past = k >= PastTheFootprint(reentry);
        long n = k;
        if (mode == Mode.Unshared)
            return past ? 22 * n + 60 + (reentry ? 2 : 0) : 20 * n + 90;
        var onlyFootprint = mode == Mode.Footprint && !reentry ? 5 : 0;
        return (past ? 22 * n + 31 + (reentry ? 2 : 0) : 20 * n + 61) - onlyFootprint;
    }

    // ── The depth series ────────────────────────────────────────────────────

    /// <summary>
    /// THE FULLY QUALIFIED ROUTE IS QUADRATIC. At every depth, the frames are exactly 10 K² + 43 K + 56 in production
    /// (five more with exact bound owners or in the re-entry variant, which keep no footprint candidate for the first
    /// write), and 12 K² + 54 K + 60 from the depth at which the route's footprint passes the limit. The unshared
    /// settlement keeps nothing from one top-level settlement to the next, so each level settles the members above it
    /// again: 2 K³ + 49/2 K² + 153/2 K + 78, cubic where it was quartic. The three modes publish one tree and one set of
    /// metadata, without diagnostics but the re-entry variant's refusal (<see cref="RouteDiagnostics"/>). Until
    /// 2026-12-10: 7,792 frames at K = 8, 77,412 at 16 and 924,114 at 33.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void FullyQualifiedRoute_SettlesInQuadraticFrames(bool reentry)
    {
        foreach (var k in new[] { 1, 2, 3, 4, 6, 8, 12, 13, 14, 15, 16, 17, 20, 24, 32, 33 })
        {
            var source = Route(k, qualified: true, reentry);
            Parsed? first = null;
            foreach (var mode in Modes)
            {
                var parsed = Parse(source, mode);
                Assert.True(parsed.Diagnostics == RouteDiagnostics(source, reentry), $"K = {k}, {mode}: {parsed.Diagnostics}");
                Assert.True(QualifiedFrames(k, reentry, mode) == parsed.Frames, $"K = {k}, {mode}: {parsed.Frames} frames");
                AssertSamePublication(first ??= parsed, parsed, $"K = {k}, {mode}");
            }
        }

        // The closed forms are the growth: quadratic with shared settlements, cubic without.
        Assert.Equal(1_040, QualifiedFrames(8, reentry: false, Mode.Footprint));
        Assert.Equal(3_996, QualifiedFrames(16, reentry: false, Mode.Footprint));
        Assert.Equal(14_910, QualifiedFrames(33, reentry: false, Mode.Footprint));
        Assert.Equal(105_071, QualifiedFrames(33, reentry: false, Mode.Unshared));
    }

    /// <summary>
    /// THE SHORT ROUTE STAYS LINEAR: the matched control, whose inside reader writes <c>M.L.D</c>, takes 20 K + 56 frames
    /// in production (20 K + 84 until 2026-12-10) and 20 K + 90 unshared, as before; 22 K + 26 past the footprint limit.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void ShortRouteControl_StaysLinear(bool reentry)
    {
        foreach (var k in new[] { 1, 2, 4, 8, 13, 14, 15, 16, 17, 32, 64 })
        {
            var source = Route(k, qualified: false, reentry);
            Parsed? first = null;
            foreach (var mode in Modes)
            {
                var parsed = Parse(source, mode);
                Assert.True(parsed.Diagnostics == RouteDiagnostics(source, reentry), $"K = {k}, {mode}: {parsed.Diagnostics}");
                Assert.True(ShortFrames(k, reentry, mode) == parsed.Frames, $"K = {k}, {mode}: {parsed.Frames} frames");
                AssertSamePublication(first ??= parsed, parsed, $"K = {k}, {mode}");
                var former = FormerWalk(() => Parse(source, mode));
                AssertSamePublication(parsed, former, $"K = {k}, {mode}, former walk");
                Assert.InRange(parsed.Frames, 1, former.Frames);
            }
        }
    }

    /// <summary>
    /// THE DEPTHS THE WORK BOUND REFUSED ARE ACCEPTED. At K = 34 the former walk passed the static work bound (992,256
    /// units at that size) in every mode and the program was refused with
    /// <see cref="DiagnosticCode.StaticStructureLimitExceeded"/>; it and K = 40 now complete in every mode, publish one tree
    /// and one set of metadata, and evaluate to 4 under each — the re-entry variant is refused before it runs instead, for
    /// its outside reader alone (<see cref="RouteDiagnostics"/>).
    /// </summary>
    [Theory]
    [InlineData(34, false, 15_768, 113_743)]
    [InlineData(34, true, 15_773, 113_743)]
    [InlineData(40, false, 21_420, 175_918)]
    [InlineData(40, true, 21_425, 175_918)]
    public void DepthsTheWorkBoundRefused_AreAccepted_AndEvaluate(int k, bool reentry, long frames, long unsharedFrames)
    {
        var source = Route(k, qualified: true, reentry);
        Parsed? first = null;
        foreach (var mode in Modes)
        {
            var parsed = Parse(source, mode);
            Assert.True(parsed.Diagnostics == RouteDiagnostics(source, reentry), $"K = {k}, {mode}: {parsed.Diagnostics}");
            Assert.Equal(QualifiedFrames(k, reentry, mode), parsed.Frames);
            AssertSamePublication(first ??= parsed, parsed, $"K = {k}, {mode}");
            var value = InMode(mode, () => KatLangEngine.Run(source));
            if (reentry)
            {
                var (line, column) = OutsideReader(source);
                NeverPassingReadTests.AssertRefusedBeforeRunning(value, "D", line, column);
            }
            else
            {
                Assert.Equal("4", Assert.IsType<RunResult.Success>(value).ToDisplayString());
            }
        }

        Assert.Equal(frames, QualifiedFrames(k, reentry, Mode.Footprint));
        Assert.Equal(unsharedFrames, QualifiedFrames(k, reentry, Mode.Unshared));
        if (k != 34)
            return;
        foreach (var mode in new[] { Mode.Footprint, Mode.Unshared })
        {
            var former = FormerWalk(() => Parse(source, mode));
            Assert.Contains(nameof(DiagnosticCode.StaticStructureLimitExceeded), former.Diagnostics, StringComparison.Ordinal);
        }
    }

    // ── The former walk and each change on its own ──────────────────────────

    /// <summary>
    /// THE SEAMS ARE THE FORMER WALK: with the three changes switched off the route takes the frames item 9 of the
    /// 2026-12-08 follow-ups measured, in every mode, and publishes what production publishes.
    /// </summary>
    [Theory]
    [InlineData(2, false, 399, 404, 405)]
    [InlineData(2, true, 404, 404, 405)]
    [InlineData(4, false, 1_362, 1_367, 1_368)]
    [InlineData(8, false, 7_792, 7_797, 7_798)]
    [InlineData(16, false, 77_412, 77_417, 77_418)]
    [InlineData(16, true, 77_417, 77_417, 77_418)]
    public void FormerWalk_TakesTheFormerFrames(int k, bool reentry, long footprint, long exact, long unshared)
    {
        var source = Route(k, qualified: true, reentry);
        long[] expected = [footprint, exact, unshared];
        for (var i = 0; i < Modes.Length; i++)
        {
            var production = Parse(source, Modes[i]);
            var former = FormerWalk(() => Parse(source, Modes[i]));
            Assert.Equal(expected[i], former.Frames);
            AssertSamePublication(former, production, $"K = {k}, {Modes[i]}");
            Assert.Equal(0, former.Observations.SettlementSitesKept);
            Assert.Equal(0, former.Observations.SettlementSiteReuses);
            Assert.Equal(0, former.Observations.SettlementComponentTermReuses);
        }
    }

    /// <summary>
    /// EACH CHANGE, SWITCHED OFF ON ITS OWN AND WITH EVERY OTHER, PUBLISHES WHAT PRODUCTION PUBLISHES: the thirty-two
    /// combinations of the five seams, below and past the footprint limit, in the three share modes. On this route only
    /// the cut at once takes fewer frames than production. The pinned row is each change's share at K = 12 in
    /// production: without one key per resolution the route is quartic still, with every second write cut at once it is
    /// cheaper (the route has no settlement between its writes to keep whole), without site settlements or without
    /// direct terms it is cubic, and second writes walked inside one another change nothing (the route never has two).
    /// </summary>
    [Fact]
    public void EveryCombinationOfTheChanges_PublishesTheSameMetadata()
    {
        foreach (var (k, reentry) in new[] { (5, false), (12, false), (15, true), (18, false) })
        {
            var source = Route(k, qualified: true, reentry);
            foreach (var mode in Modes)
            {
                var production = Parse(source, mode);
                for (var mask = 1; mask < 1 << Seams.Length; mask++)
                {
                    Func<Parsed> work = () => Parse(source, mode);
                    for (var bit = 0; bit < Seams.Length; bit++)
                    {
                        if ((mask & (1 << bit)) == 0)
                            continue;
                        var (seam, inner) = (Seams[bit].Seam, work);
                        work = () => With(seam, inner);
                    }

                    var switched = work();
                    AssertSamePublication(production, switched, $"K = {k}, {mode}, seams {mask}");
                    // The one combination that is cheaper on this route: every second write cut at once, alone or with
                    // the two reuses that do not depend on it.
                    if ((mask & 0b0001) != 0 || (mask & 0b0010) == 0)
                        Assert.True(switched.Frames >= production.Frames, $"K = {k}, {mode}, seams {mask}: {switched.Frames} < {production.Frames}");
                }
            }
        }

        var route = Route(12, qualified: true, reentry: false);
        Assert.Equal(2_012, Parse(route).Frames);
        long[] alone = [.. Seams.Select(seam => With(seam.Seam, () => Parse(route)).Frames)];
        output.WriteLine($"K = 12, each change off on its own: {string.Join(" / ", alone)}");
        Assert.Equal([9_344L, 1_641L, 7_974L, 3_272L, 2_012L], alone);
    }

    /// <summary>
    /// THE COUNTERS: production keeps site settlements and takes them again, and its discoveries take direct terms; each
    /// seam switches its own mechanism off and no other; the unshared settlement keeps no site settlement (it keeps
    /// nothing between top-level settlements) and still takes direct terms, which live inside one discovery.
    /// </summary>
    [Fact]
    public void EachMechanism_IsCountedWhereItWorks_AndSwitchedOffByItsSeam()
    {
        var source = Route(12, qualified: true, reentry: false);
        var production = Parse(source).Observations;
        output.WriteLine($"sites kept {production.SettlementSitesKept} (peak weight {production.SettlementSitePeakWeight}), reused "
            + $"{production.SettlementSiteReuses}, stale {production.SettlementSiteStaleViews}; direct terms reused {production.SettlementComponentTermReuses}");
        Assert.True(production.SettlementSitesKept > 0);
        Assert.True(production.SettlementSiteReuses > 0);
        Assert.True(production.SettlementSitePeakWeight > 0);
        Assert.True(production.SettlementComponentTermReuses > 0);
        Assert.Equal(0, production.SettlementSiteStaleViews);

        var perRun = With(PropertyExposureResolver.SiteSettlementsPerRunForTesting, () => Parse(source)).Observations;
        Assert.Equal(0, perRun.SettlementSitesKept);
        Assert.Equal(0, perRun.SettlementSiteReuses);
        Assert.Equal(0, perRun.SettlementSitePeakWeight);
        Assert.True(perRun.SettlementComponentTermReuses > 0);

        var perVertex = With(PropertyExposureResolver.ComponentTermsPerVertexForTesting, () => Parse(source)).Observations;
        Assert.Equal(0, perVertex.SettlementComponentTermReuses);
        Assert.True(perVertex.SettlementSiteReuses > 0);

        var unshared = Parse(source, Mode.Unshared).Observations;
        Assert.Equal(0, unshared.SettlementSitesKept);
        Assert.Equal(0, unshared.SettlementSiteReuses);
        Assert.True(unshared.SettlementComponentTermReuses > 0);
    }

    /// <summary>
    /// THE SITE TABLE IS BOUNDED: it keeps within the resolution's residual capacity and what it does not keep is settled
    /// again. Without capacity nothing is kept and the route takes the frames of the walk without site settlements; with
    /// room for a few entries it keeps those and takes fewer; the published metadata never changes.
    /// </summary>
    [Fact]
    public void SiteSettlements_StopAtTheResidualCapacity_AndTheRestIsSettledAgain()
    {
        var source = Route(12, qualified: true, reentry: false);
        var production = Parse(source);
        var perRun = With(PropertyExposureResolver.SiteSettlementsPerRunForTesting, () => Parse(source));
        var none = WithCapacity(0, () => Parse(source));
        AssertSamePublication(production, none, "no capacity");
        Assert.Equal(0, none.Observations.SettlementSitesKept);
        Assert.Equal(0, none.Observations.SettlementSiteReuses);
        Assert.Equal(perRun.Frames, none.Frames);

        var peak = production.Observations.SettlementSitePeakWeight;
        var some = WithCapacity(checked((int)(peak / 4)), () => Parse(source));
        AssertSamePublication(production, some, "a quarter of the capacity used");
        Assert.InRange(some.Observations.SettlementSitesKept, 1, production.Observations.SettlementSitesKept - 1);
        Assert.InRange(some.Observations.SettlementSitePeakWeight, 1, peak / 4);
        Assert.InRange(some.Frames, production.Frames + 1, perRun.Frames - 1);
        output.WriteLine($"frames: capacity 0 {none.Frames}, a quarter {some.Frames}, production {production.Frames}; "
            + $"kept {some.Observations.SettlementSitesKept} of {production.Observations.SettlementSitesKept}");
    }

    /// <summary>
    /// A KEPT SITE SETTLEMENT ANSWERS ONLY WHILE ITS VIEWS STAND. After the first site settlement is taken again, the
    /// published fact view is advanced by a retarget that keeps every declaration: the entries kept from the former view
    /// are dropped and settled again, and every property publishes what an undisturbed resolution publishes.
    /// </summary>
    [Fact]
    public void KeptSiteSettlements_AreDroppedWhenTheFactViewMoves_AndThePublicationStands()
    {
        var source = Route(12, qualified: true, reentry: false);
        var (undisturbed, quiet) = ResolveRoute(source, retarget: false);
        var (retargeted, moved) = ResolveRoute(source, retarget: true);
        output.WriteLine($"frames {quiet.RequiredAncestorSettlementFrames} -> {moved.RequiredAncestorSettlementFrames}; "
            + $"site reuses {quiet.SettlementSiteReuses} -> {moved.SettlementSiteReuses}, stale {moved.SettlementSiteStaleViews}");
        Assert.Equal(0, quiet.SettlementSiteStaleViews);
        Assert.True(moved.SettlementSiteStaleViews > 0);
        Assert.True(moved.RequiredAncestorSettlementFrames > quiet.RequiredAncestorSettlementFrames);
        Assert.Equal(undisturbed, retargeted);
    }

    private static (string Metadata, FrontEndTraversalObservations Observations) ResolveRoute(string source, bool retarget)
    {
        var detected = ParameterDetector.DetectPrevalidated(SourceProvenance.ParseSyntaxValidRoot(source));
        Assert.Empty(detected.Diagnostics);
        var diagnostics = new DiagnosticBag();
        var resolved = Assert.IsType<Algorithm.User>(ImplicitArgumentResolver.ResolvePrevalidated(detected, observations: null, diagnostics));
        Assert.Empty(diagnostics);
        var publication = resolved.CompletedStructure!;
        var observations = new FrontEndTraversalObservations();
        if (retarget)
        {
            observations.RequiredAncestorSettlementObserver = _ =>
            {
                if (observations.SettlementSiteReuses == 0)
                    return;
                var version = publication.Facts.ViewVersion;
                publication.Facts.Retarget(publication.Entry!, resolved with { });
                Assert.Equal(version + 1, publication.Facts.ViewVersion);
                observations.RequiredAncestorSettlementObserver = null;
            };
        }

        var root = PropertyExposureResolver.Resolve(resolved, observations);
        return (FrontEndMemoryProbe.RequirementFingerprint(root) + "\n" + ExposureSettlementFrameChargeTests.Metadata(root), observations);
    }

    // ── The second write ────────────────────────────────────────────────────

    /// <summary>
    /// A program of the audit's fuzz generator, kept verbatim (its front-end errors included: exposure classifies the
    /// recovered tree all the same). <c>L</c> of <c>M.B</c> writes <c>C</c>, <c>P</c> and <c>q</c> through the level's
    /// open walks, which reach <c>B.L</c> and so each of them again, binding one owner fewer.
    /// </summary>
    internal const string SecondWriteWitness = """
        L(z) = {
          open B.C.C
          X = {
            C(0) = N + 4 + A.M.M + X + L + A
            C(z) = z + X.Algorithm * z - X(Q.M.B(8))
            Q.M.M
          }
          public C = L - M * Q(C) + N(Y(1)) * A.Y.X * z - C * Q(M(N.L.Y))
          B(0) = z
          B(z) = z
          B * N.M + L - P
        }
        M = {
          open Y
          M = A + M - q + M - Y + B
          B = {
            open Q.L, L.B.P, B.L
            public L(z, y) = C * P - 4 - q - B
            { Q } - p - L * p
          }
          public M = C.B.L
          N
        }
        L
        """;

    /// <summary>
    /// THE SECOND WRITE IS WALKED, NOT CUT. In <see cref="SecondWriteWitness"/> the settlement of <c>C</c> reaches the
    /// level's open walks, which reach <c>C</c> again under another write. Walked, that second write is cut at the open
    /// walks, whose settlement is therefore whole and answers the settlements of <c>P</c> and <c>q</c> that follow: 88
    /// frames, the former walk's. Cut at the first write instead, the open walks stay partial until <c>C</c> completes,
    /// nothing of them is kept, and every later settlement walks them again: 146 frames. Both publish the same metadata.
    /// </summary>
    [Fact]
    public void SecondWriteOfAReferenceInProgress_IsWalkedOnce_SoTheCycleInsideItStaysWhole()
    {
        var source = SecondWriteWitness.ReplaceLineEndings("\n") + "\n";
        var production = Parse(source);
        var former = FormerWalk(() => Parse(source));
        var cutAtOnce = With(PropertyExposureResolver.TwinWritesCutAtOnceForTesting, () => Parse(source));
        Assert.NotEqual("", production.Diagnostics);
        AssertSamePublication(former, production, "production");
        AssertSamePublication(former, cutAtOnce, "cut at once");
        AssertSamePublication(former, Parse(source, Mode.Unshared), "unshared");
        Assert.Equal(88, former.Frames);
        Assert.Equal(88, production.Frames);
        Assert.Equal(146, cutAtOnce.Frames);
    }

    /// <summary>
    /// A program of the same generator, verbatim: its members read one another through the level's open walks under
    /// several writes each, and the walk given to one reference's second write meets the second write of another
    /// reference (the frames differ with <see cref="PropertyExposureResolver.SecondWritesNestedForTesting"/>).
    /// </summary>
    internal const string NestedSecondWriteWitness = """
        L(q, z) = N - N - q - { q } - N.C.Q
        P = {
          L = {
            public A(q) = {
              open N.A.L
              Q(p, q) = B - X - Q.L.N(1) - B(B(M.B)) + C + M.Y
              B = B.Y.C
              Q + P(M) + Q + M + A.P.L - q * L
            }
            A * B - 5
          }
          public N = {
            public Q = C(M)
            public M = Q.L
            A = P + Y + A - 8 * Q
            P(A)
          }
          A.L - Q(Y) * { L(1) } + C - B
        }
        C = M - X.Q
        9
        """;

    /// <summary>
    /// ONE SECOND WRITE AT A TIME. In <see cref="NestedSecondWriteWitness"/> the walk given to a second write meets the
    /// second write of another reference. Walking that one too, and so on inside one another, repeats each reference's
    /// walk once per reference around it: 1,013 frames. Cutting every second write at once keeps nothing between the
    /// writes whole: 1,141 frames, two fewer than the former walk's 1,143. One walk at a time takes 969.
    /// </summary>
    [Fact]
    public void SecondWriteInsideAnotherSecondWrite_IsCut()
    {
        var source = NestedSecondWriteWitness.ReplaceLineEndings("\n") + "\n";
        var production = Parse(source);
        var former = FormerWalk(() => Parse(source));
        var cutAtOnce = With(PropertyExposureResolver.TwinWritesCutAtOnceForTesting, () => Parse(source));
        var nested = With(PropertyExposureResolver.SecondWritesNestedForTesting, () => Parse(source));
        AssertSamePublication(former, production, "production");
        AssertSamePublication(former, cutAtOnce, "cut at once");
        AssertSamePublication(former, nested, "nested");
        AssertSamePublication(former, Parse(source, Mode.ExactBoundOwners), "exact bound owners");
        AssertSamePublication(former, Parse(source, Mode.Unshared), "unshared");
        Assert.Equal(1_143, former.Frames);
        Assert.Equal(969, production.Frames);
        Assert.Equal(1_013, nested.Frames);
        Assert.Equal(1_141, cutAtOnce.Frames);
    }

    /// <summary>
    /// A program of the same generator, verbatim, that the repair makes dearer: a second write is met while another
    /// one is being walked, so it is cut, and what lies between the two writes of its reference stays partial.
    /// </summary>
    internal const string DearerWitness = """
        N(x) = { M }
        B = M.A
        Q = X
        C = N.B.B
        A = {
          C = A.X
          public A(x, y) = {
            open C.B, Y.L
            public N = B.P
            B = 5 + Q - N * A
            Y.N({ C })
          }
          public L = {
            L = Y.Y.N
            public N = C - P.P.Y + N.N + B(8) - B * N(X)
            M.Q.Y + 3 + 3 - Y
          }
          M(P(N.X)) * P * { L.A.C }
        }
        2 + C
        """;

    /// <summary>
    /// WHAT COSTS MORE. A settlement between two writes of one reference is whole only when the inner write is walked.
    /// Where the inner write is cut (a second write is being walked already), that settlement is kept nowhere and the
    /// next settlement that asks for it walks it again: <see cref="DearerWitness"/> takes 158 frames where the former
    /// walk took 139, and publishes the same tree and metadata. Its charge is its new frame count, as for every
    /// program; second writes walked inside one another take the former 139 here, and the cut at once 132.
    /// </summary>
    [Fact]
    public void ACutSecondWrite_LeavesTheSettlementsAroundItPartial_AndTheyAreWalkedAgain()
    {
        var source = DearerWitness.ReplaceLineEndings("\n") + "\n";
        var production = Parse(source);
        var former = FormerWalk(() => Parse(source));
        var cutAtOnce = With(PropertyExposureResolver.TwinWritesCutAtOnceForTesting, () => Parse(source));
        var nested = With(PropertyExposureResolver.SecondWritesNestedForTesting, () => Parse(source));
        AssertSamePublication(former, production, "production");
        AssertSamePublication(former, cutAtOnce, "cut at once");
        AssertSamePublication(former, nested, "nested");
        AssertSamePublication(former, Parse(source, Mode.ExactBoundOwners), "exact bound owners");
        AssertSamePublication(former, Parse(source, Mode.Unshared), "unshared");
        Assert.Equal(139, former.Frames);
        Assert.Equal(158, production.Frames);
        Assert.Equal(139, nested.Frames);
        Assert.Equal(132, cutAtOnce.Frames);
    }

    /// <summary>
    /// A program of the same generator, verbatim (its front-end errors included): nested owners whose members read one
    /// another through opens, paths and calls. Of the 29,250 entries measured it rose the most.
    /// </summary>
    internal const string DearestWitness = """
        L = {
          open B
          A(z, y) = N
          { 2 } - Q
        }
        N = {
          P(y, x) = {
            B = M.B
            public M = X.B
            X({ N.Q }) - L * Q.C.B - { { M.X } }
          }
          A(0) = 1 * { L({ X }) } - Y + Q.X * N
          A(q) = q + B.M.Q - Y.N.Y(C) - L.Q(M) - X - M
          B = X.X.C
          M.Q.C - Y.Q - 0
        }
        Q = C.X
        C = {
          C = {
            M(p) = {
              open Q
              L(y, p) = {
                open X
                L = X(X(P.Q(C))) + p
                public A = y * Q.P.N + 3 - p
                X = P.P - 8 + N.M(Y) * B
                B
              }
              B
            }
            public Y = {
              public X(z) = A.L
              M = M + Y
              A * M + L - C(Q(M)) + N * A.N
            }
            L(x, p) = {
              X = 1 - x
              public C = A - x + Y.P.Y * P(2)
              public L = {
                open Q
                public M = C.L
                N = L.M.A - L * P * 0
                public Q = X.N
                C(p, y) = { Q.C.N } * p
                B(p) + M * N.L * X({ { { x } } })
              }
              M - { Y.Y.B(L.M) } - L(p) - x * C.B.X(Y.Q)
            }
            A(0) = C * N * X - 7 * Y.L - 4 + L.P
            A(q) = C + C + N.A * { q } - C.L.P + q
            Q(A.Y)
          }
          public N = {
            B = { 2 } * N * L - C
            public Q = {
              Q(p, q) = {
                public Q(z) = C(1) - M.M(N.M) - p
                q - { q } - p - q - P(X)
              }
              public A = { Q }
              C(p) = P + X - p + X(p)
              N - B(Y) - C - N + { { { N.P.C } } }
            }
            { { P(X) } }
          }
          M = B - { Q } * B(N) * X.N * Q(M)
          public L = C + N.Y.L - A(B(Y)) - C.M.X
          N - L - A(C) + X(A(Q))
        }
        A = {
          open B
          P = { P }
          B(P)
        }
        P = M - A({ Y }) * P + X
        Y
        """;

    /// <summary>
    /// THE LARGEST RISE (owner decision of December 10 2026: a program the repair makes dearer is charged its own frames
    /// under the unchanged charge rule). <see cref="DearestWitness"/> took 1,047,098 settlement frames and takes 1,114,864
    /// (6.5% more), with the same diagnostics, tree and metadata; production still admits it. With exact bound owners it
    /// passes its work bound and is refused with <see cref="DiagnosticCode.StaticStructureLimitExceeded"/>, as before.
    /// </summary>
    [Fact]
    public void TheLargestMeasuredRise_IsChargedItsOwnFrames_AndPublishesWhatTheFormerWalkPublishes()
    {
        var source = DearestWitness.ReplaceLineEndings("\n") + "\n";
        var production = Parse(source);
        var former = FormerWalk(() => Parse(source));
        AssertSamePublication(former, production, "production");
        Assert.DoesNotContain(nameof(DiagnosticCode.StaticStructureLimitExceeded), production.Diagnostics, StringComparison.Ordinal);
        Assert.Equal(1_047_098, former.Frames);
        Assert.Equal(1_114_864, production.Frames);
        foreach (var exact in new[] { Parse(source, Mode.ExactBoundOwners), FormerWalk(() => Parse(source, Mode.ExactBoundOwners)) })
            Assert.Contains(nameof(DiagnosticCode.StaticStructureLimitExceeded), exact.Diagnostics, StringComparison.Ordinal);
    }

    // ── Generated programs and the re-entry family ──────────────────────────

    /// <summary>
    /// Generated levels dense in cycles (<see cref="MixedCycleMemberScheduleTests.GeneratedCyclicLevels"/>: members
    /// reading siblings and themselves, library paths, paths through the owner, opened names, parameterized members,
    /// nested owners, detached readers): production, each change switched off on its own and the former walk publish the
    /// same diagnostics, tree and metadata for every program, in the sharing modes and unshared.
    /// </summary>
    [Fact]
    public void GeneratedCyclicLevels_PublishWhatTheFormerWalkPublishes()
    {
        long productionFrames = 0, formerFrames = 0, lower = 0, higher = 0, count = 0;
        foreach (var source in MixedCycleMemberScheduleTests.GeneratedCyclicLevels(160, seed: 1210))
        {
            count++;
            var production = Parse(source);
            var former = FormerWalk(() => Parse(source));
            AssertSamePublication(former, production, $"program {count}\n{source}");
            foreach (var (name, seam) in Seams)
                AssertSamePublication(former, With(seam, () => Parse(source)), $"program {count}, {name}\n{source}");
            AssertSamePublication(former, Parse(source, Mode.ExactBoundOwners), $"program {count}, exact bound owners\n{source}");
            AssertSamePublication(former, Parse(source, Mode.Unshared), $"program {count}, unshared\n{source}");
            productionFrames += production.Frames;
            formerFrames += former.Frames;
            if (production.Frames < former.Frames) lower++;
            if (production.Frames > former.Frames) higher++;
        }

        output.WriteLine($"{count} programs: frames {formerFrames} -> {productionFrames}; fewer in {lower}, more in {higher}");
        Assert.InRange(productionFrames, 1, formerFrames);
        Assert.True(lower > 0);
    }

    /// <summary>
    /// The consulted-level re-entry family (100 cases: every route, wrapper and reference shape of the landing, with the
    /// shared-settlement, bound-owner and mixed-footprint series): production publishes what the former walk publishes in
    /// every share mode, in fewer frames overall.
    /// </summary>
    [Fact]
    public void ReentryFamily_PublishesWhatTheFormerWalkPublishes()
    {
        long productionFrames = 0, formerFrames = 0, higher = 0, largestRise = 0;
        foreach (var reentryCase in ConsultedLevelReentryFamily.Cases)
        {
            foreach (var mode in Modes)
            {
                var production = Parse(reentryCase.Source, mode);
                var former = FormerWalk(() => Parse(reentryCase.Source, mode));
                AssertSamePublication(former, production, $"{reentryCase.Id}, {mode}");
                if (mode != Mode.Footprint)
                    continue;
                productionFrames += production.Frames;
                formerFrames += former.Frames;
                if (production.Frames > former.Frames) higher++;
                largestRise = Math.Max(largestRise, production.Frames - former.Frames);
            }
        }

        output.WriteLine($"frames {formerFrames} -> {productionFrames}; more in {higher} cases, by at most {largestRise}");
        Assert.InRange(productionFrames, 1, formerFrames - 1);
        Assert.Equal(0, higher);
    }
}
