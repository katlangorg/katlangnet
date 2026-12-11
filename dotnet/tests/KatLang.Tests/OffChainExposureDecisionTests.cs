using System.Text;

namespace KatLang.Tests;

using Mode = PropertyExposureResolver.SettlementShareMode;

/// <summary>
/// THE CHECK-SITE RULE (owner decision of 2026-11-29: option C of
/// <c>docs/design/offchain-exposure-owner-decision-brief-2026-11.md</c>; <c>evaluator-and-hosting.md</c>, THE CHECK SITE
/// OF A NAVIGATED MEMBER and THE ABSENCE RECORD). A path written in a member's body is checked in that body's scope, so a
/// reader that selects the member is charged only what the part of its chain that the member's declaring scope shares can
/// supply; and a kept settlement answers only a site it holds from, so reuse never changes a classification. These are the
/// decision brief's witnesses with the DECIDED outcomes. Each test names what it pinned before the decision (the exact-key
/// share's answer from every site, and the resolution-wide guard <c>SettlementShare.SawOffChainLookup</c>, both retired).
/// Every production classification is the unshared settlement's (<see cref="Mode.Unshared"/>) and the exact-bound-owner
/// share's (<see cref="Mode.ExactBoundOwners"/>). Public-engine runs locate the access checks. The cost controls count
/// settlement frames and component completions.
/// </summary>
public sealed class OffChainExposureDecisionTests
{
    // ── Harness ─────────────────────────────────────────────────────────────

    private static T InMode<T>(Mode mode, Func<T> work)
    {
        var previous = PropertyExposureResolver.SettlementShareModeForTesting.Value;
        PropertyExposureResolver.SettlementShareModeForTesting.Value = mode;
        try { return work(); }
        finally { PropertyExposureResolver.SettlementShareModeForTesting.Value = previous; }
    }

    /// <summary>
    /// The eager parse of <paramref name="source"/>: every property's metadata and the counters. The front end accepts the
    /// source or refuses only its never-passing reads (owner decision of 2026-12-09, Option B), a pass that runs after the
    /// exposure judgment and changes no metadata: a program whose impossible check is written outside its owner is refused
    /// before it runs, and still publishes the classification these pins check.
    /// </summary>
    internal static (string Metadata, FrontEndTraversalObservations Observations) Parse(string source)
    {
        var observations = new FrontEndTraversalObservations();
        var parsed = Parser.ParseObserved(source, options: null, observations);
        Assert.All(parsed.Diagnostics, static diagnostic => Assert.True(SourceProvenance.IsNeverPassingRead(diagnostic), diagnostic.Message));
        return (ExposureSettlementFrameChargeTests.Metadata(parsed.Root), observations);
    }

    private static Algorithm.User Root(string source) => SourceProvenance.ParseAllowingNeverPassingReads(source).Root;

    private static Property Member(Algorithm root, params string[] path) => ExposureOpenChainComplexityTests.Member(root, path);

    private static void AssertRequires(Property property, params (string Name, int Depth)[] requirements)
        => ExposureOpenChainComplexityTests.AssertRequires(property, requirements);

    private static RunResult RunClean(string source)
    {
        SourceProvenance.ParseValid(source);
        return KatLangEngine.Run(source);
    }

    internal static string Value(string source) => Assert.IsType<RunResult.Success>(RunClean(source)).ToDisplayString();

    /// <summary>
    /// The program is refused before it runs (owner decision of 2026-12-09, Option B): one of its never-passing reads is
    /// written at <paramref name="line"/>, <paramref name="column"/> and selects <paramref name="member"/>.
    /// </summary>
    internal static void AssertRefusedBeforeRunning(string source, string member, int line, int column)
        => NeverPassingReadTests.AssertRefusedBeforeRunning(KatLangEngine.Run(source), member, line, column);

    /// <summary>
    /// Reuse changes no classification: production (footprints), the exact-bound-owner share and the unshared settlement
    /// publish the same metadata, and no declaration publishes a requirement that no level of its chain can supply.
    /// </summary>
    internal static string AssertEveryModeAgrees(string source)
    {
        var production = Parse(source).Metadata;
        Assert.Equal(InMode(Mode.Unshared, () => Parse(source)).Metadata, production);
        Assert.Equal(InMode(Mode.ExactBoundOwners, () => Parse(source)).Metadata, production);
        Assert.Empty(ExposureCensus.CensusRunner.UnsuppliedRequirements(Root(source)));
        return production;
    }

    // ── Witnesses ───────────────────────────────────────────────────────────

    // RES-08's own example, with a reader inside F: Box.R's check of F.A is made in R's scope, where F is no static ancestor.
    private const string BoxR = "Box = { public R = if(false, F.A, 0) }\n";

    /// <summary>
    /// WITNESS A — A CHECK THAT CAN NEVER PASS IS NO REQUIREMENT OF A READER INSIDE THE OWNER (RES-08). <c>Box.R</c>
    /// requires nothing, and <c>H(k) = Box.R + k</c> inside <c>F(y)</c> settles <c>R</c>'s seed where <c>H</c>'s chain and
    /// <c>Box</c>'s declaring chain meet, the root, where <c>F</c> is on no level: <c>H</c> is exported and <c>F.H(1)</c>
    /// is <c>1</c>. Before the decision <c>R</c>'s seed was settled from <c>H</c>'s own site, <c>H</c> was published local-only
    /// on <c>y</c>, and the outer call was refused with <c>LocalOnlyProperty(H)</c> at line 7, column 1, although no read of
    /// <c>y</c> can ever succeed through <c>R</c> (the census recorded it as M2 <c>model-false-admission</c>). Since the
    /// owner decision of 2026-12-09 (Option B, THE NEVER-PASSING READ) the read <c>F.A</c>, written in <c>Box</c> outside
    /// <c>F</c>, is itself a program error: every program here is refused before it runs, at line 6, column 30 (until then
    /// <c>F.H(1)</c> and <c>F(5)</c> gave <c>1</c> and <c>Box.R</c> gave <c>0</c>). The classification is unchanged.
    /// </summary>
    [Fact]
    public void ACheckThatCanNeverPass_IsNoRequirementOfAReaderInsideTheOwner()
    {
        const string owner = "F(y) = {\nA = y + 1\npublic H(k) = Box.R + k\nH(1)\n}\n" + BoxR;
        AssertEveryModeAgrees(owner + "0\n");
        var root = Root(owner + "0\n");
        AssertRequires(Member(root, "Box", "R"));
        AssertRequires(Member(root, "F", "A"), ("y", 0));
        AssertRequires(Member(root, "F", "H"));
        foreach (var row in new[] { "F.H(1)", "F(5)", "Box.R" })
            AssertRefusedBeforeRunning(owner + row + "\n", "A", 6, 30);
    }

    /// <summary>
    /// The owner's own brief, written with its indentation: the approved outcome of witness A, <c>1</c>, until the owner
    /// decision of 2026-12-09 (Option B) refused the program before it runs, at <c>F.A</c>.
    /// </summary>
    [Fact]
    public void WitnessA_AsApproved_IsRefusedBeforeRunning()
    {
        const string program = """
            F(y) = {
                A = y + 1
                public H(k) = Box.R + k
                H(1)
            }
            Box = { public R = if(false, F.A, 0) }
            F.H(1)

            """;
        AssertEveryModeAgrees(program);
        AssertRequires(Member(Root(program), "F", "H"));
        AssertRefusedBeforeRunning(program, "A", 6, 30);
    }

    /// <summary>
    /// THE SAME CHECK NO LONGER DEPENDS ON THE READER'S KEY. Before the decision the parameterless <c>H = Box.R</c> took
    /// <c>Box.R</c>'s own stored answer and was exported, while <c>H(k) = Box.R + k</c>, whose key differs, computed the
    /// answer afresh and required <c>y</c>; and likewise <c>H = K.M(1)</c> (exported) against <c>H(y) = K.M(1) + y</c>
    /// (<c>x@0</c>). Both forms of both programs are exported now, in every share mode: the never-passing check is
    /// charged to neither. (Each program holds that check written outside its owner, a read that can never pass, so the
    /// front end refuses it before it runs since the owner decision of 2026-12-09, Option B; <c>F.H</c> gave <c>0</c>.)
    /// </summary>
    [Fact]
    public void TheSameCheck_IsExportedWhateverTheReadersKey()
    {
        const string boxReader = "F(y) = {\nA = y + 1\npublic H = Box.R\nH\n}\n" + BoxR;
        AssertEveryModeAgrees(boxReader + "0\n");
        AssertRequires(Member(Root(boxReader + "0\n"), "F", "H"));
        AssertRefusedBeforeRunning(boxReader + "F.H\n", "A", 6, 30);

        const string library = "K = { public M(z) = F.G + z }\n";
        const string plain = library + "F(x) = {\npublic G = x + 1\npublic H = K.M(1)\n0\n}\n0\n";
        const string withParameter = library + "F(x) = {\npublic G = x + 1\npublic H(y) = K.M(1) + y\n0\n}\n0\n";
        AssertEveryModeAgrees(plain);
        AssertEveryModeAgrees(withParameter);
        AssertRequires(Member(Root(plain), "F", "H"));
        AssertRequires(Member(Root(withParameter), "F", "H"));
        AssertRequires(Member(Root(plain), "F", "G"), ("x", 0));
        AssertRequires(Member(Root(plain), "K", "M"));
    }

    /// <summary>
    /// THE LATENT CHECK IS UNCHANGED: the off-chain read itself is refused, at <c>G</c> inside <c>K.M</c>, on every route,
    /// while <c>H</c> passes its own check from outside <c>F</c> (and inside <c>F</c>). Until the owner decision of
    /// 2026-12-09 (Option B) the evaluator refused that read where it made it, and a reader that never demanded it (a lazy
    /// list slot it does not select) ran: <c>F.H</c> with <c>H = [K.M(1), 7][1]</c> was <c>7</c>. The read is written in
    /// <c>K</c>, outside <c>F</c>, so it can never pass: every one of these programs is now refused before it runs, at
    /// <c>F.G</c>.
    /// </summary>
    [Fact]
    public void TheLatentCheck_FailsAtTheMemberTheEvaluatorChecks()
    {
        const string library = "K = { public M(z) = F.G + z }\n";
        const string demanding = library + "F(x) = {\npublic G = x + 1\npublic H = K.M(1)\nH\n}\n";
        const string lazy = library + "F(x) = {\npublic G = x + 1\npublic H = [K.M(1), 7][1]\nH\n}\n";
        AssertEveryModeAgrees(demanding + "0\n");
        AssertEveryModeAgrees(lazy + "0\n");
        AssertRequires(Member(Root(demanding + "0\n"), "F", "H"));
        AssertRequires(Member(Root(lazy + "0\n"), "F", "H"));
        AssertRefusedBeforeRunning(demanding + "F.H\n", "G", 1, 21);
        AssertRefusedBeforeRunning(demanding + "F(5)\n", "G", 1, 21);
        AssertRefusedBeforeRunning(lazy + "F.H\n", "G", 1, 21);
        AssertRefusedBeforeRunning(lazy + "F(5)\n", "G", 1, 21);
    }

    /// <summary>
    /// WITNESS B — AN UNRELATED DECLARATION NO LONGER HIDES A REQUIREMENT THAT CAN PASS. <c>W = F.G</c> inside <c>F</c>
    /// needs an activation of <c>F</c>, which every reader inside <c>F</c> has, so <c>W</c> and its reader <c>X</c> are
    /// local-only on <c>x</c>, and <c>F.X</c> is refused at <c>X</c>. Before the decision, adding the unrelated root read
    /// <c>R = F.W</c>, settled first from the root where <c>F</c> is off the chain, made the exact-key share hand its answer
    /// (nothing) to <c>W</c>'s and <c>X</c>'s settlements: both were published exported and <c>F.X</c> read <c>7</c>. Now
    /// that kept answer records <c>F</c> as absent from its site's chain, a site inside <c>F</c> is refused it, and the
    /// program with <c>R</c> publishes what the program without it publishes. (<c>F.X</c>, and <c>R = F.W</c>, are reads
    /// written outside <c>F</c> that can never pass: since the owner decision of 2026-12-09, Option B, the front end refuses
    /// them before the program runs, where the evaluator refused <c>F.X</c> at <c>X</c>.)
    /// </summary>
    [Fact]
    public void ADetachedReadSettledFirst_NoLongerHidesARequirementThatCanPass()
    {
        const string owner = "F(x) = {\npublic G = x + 1\npublic W = F.G\npublic X = [W, 7][1]\nX\n}\n";
        const string withRootRead = owner + "R = F.W\n";
        var alone = AssertEveryModeAgrees(owner + "0\n");
        var together = AssertEveryModeAgrees(withRootRead + "0\n");
        Assert.Equal(alone, string.Concat(together.Split('\n').Where(line => !line.StartsWith(".R|", StringComparison.Ordinal)).Select(line => line + "\n")).TrimEnd('\n') + "\n");

        foreach (var program in new[] { owner, withRootRead })
        {
            var root = Root(program + "0\n");
            AssertRequires(Member(root, "F", "G"), ("x", 0));
            AssertRequires(Member(root, "F", "W"), ("x", 0));
            AssertRequires(Member(root, "F", "X"), ("x", 0));
        }

        AssertRequires(Member(Root(withRootRead + "0\n"), "R"));
        AssertRefusedBeforeRunning(owner + "F.X\n", "X", 7, 1);
        AssertRefusedBeforeRunning(withRootRead + "F.X\n", "X", 8, 1);
        // The kept answer of the detached read was tested against the readers inside F, and refused.
        Assert.True(Parse(withRootRead + "0\n").Observations.SettlementAbsenceRefusals > 0);
    }

    /// <summary>
    /// The owner's own brief, written with its indentation: the approved outcome of witness B, with and without <c>R</c>,
    /// a refusal at <c>X</c> — made before the program runs since the owner decision of 2026-12-09 (Option B).
    /// </summary>
    [Theory]
    [InlineData(true, 8)]
    [InlineData(false, 7)]
    public void WitnessB_AsApproved_IsRefusedAtX(bool withUnrelatedDeclaration, int line)
    {
        var program = "F(x) = {\n    public G = x + 1\n    public W = F.G\n    public X = [W, 7][1]\n    X\n}\n"
            + (withUnrelatedDeclaration ? "R = F.W\n" : "") + "F.X\n";
        AssertEveryModeAgrees(program);
        var root = Root(program);
        AssertRequires(Member(root, "F", "W"), ("x", 0));
        AssertRequires(Member(root, "F", "X"), ("x", 0));
        AssertRefusedBeforeRunning(program, "X", line, 1);
    }

    /// <summary>
    /// A LATER COMPONENT NEEDS NO GUARD. Inside <c>F</c>, two libraries read each other and <c>K.M(1)</c>, whose own
    /// settlement found <c>F</c> absent first. Before the decision the resolution then solved no component equations, so
    /// that the members took that settlement's exact-key answer and not the fresh discovery walk's, which charged
    /// <c>x</c> (the asking-site answer). Under the check-site rule both walks compute the same thing: <c>G</c>'s check
    /// inside <c>K.M</c> can never pass, so <c>B0</c>, <c>B1</c> and <c>R</c> are exported in every share mode, the
    /// component is solved by its equations. <c>F.R</c> read <c>7</c> until the owner decision of 2026-12-09 (Option B):
    /// the program is refused before it runs, at <c>F.G</c> written in <c>K</c>, a read that can never pass.
    /// </summary>
    [Fact]
    public void ALaterComponent_IsSolvedByItsEquations_AndKeepsItsClassification()
    {
        const string program = "K = { public M(z) = F.G + z }\nF(x) = {\npublic G = x + 1\n"
            + "L0 = {\nopen L1\npublic B0 = if(1 < 0, B1, [K.M(1), 7][1])\n}\n"
            + "L1 = {\nopen L0\npublic B1 = if(1 < 0, B0, [K.M(1), 7][1])\n}\n"
            + "public R = L0.B0\n0\n}\n";
        AssertEveryModeAgrees(program + "0\n");
        var root = Root(program + "0\n");
        AssertRequires(Member(root, "F", "L0", "B0"));
        AssertRequires(Member(root, "F", "L1", "B1"));
        AssertRequires(Member(root, "F", "R"));
        AssertRefusedBeforeRunning(program + "F.R\n", "G", 1, 21);
    }

    // ── Costs ───────────────────────────────────────────────────────────────

    /// <summary>
    /// An all-to-all component of <paramref name="libraries"/> libraries, each <c>L{i}</c> opening the others and reading
    /// each one's member, with an unrelated off-chain read <c>OffK.M</c> declared before it (<c>first</c>), after it
    /// (<c>last</c>) or absent (<c>none</c>).
    /// </summary>
    internal static string ComponentWithUnrelatedOffChainRead(int libraries, string offChain)
    {
        const string off = "OffF(y) = {\npublic G = y + 1\n0\n}\nOffK = { public M(z) = OffF.G + z }\n";
        var source = new StringBuilder(offChain == "first" ? off : "");
        for (var i = 0; i < libraries; i++)
        {
            var others = Enumerable.Range(0, libraries).Where(j => j != i).ToArray();
            source.Append($"L{i} = {{\n  open {string.Join(", ", others.Select(j => $"L{j}"))}\n");
            source.Append($"  public F{i}(n) = if(n < 1, 0, {string.Join(" + ", others.Select(j => $"F{j}(n - 1)"))})\n}}\n");
        }
        if (offChain == "last") source.Append(off);
        return source.Append("L0.F0(2)\n").ToString();
    }

    /// <summary>
    /// AN UNRELATED OFF-CHAIN READ NO LONGER DISABLES COMPONENT EQUATIONS. Before the decision, once any settlement of a
    /// resolution had looked up an owner off its site's chain, no component equations were solved for the rest of it: the
    /// read declared before an all-to-all component took the component from 184 / 692 / 1,520 frames (4 / 8 / 12
    /// libraries) to 831 / 29,091 / 229,287. It now costs the two frames it costs when declared after the component, and
    /// the component is completed by its equations in both orders. The metadata of the libraries is the same in all three
    /// programs. (Since 2026-12-10 the component itself takes 180 / 680 / 1,500 frames, 4 / 12 / 20 fewer: the writes
    /// of one reference share one settlement key.) The off-chain read <c>OffF.G</c> is written in <c>OffK</c>, outside
    /// <c>OffF</c>: a read that can never pass, refused before the program runs since the owner decision of 2026-12-09
    /// (Option B), where the program ran to <c>0</c>; the exposure resolution is the same either way.
    /// </summary>
    [Theory]
    [InlineData(4, 180, 182, 6)]
    [InlineData(8, 680, 682, 14)]
    [InlineData(12, 1_500, 1_502, 22)]
    public void AnUnrelatedOffChainRead_CostsItsOwnFrames_WhereverItIsDeclared(int libraries, long none, long withRead, long completions)
    {
        var plain = Parse(ComponentWithUnrelatedOffChainRead(libraries, "none"));
        var before = Parse(ComponentWithUnrelatedOffChainRead(libraries, "first"));
        var after = Parse(ComponentWithUnrelatedOffChainRead(libraries, "last"));
        Assert.Equal(none, plain.Observations.RequiredAncestorSettlementFrames);
        Assert.Equal(withRead, before.Observations.RequiredAncestorSettlementFrames);
        Assert.Equal(withRead, after.Observations.RequiredAncestorSettlementFrames);
        Assert.Equal(completions, plain.Observations.SettlementComponentCompletions);
        Assert.Equal(completions, before.Observations.SettlementComponentCompletions);
        Assert.Equal(completions, after.Observations.SettlementComponentCompletions);

        static string Libraries(string metadata)
            => string.Concat(metadata.Split('\n').Where(line => line.StartsWith(".L", StringComparison.Ordinal)).Select(line => line + "\n"));
        Assert.Equal(Libraries(plain.Metadata), Libraries(before.Metadata));
        Assert.Equal(Libraries(plain.Metadata), Libraries(after.Metadata));
        AssertRefusedBeforeRunning(ComponentWithUnrelatedOffChainRead(libraries, "first"), "G", 5, 24);
    }

    /// <summary>The branching chain over <paramref name="terminal"/>: <c>P{i}.A</c> reads <c>P{i-1}.A</c> and <c>P{i-2}.A</c>.</summary>
    internal static string Branching(int links, string terminal)
    {
        var source = new StringBuilder(terminal == "F.G + x" ? "F(y) = {\npublic G = y + 1\n0\n}\n" : "");
        source.Append($"P0 = {{ public A(x) = {terminal} }}\nP1 = {{ public A(x) = P0.A(1) + 1 }}\n");
        for (var i = 2; i <= links; i++) source.Append($"P{i} = {{ public A(x) = P{i - 1}.A(1) + P{i - 2}.A(1) }}\n");
        return source.Append("0\n").ToString();
    }

    /// <summary>
    /// THE BRANCHING CHAIN OVER THE OFF-CHAIN TERMINAL IS LINEAR. <c>P0.A</c> reads <c>F.G</c>, whose owner is on no level
    /// of any link's chain. Before the decision every settlement that reached it answered its exact key only, and the
    /// chain grew by about 1.6 per link — 600 / 4,354 / 30,178 / 207,272 frames at 8 / 12 / 16 / 20 links, and a 1 KB
    /// program of 24 links was refused by the default work bound after 896,654 frames. Every settlement now records
    /// <c>F</c> as absent and answers every site whose chain lacks it: 8N − 4 frames, eight more than the same chain over
    /// <c>x + 1</c> (8N − 12), and the 24-link program is admitted under the default bound with every production charge.
    /// Every link is exported in both.
    /// </summary>
    [Theory]
    [InlineData(8)]
    [InlineData(12)]
    [InlineData(16)]
    [InlineData(20)]
    [InlineData(24)]
    [InlineData(64)]
    public void TheBranchingOffChainTerminal_IsLinear_LikeItsOnChainControl(int links)
    {
        var off = Branching(links, "F.G + x");
        var on = Branching(links, "x + 1");
        var offChain = Parse(off).Observations;
        Assert.Equal(8L * links - 4, offChain.RequiredAncestorSettlementFrames);
        Assert.Equal(8L * links - 12, Parse(on).Observations.RequiredAncestorSettlementFrames);
        Assert.Equal(0, offChain.SettlementAbsenceOverflows);
        // The unshared settlement walks every path: it is the oracle while it fits the work bound.
        if (links <= 16)
            AssertEveryModeAgrees(off);
        foreach (var source in new[] { off, on })
        {
            var root = Root(source);
            for (var i = 0; i <= links; i++)
                AssertRequires(Member(root, $"P{i}", "A"));
        }
    }
}
