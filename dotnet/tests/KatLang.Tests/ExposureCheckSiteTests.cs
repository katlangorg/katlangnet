using System.Text;
using Xunit.Abstractions;

namespace KatLang.Tests;

using Mode = PropertyExposureResolver.SettlementShareMode;

/// <summary>
/// THE CHECK SITE OF A NAVIGATED MEMBER AND THE ABSENCE RECORD (owner decision of 2026-11-29, option C of
/// <c>docs/design/offchain-exposure-owner-decision-brief-2026-11.md</c>; <c>evaluator-and-hosting.md</c>, sections of the
/// same names; RES-08, "a check that can never pass"). The C# computation of the classification that Lean's exposure
/// judgment specifies (Q-59: <see cref="ExposureJudgmentTests"/>).
/// <list type="bullet">
/// <item>THE RULE, route by route: a member a reader selects — by a written path, as a later member of one, as the receiver
/// whose VALUE a lexical fallback demands, or as a name an <c>open</c> provides — has its body's written paths checked
/// where that body's scope and the reader's chain meet. A requirement whose owner that shared part does not hold is no
/// requirement of the reader; one it holds keeps its declaration identity and capture depth.</item>
/// <item>REUSE NEVER CHANGES A CLASSIFICATION: production, the exact-bound-owner share and the unshared settlement publish
/// the same metadata (<see cref="OffChainExposureDecisionTests.AssertEveryModeAgrees"/>), under every declaration order, with
/// each reuse path (component equations, partial component results, kept path parts, seed parts, live settlements, the
/// shared open walks) switched off in turn, at the absence record's limit and one past it, on the archived fuzz inputs
/// that told the candidate rules apart, and after a cancellation inside the new lookups.</item>
/// </list>
/// The witnesses of the decision itself are in <see cref="OffChainExposureDecisionTests"/>, the share's own rules in
/// <see cref="ExposureSettlementFootprintTests"/>, and the charges in <see cref="ExposureSettlementFrameChargeTests"/>.
/// </summary>
public sealed class ExposureCheckSiteTests(ITestOutputHelper output)
{
    // The front end accepts the source or refuses only its never-passing reads (owner decision of 2026-12-09, Option B), a
    // pass that changes no metadata: the classifications below are those of the published tree either way.
    private static Algorithm.User Root(string source) => SourceProvenance.ParseAllowingNeverPassingReads(source).Root;

    private static Property Member(Algorithm root, params string[] path) => ExposureOpenChainComplexityTests.Member(root, path);

    private static void AssertRequires(Property property, params (string Name, int Depth)[] requirements)
        => ExposureOpenChainComplexityTests.AssertRequires(property, requirements);

    private static T With<T>(AsyncLocal<bool> seam, Func<T> work)
    {
        var previous = seam.Value;
        seam.Value = true;
        try { return work(); }
        finally { seam.Value = previous; }
    }

    private static T InMode<T>(Mode mode, Func<T> work)
    {
        var previous = PropertyExposureResolver.SettlementShareModeForTesting.Value;
        PropertyExposureResolver.SettlementShareModeForTesting.Value = mode;
        try { return work(); }
        finally { PropertyExposureResolver.SettlementShareModeForTesting.Value = previous; }
    }

    // ── 1. The rule, route by route ─────────────────────────────────────────────────────────────────

    /// <summary>
    /// The reader <c>H(k)</c> inside <c>F(y)</c>, and one member <c>R</c> outside <c>F</c> whose body reads <c>F.A</c>
    /// behind a branch that never runs. <paramref name="route"/> is how <c>H</c> reaches <c>R</c>.
    /// </summary>
    private static string NeverPassing(string route, string row) => route switch
    {
        "path" => "F(y) = {\nA = y + 1\npublic H(k) = Box.R + k\nH(1)\n}\nBox = { public R = if(false, F.A, 0) }\n" + row + "\n",
        "deep-path" => "F(y) = {\nA = y + 1\npublic H(k) = Box.Sub.R + k\nH(1)\n}\nBox = { public Sub = { public R = if(false, F.A, 0) } }\n" + row + "\n",
        // T reads its sibling R: level expansion unites R's seed into T's, and both are declared in Box.
        "sibling" => "F(y) = {\nA = y + 1\npublic H(k) = Box.T + k\nH(1)\n}\nBox = {\nR = if(false, F.A, 0)\npublic T = R\n}\n" + row + "\n",
        "two-hops" => "F(y) = {\nA = y + 1\npublic H(k) = Box.T + k\nH(1)\n}\nBox = {\npublic R = if(false, F.A, 0)\npublic T = Box.R\n}\n" + row + "\n",
        // Inc is no member of R: the lexical fallback Inc(Box.R) demands R's VALUE (the later-member fallback).
        "receiver-value" => "Inc(a) = a + 1\nF(y) = {\nA = y + 1\npublic H(k) = Box.R.Inc + k\nH(1)\n}\nBox = { public R = if(false, F.A, 0) }\n" + row + "\n",
        "opened-name" => "F(y) = {\nopen Box\nA = y + 1\npublic H(k) = R + k\nH(1)\n}\nBox = { public R = if(false, F.A, 0) }\n" + row + "\n",
        "opened-step" => "F(y) = {\nopen Box.Sub\nA = y + 1\npublic H(k) = R + k\nH(1)\n}\nBox = { public Sub = { public R = if(false, F.A, 0) } }\n" + row + "\n",
        "opened-then-path" => "F(y) = {\nopen Box\nA = y + 1\npublic H(k) = Sub.R + k\nH(1)\n}\nBox = { public Sub = { public R = if(false, F.A, 0) } }\n" + row + "\n",
        _ => throw new ArgumentOutOfRangeException(nameof(route)),
    };

    /// <summary>
    /// A CHECK THAT CAN NEVER PASS IS NO REQUIREMENT OF THE READER, ON EVERY ROUTE TO THE MEMBER (RES-08: the requirement
    /// counts whether it is reached "via a structural path, via an opened name, or via a dot fallback that may be
    /// selected, unless its check can never pass where it is made"). <c>R</c>'s read of <c>F.A</c> is checked in
    /// <c>R</c>'s scope, where <c>F</c> is no static ancestor, so <c>H</c> requires nothing, in every share mode. Before
    /// the decision every one of these readers was published local-only on <c>y</c> and the outer call was refused at
    /// <c>H</c>. Since the owner decision of 2026-12-09 (Option B, THE NEVER-PASSING READ) that read is itself a program
    /// error: every program here is refused before it runs, at <c>F.A</c> (<paramref name="line"/>,
    /// <paramref name="column"/>), whatever its row; from 2026-11-29 until then <c>F.H(1)</c> and <c>F(5)</c> gave
    /// <c>1</c> (<c>2</c> through <c>receiver-value</c>). The classification is unchanged.
    /// </summary>
    [Theory]
    [InlineData("path", 6, 30)]
    [InlineData("deep-path", 6, 45)]
    [InlineData("sibling", 7, 15)]
    [InlineData("two-hops", 7, 22)]
    [InlineData("receiver-value", 7, 30)]
    [InlineData("opened-name", 7, 30)]
    [InlineData("opened-step", 7, 45)]
    [InlineData("opened-then-path", 7, 45)]
    public void ACheckThatCanNeverPass_IsNoRequirement_OnEveryRouteToTheMember(string route, int line, int column)
    {
        OffChainExposureDecisionTests.AssertEveryModeAgrees(NeverPassing(route, "0"));
        var root = Root(NeverPassing(route, "0"));
        AssertRequires(Member(root, "F", "A"), ("y", 0));
        AssertRequires(Member(root, "F", "H"));
        foreach (var row in new[] { "0", "F.H(1)", "F(5)" })
            OffChainExposureDecisionTests.AssertRefusedBeforeRunning(NeverPassing(route, row), "A", line, column);
    }

    /// <summary>
    /// THE CHECK IS NOT WEAKENED. The same members with the branch that reads <c>F.A</c> taken: the front end still
    /// charges the reader nothing, and the read is refused at <c>A</c> inside <c>R</c>, from every reader — also from
    /// inside <c>F</c>'s own activation, which is not on <c>R</c>'s chain. Until the owner decision of 2026-12-09
    /// (Option B) the front end accepted these programs and the evaluator refused the demanded read where it made it;
    /// the same read is now refused before the program runs, at its written path.
    /// </summary>
    [Theory]
    [InlineData("path", 6, 29)]
    [InlineData("receiver-value", 7, 29)]
    [InlineData("opened-name", 7, 29)]
    public void ADemandedImpossibleAccess_StillFailsAtTheInnerMember(string route, int line, int column)
    {
        static string Demanded(string route, string row) => NeverPassing(route, row).Replace("if(false, F.A, 0)", "if(true, F.A, 0)");
        OffChainExposureDecisionTests.AssertEveryModeAgrees(Demanded(route, "0"));
        AssertRequires(Member(Root(Demanded(route, "0")), "F", "H"));
        foreach (var row in new[] { "F.H(1)", "F(5)", "Box.R" })
            OffChainExposureDecisionTests.AssertRefusedBeforeRunning(Demanded(route, row), "A", line, column);
    }

    /// <summary>
    /// GENUINE REQUIREMENTS KEEP THEIR OWNERS AND CAPTURE DEPTHS. Where the owner IS on the part of the reader's chain the
    /// member's declaring scope shares, the check can pass and the requirement stands, at the depth of the reader:
    /// a member of the reader's own owner read through a path (depth 0, and 1 from a nested block), a member whose own
    /// requirement names a common ancestor (through a path and through an <c>open</c>), an inline block written in the
    /// reader (its scope is inside the owner), and a library member that reads the owner's member from inside the owner.
    /// A same-named parameter of another owner never qualifies.
    /// </summary>
    [Fact]
    public void AReachableRequirement_KeepsItsOwnerAndDepth()
    {
        const string own = "F(x) = {\npublic G = x + 1\npublic H(k) = F.G + k\nInner = {\npublic D = F.G\n}\nH(1) + Inner.D\n}\n";
        OffChainExposureDecisionTests.AssertEveryModeAgrees(own + "F(5)\n");
        var root = Root(own + "F(5)\n");
        AssertRequires(Member(root, "F", "G"), ("x", 0));
        AssertRequires(Member(root, "F", "H"), ("x", 0));
        AssertRequires(Member(root, "F", "Inner", "D"), ("x", 1));
        Assert.Equal("13", OffChainExposureDecisionTests.Value(own + "F(5)\n"));
        OffChainExposureDecisionTests.AssertRefusedBeforeRunning(own + "F.H(1)\n", "H", 9, 1);

        const string common = "Q(q) = {\nLib = { public V = q + 1 }\nReader(r) = {\npublic W = Lib.V + r\nW\n}\n"
            + "Opener = {\nopen Lib\npublic U = V + 1\nU\n}\nReader(1) + Opener\n}\n";
        OffChainExposureDecisionTests.AssertEveryModeAgrees(common + "Q(5)\n");
        root = Root(common + "Q(5)\n");
        AssertRequires(Member(root, "Q", "Lib", "V"), ("q", 1));
        AssertRequires(Member(root, "Q", "Reader", "W"), ("q", 1), ("r", 0));
        AssertRequires(Member(root, "Q", "Opener", "U"), ("q", 1));
        Assert.Equal("14", OffChainExposureDecisionTests.Value(common + "Q(5)\n"));

        // The block is written in H, inside F: F is a static ancestor of the check, which can pass.
        const string block = "F(y) = {\nA = y + 1\npublic H(k) = { public R = F.A }.R + k\nH(1)\n}\n";
        OffChainExposureDecisionTests.AssertEveryModeAgrees(block + "F(5)\n");
        AssertRequires(Member(Root(block + "F(5)\n"), "F", "H"), ("y", 0));
        Assert.Equal("7", OffChainExposureDecisionTests.Value(block + "F(5)\n"));
        OffChainExposureDecisionTests.AssertRefusedBeforeRunning(block + "F.H(1)\n", "H", 6, 1);

        // Lib is declared in F: its member's read of F.A is checked on a chain that holds F.
        const string inside = "F(y) = {\nA = y + 1\nLib = { public R = F.A }\npublic H(k) = Lib.R + k\nH(1)\n}\n";
        OffChainExposureDecisionTests.AssertEveryModeAgrees(inside + "F(5)\n");
        root = Root(inside + "F(5)\n");
        AssertRequires(Member(root, "F", "Lib", "R"), ("y", 1));
        AssertRequires(Member(root, "F", "H"), ("y", 0));
        Assert.Equal("7", OffChainExposureDecisionTests.Value(inside + "F(5)\n"));

        // K's x is K's own: F's x, off K's chain, is never charged to it. The read of F.G in K.H can never pass, so since
        // the owner decision of 2026-12-09 (Option B) the program is refused before it runs (it gave 6, nothing demanding
        // F.G); the classification is unchanged.
        const string sameName = "F(x) = {\npublic G = x + 1\n0\n}\nK(x) = {\npublic H(k) = [F.G, x + k][1]\nH(1)\n}\n";
        OffChainExposureDecisionTests.AssertEveryModeAgrees(sameName + "K(5)\n");
        AssertRequires(Member(Root(sameName + "K(5)\n"), "K", "H"), ("x", 0));
        OffChainExposureDecisionTests.AssertRefusedBeforeRunning(sameName + "K(5)\n", "G", 6, 16);
    }

    /// <summary>
    /// THE OTHER CHECK SITES ARE UNCHANGED (owner decision Q2, 2026-11-14). An open target's walk is checked from the
    /// consulted level: a step of the target that requires that level's owner charges every reader that consults the
    /// level's opens. A transparent reference's value crossing is checked in the reference's own scope: a reference
    /// declared inside the owner charges the owner's parameter, and one declared outside it charges nothing.
    /// </summary>
    [Fact]
    public void TheConsultedLevelAndTheReferenceScope_StillCheckWhatTheyChecked()
    {
        // The step Sub of the open target needs F's y, and F is the consulted level: C's reader requires it.
        const string walk = "F(y) = {\nopen Lib.Sub\nLib = {\npublic Sub = {\npublic C = 1\ny\n}\n}\npublic H(k) = C + k\nH(1)\n}\n";
        OffChainExposureDecisionTests.AssertEveryModeAgrees(walk + "F(5)\n");
        var root = Root(walk + "F(5)\n");
        AssertRequires(Member(root, "F", "Lib", "Sub"), ("y", 1));
        AssertRequires(Member(root, "F", "H"), ("y", 0));
        Assert.Equal("2", OffChainExposureDecisionTests.Value(walk + "F(5)\n"));
        OffChainExposureDecisionTests.AssertRefusedBeforeRunning(walk + "F.H(1)\n", "H", 12, 1);

        // B = F.Lib is a transparent reference declared in F: crossing it as a receiver selects Lib in F's scope.
        const string crossing = "F(y) = {\nLib = {\npublic Sub = {\npublic Q = 1\ny\n}\n}\nB = F.Lib\npublic H(k) = B.Sub.Q + k\nH(1)\n}\n";
        OffChainExposureDecisionTests.AssertEveryModeAgrees(crossing + "F(5)\n");
        root = Root(crossing + "F(5)\n");
        AssertRequires(Member(root, "F", "Lib", "Sub"), ("y", 1));
        AssertRequires(Member(root, "F", "H"), ("y", 0));
        Assert.Equal("2", OffChainExposureDecisionTests.Value(crossing + "F(5)\n"));
    }

    // ── 2. Declaration order ────────────────────────────────────────────────────────────────────────

    private static IEnumerable<string[]> Permutations(string[] items)
    {
        if (items.Length <= 1)
        {
            yield return items;
            yield break;
        }

        for (var i = 0; i < items.Length; i++)
            foreach (var rest in Permutations([.. items[..i], .. items[(i + 1)..]]))
                yield return [items[i], .. rest];
    }

    /// <summary>
    /// DECLARATION ORDER DECIDES NOTHING. Every order of the root declarations of the decision's witnesses publishes the
    /// same requirements for the same members, in every share mode, and the same run outcome. (Before the decision the
    /// order of SETTLEMENTS decided what the exact-key share handed out; the structure fixed that order, but an added
    /// declaration could change it: witness B.)
    /// </summary>
    [Theory]
    [InlineData("witness-a")]
    [InlineData("witness-b")]
    [InlineData("library")]
    [InlineData("two-readers")]
    public void EveryDeclarationOrder_PublishesTheSameRequirements(string program)
    {
        var (declarations, row, members) = program switch
        {
            "witness-a" => (new[] { "F(y) = {\nA = y + 1\npublic H(k) = Box.R + k\nH(1)\n}\n", "Box = { public R = if(false, F.A, 0) }\n" },
                "F.H(1)", new[] { "F.A", "F.H", "Box.R" }),
            "witness-b" => (new[] { "F(x) = {\npublic G = x + 1\npublic W = F.G\npublic X = [W, 7][1]\nX\n}\n", "R = F.W\n", "S = [F.W, 1][1]\n" },
                "F.X", new[] { "F.G", "F.W", "F.X", "R", "S" }),
            "library" => (new[] { "K = { public M(z) = F.G + z }\n", "F(x) = {\npublic G = x + 1\npublic H(y) = K.M(1) + y\npublic I = K.M(1)\n0\n}\n", "Z = { W = { public V = [K.M(1), 2][1] } }\n" },
                "Z.W.V", new[] { "K.M", "F.G", "F.H", "F.I", "Z.W.V" }),
            // Two readers of one member, one inside the owner and one outside it, in both orders, with an unrelated reader.
            "two-readers" => (new[] { "F(x) = {\npublic G = x + 1\npublic W = F.G\nIn = F.W\nIn\n}\n", "Out(w) = {\nY = [F.W, w][1]\nY\n}\n", "Other = { public T = [F.W, 3][1] }\n" },
                "Out(4) + Other.T", new[] { "F.W", "F.In", "Out.Y", "Other.T" }),
            _ => throw new ArgumentOutOfRangeException(nameof(program)),
        };

        string? expected = null;
        string? outcome = null;
        var orders = 0;
        foreach (var order in Permutations(declarations))
        {
            orders++;
            var source = string.Concat(order) + row + "\n";
            OffChainExposureDecisionTests.AssertEveryModeAgrees(source);
            var root = Root(source);
            var requirements = string.Join("; ", members.Select(member =>
            {
                var property = Member(root, member.Split('.'));
                return $"{member}: {property.Exposure} [{string.Join(",", (property.CaptureRequirements ?? []).Select(capture => $"{capture.Name}@{capture.OwnerDepth}"))}]";
            }));
            var result = KatLangEngine.Run(source);
            var ran = result switch
            {
                RunResult.Success success => success.ToDisplayString(),
                // A never-passing read is refused before the program runs (owner decision of 2026-12-09, Option B).
                RunResult.ParseFailure refused => "refused before running: " + string.Join(",", refused.Errors.Select(error => error.Code.ToString())),
                _ => string.Join(",", Assert.IsType<RunResult.EvalFailure>(result).Errors.Select(error => error.Code.ToString())),
            };
            expected ??= requirements;
            outcome ??= ran;
            Assert.Equal(expected, requirements);
            Assert.Equal(outcome, ran);
        }

        output.WriteLine($"{program}: {orders} orders; {expected}; run {outcome}");
        Assert.True(orders >= 2);
    }

    // ── 3. The absence record at its limit and one past it ──────────────────────────────────────────

    /// <summary>
    /// <c>F.W</c> reads <c>F.G</c> and one member of each of <paramref name="owners"/> parameterized namespaces, read
    /// without their activations. From the root (<c>Detached</c>, and <c>Again</c> in a root block, whose own reference
    /// differs and whose check site for <c>W</c> is the root too) its settlement finds <c>F</c> and every one of those
    /// owners absent: <paramref name="owners"/> + 1 entries. From inside <c>F</c> (<c>In</c>) <c>F</c> is on the chain.
    /// </summary>
    private static string ManyAbsentOwners(int owners)
    {
        var source = new StringBuilder();
        for (var i = 1; i <= owners; i++)
            source.Append($"P{i}(p) = {{\npublic V = p\n0\n}}\n");
        source.Append("F(x) = {\npublic G = x + 1\npublic W = [F.G");
        for (var i = 1; i <= owners; i++)
            source.Append($", P{i}.V");
        source.Append("][0]\nIn = F.W\nIn\n}\nDetached = [F.W, 1][1]\nBlock = { public Again = [F.W, 2][1] }\n0\n");
        return source.ToString();
    }

    /// <summary>
    /// AT THE LIMIT THE RECORD IS COMPLETE; ONE PAST IT, IT IS UNAVAILABLE, NEVER TRUNCATED. With 15 foreign owners the
    /// detached settlement of <c>F.W</c> names sixteen absent owners, <see cref="PropertyExposureResolver.SettlementShare.MaxFootprint"/>:
    /// the record is complete, and the reader inside <c>F</c> is refused the kept answer because the record names
    /// <c>F</c>. With 16 the record would hold seventeen: it is unavailable, the settlement answers the root site it was
    /// computed from (the second detached reader takes it) and no other, and the reader inside <c>F</c> is refused
    /// because it asks from another site. Either way that reader computes its own answer, <c>x@0</c>, and every share
    /// mode publishes the unshared settlement's metadata. A truncated record that dropped <c>F</c> would export
    /// <c>W</c> and <c>In</c>.
    /// </summary>
    [Theory]
    [InlineData(14, false)]
    [InlineData(15, false)]
    [InlineData(16, true)]
    [InlineData(17, true)]
    public void TheAbsenceRecord_IsCompleteAtItsLimit_AndUnavailableBeyondIt(int owners, bool unavailable)
    {
        var source = ManyAbsentOwners(owners);
        OffChainExposureDecisionTests.AssertEveryModeAgrees(source);
        var root = Root(source);
        AssertRequires(Member(root, "F", "W"), ("x", 0));
        AssertRequires(Member(root, "F", "In"), ("x", 0));
        AssertRequires(Member(root, "Detached"));
        AssertRequires(Member(root, "Block", "Again"));

        var observations = OffChainExposureDecisionTests.Parse(source).Observations;
        Assert.Equal(unavailable, observations.SettlementAbsenceOverflows > 0);
        // The reader inside F met the kept detached answer and was refused it, with a complete record and without one.
        Assert.True(observations.SettlementAbsenceRefusals > 0);
        // The second detached reader took the first one's settlement of W's seed from the same site: its frames do not
        // grow with the owners that settlement walked (a second walk would add at least one frame per owner).
        var once = OffChainExposureDecisionTests.Parse(source.Replace("Block = { public Again = [F.W, 2][1] }\n", "")).Observations;
        Assert.InRange(observations.RequiredAncestorSettlementFrames - once.RequiredAncestorSettlementFrames, 1, 6);
        output.WriteLine($"{owners} foreign owners: frames {observations.RequiredAncestorSettlementFrames} ({once.RequiredAncestorSettlementFrames} with one detached reader), "
            + $"absence tests {observations.SettlementAbsenceTests}, refusals {observations.SettlementAbsenceRefusals}, overflows {observations.SettlementAbsenceOverflows}, "
            + $"retained weight {observations.SettlementShareRetainedWeight}");
    }

    // ── 4. Each reuse path on its own ───────────────────────────────────────────────────────────────

    /// <summary>Programs in which a settlement finds an owner absent and each reuse path then has work to do.</summary>
    private static string Reused(string shape) => shape switch
    {
        "chain" => ExposureResidualReuseTests.OffChainTerminalChain(24),
        "branching" => OffChainExposureDecisionTests.Branching(12, "F.G + x"),
        "component-after-read" => OffChainExposureDecisionTests.ComponentWithUnrelatedOffChainRead(4, "first"),
        // A component inside F whose members read the off-chain K.M: its equations hold an absence record.
        "component-with-read" => "K = { public M(z) = F.G + z }\nF(x) = {\npublic G = x + 1\n"
            + "L0 = {\nopen L1\npublic B0 = if(1 < 0, B1, [K.M(1), 7][1])\n}\n"
            + "L1 = {\nopen L0\npublic B1 = if(1 < 0, B0, [K.M(1), 7][1])\n}\npublic R = L0.B0\n0\n}\n0\n",
        // Mutually reading members of one library, read from inside and outside their owner: partial component results.
        "cycle-through-owner" => "F(x) = {\npublic G = x + 1\nLib = {\npublic A(n) = if(n < 1, F.G, Lib.B(n - 1))\npublic B(n) = if(n < 1, 0, Lib.A(n - 1) + Lib.C(n - 1))\n"
            + "public C(n) = if(n < 1, 1, Lib.B(n - 1) + Lib.A(n - 1))\n}\npublic In = Lib.A(2)\nIn\n}\nOut = [F.Lib.A(2), 1][1]\nOut2 = [F.Lib.C(2), 2][1]\n0\n",
        // Rows that read chained library members holding paths, detached from the owner of the parts' requirements.
        "path-parts" => PathParts(12),
        "witness-b" => "F(x) = {\npublic G = x + 1\npublic W = F.G\npublic X = [W, 7][1]\nX\n}\nR = F.W\n0\n",
        _ => throw new ArgumentOutOfRangeException(nameof(shape)),
    };

    // Lib's members hold their predecessors and one path each into Q, whose members read G of F(g), read here without F.
    private static string PathParts(int members)
    {
        var source = new StringBuilder("F(g) = {\npublic G = g + 1\n0\n}\nO(y) = {\nQ = {\n");
        for (var i = 1; i <= members; i++)
            source.Append($"public X{i} = [F.G, y + {i}][1]\n");
        source.Append("}\nLib = {\npublic P1 = Q.X1\n");
        for (var i = 2; i <= members; i++)
            source.Append($"public P{i} = P{i - 1} + Q.X{i}\n");
        source.Append("}\n");
        for (var i = 1; i <= members; i++)
            source.Append($"R{i} = Lib.P{i}\n");
        return source.Append($"R{members}\n}}\nO(1)\n").ToString();
    }

    /// <summary>
    /// EACH REUSE PATH, SWITCHED OFF ON ITS OWN, PUBLISHES WHAT PRODUCTION PUBLISHES. The two resolution-wide gates the
    /// decision retired (<c>SettlementShare.SawOffChainLookup</c>: no component equations and no path parts once any
    /// settlement had looked up an owner off its chain) were replaced by the absence record on each kept settlement. Here
    /// each mechanism that keeps a settlement is switched off in turn, on programs where settlements find owners absent:
    /// the metadata and diagnostics are production's, which are the unshared settlement's. The counters show that
    /// production really took each path after such a lookup.
    /// </summary>
    [Theory]
    [InlineData("chain")]
    [InlineData("branching")]
    [InlineData("component-after-read")]
    [InlineData("component-with-read")]
    [InlineData("cycle-through-owner")]
    [InlineData("path-parts")]
    [InlineData("witness-b")]
    public void EveryReusePath_SwitchedOffInTurn_PublishesTheSameMetadata(string shape)
    {
        var source = Reused(shape);
        var expected = OffChainExposureDecisionTests.AssertEveryModeAgrees(source);
        var production = OffChainExposureDecisionTests.Parse(source).Observations;
        static string Diagnostics(ParseResult parsed) => string.Join("\n", parsed.Diagnostics.Select(diagnostic => $"{diagnostic.Code}@{diagnostic.Span}: {diagnostic.Message}"));
        var productionDiagnostics = Diagnostics(Parser.Parse(source));
        Assert.True(production.SettlementAbsenceTests > 0 || shape == "component-after-read");
        foreach (var (name, seam) in new (string, AsyncLocal<bool>)[]
        {
            ("components per path", PropertyExposureResolver.ComponentSettlementsPerPathForTesting),
            ("path parts folded", PropertyExposureResolver.PathPartsFoldedForTesting),
            ("seed parts folded", PropertyExposureResolver.SeedPartsFoldedForTesting),
            ("live settlements per run", PropertyExposureResolver.LiveSettlementsPerRunForTesting),
            ("open walks per reader", PropertyExposureResolver.OpenWalksPerReaderForTesting),
            ("reference keys by content", PropertyExposureResolver.ReferenceKeysByContentForTesting),
            ("twin writes cut at once", PropertyExposureResolver.TwinWritesCutAtOnceForTesting),
            ("second writes nested", PropertyExposureResolver.SecondWritesNestedForTesting),
            ("site settlements per run", PropertyExposureResolver.SiteSettlementsPerRunForTesting),
            ("component terms per vertex", PropertyExposureResolver.ComponentTermsPerVertexForTesting),
        })
        {
            var observations = new FrontEndTraversalObservations();
            var parsed = With(seam, () => Parser.ParseObserved(source, options: null, observations));
            // Production's diagnostics: none, or the never-passing reads (owner decision of 2026-12-09, Option B).
            Assert.Equal(productionDiagnostics, Diagnostics(parsed));
            Assert.True(expected == ExposureSettlementFrameChargeTests.Metadata(parsed.Root), $"{shape}, {name}: the metadata differs from production's");
            output.WriteLine($"{shape}, {name}: frames {observations.RequiredAncestorSettlementFrames} (production {production.RequiredAncestorSettlementFrames})");
        }

        if (shape == "component-after-read")
        {
            // The per-path walk as it was until 2026-12-10, every write of a reference a settlement key of its own, does
            // not fit the work bound here: a resource refusal, no completed metadata to compare. Under one key per
            // resolution (QUALIFIED ROUTES) it fits, and is compared above like every other.
            var former = ExposureQualifiedRouteTests.FormerWalk(() => With(PropertyExposureResolver.ComponentSettlementsPerPathForTesting,
                () => Parser.ParseObserved(source, options: null, new FrontEndTraversalObservations())));
            Assert.Contains(former.Diagnostics, diagnostic => diagnostic.Code == DiagnosticCode.StaticStructureLimitExceeded);
        }

        switch (shape)
        {
            case "component-after-read" or "component-with-read":
                Assert.True(production.SettlementComponentCompletions > 0);
                break;
            case "cycle-through-owner":
                Assert.True(production.SettlementComponentReuses + production.SettlementComponentCompletions > 0);
                break;
            case "path-parts":
                Assert.True(production.SettlementPathPartSeeds > 0);
                Assert.True(production.SettlementPathPartsKept > 0);
                Assert.True(production.SettlementPathPartReuses > 0);
                break;
            case "chain" or "branching":
                Assert.True(production.SettlementShareCandidateHits > 0);
                Assert.Equal(0, production.SettlementAbsenceRefusals);
                break;
            case "witness-b":
                Assert.True(production.SettlementAbsenceRefusals > 0);
                break;
        }
    }

    /// <summary>
    /// A KEPT PATH PART NAMES ITS SITE. The part settlements of the rows find <c>F</c> absent; they are kept under their
    /// exact site and reused by the next row, with the metadata of the folded walk and in fewer frames. (Until the
    /// absence record, a part settlement that had looked up an owner off its chain was not kept, and the first such
    /// lookup of a resolution turned the route off.)
    /// </summary>
    [Fact]
    public void PathPartsThatFoundAnOwnerAbsent_AreKeptForTheirSite_AndReused()
    {
        var source = PathParts(24);
        var (metadata, production) = OffChainExposureDecisionTests.Parse(source);
        var folded = With(PropertyExposureResolver.PathPartsFoldedForTesting, () => OffChainExposureDecisionTests.Parse(source));
        Assert.Equal(folded.Metadata, metadata);
        Assert.True(production.SettlementPathPartsKept > 0);
        Assert.True(production.SettlementPathPartReuses > 0);
        Assert.True(production.RequiredAncestorSettlementFrames < folded.Observations.RequiredAncestorSettlementFrames);
        // Every row requires the owner it is declared in, and nothing of F.
        var root = Root(source);
        for (var i = 1; i <= 24; i++)
            AssertRequires(Member(root, "O", $"R{i}"), ("y", 0));
    }

    // ── 5. Cancellation inside the new lookups, and a fresh retry ───────────────────────────────────

    /// <summary>
    /// CANCELLATION INSIDE A CHECK-SITE LOOKUP OR AN ABSENCE TEST SURFACES WITH ITS TOKEN, AND A FRESH PARSE IS UNAFFECTED.
    /// The token is cancelled at the first, a middle and the last checkpoint of each new kind, that is after the walk has
    /// entered the lookup or the test; the parse throws the original token's cancellation there, nothing further is
    /// counted, and a new parse of the same source does the same work and publishes the same metadata as an uninterrupted
    /// one (the share, its check sites and every kept settlement belong to one resolution).
    /// </summary>
    [Theory]
    [InlineData(FrontEndCheckpoint.CheckSite, "witness-b")]
    [InlineData(FrontEndCheckpoint.CheckSite, "chain")]
    [InlineData(FrontEndCheckpoint.AbsenceTest, "witness-b")]
    [InlineData(FrontEndCheckpoint.AbsenceTest, "many-owners")]
    public void Cancellation_InsideTheNewLookups_DeliversItsToken_AndAFreshParseIsUnaffected(FrontEndCheckpoint which, string shape)
    {
        var kind = which == FrontEndCheckpoint.CheckSite
            ? FrontEndCancellationCheckpoint.ExposureCheckSite
            : FrontEndCancellationCheckpoint.ExposureAbsenceTest;
        var source = shape == "many-owners" ? ManyAbsentOwners(15) : Reused(shape);
        var expected = OffChainExposureDecisionTests.Parse(source);
        var checkpoints = expected.Observations.CancellationCheckpointsOf(kind);
        Assert.True(checkpoints > 0, $"{shape} reaches no {kind} checkpoint");
        foreach (var ordinal in new[] { 1, (checkpoints + 1) / 2, checkpoints }.Distinct())
        {
            using var cancellation = new CancellationTokenSource();
            long framesAtCancel = -1, workAtCancel = -1;
            FrontEndTraversalObservations observations = null!;
            observations = new FrontEndTraversalObservations
            {
                CheckpointReached = (reachedKind, reached) =>
                {
                    if (reachedKind != kind || reached != ordinal)
                        return;
                    framesAtCancel = observations.RequiredAncestorSettlementFrames;
                    workAtCancel = ExposureSettlementFrameChargeTests.WorkBesidesFrames(observations);
                    cancellation.Cancel();
                },
            };
            var error = Assert.ThrowsAny<OperationCanceledException>(() => Parser.ParseObserved(
                source, new RunOptions { SourceProcessingCancellationToken = cancellation.Token }, observations));
            Assert.Equal(cancellation.Token, error.CancellationToken);
            Assert.Equal(ordinal, observations.CancellationCheckpointsOf(kind));
            // Nothing ran after the cancelling checkpoint: no frame, no traversal, no test.
            Assert.Equal(framesAtCancel, observations.RequiredAncestorSettlementFrames);
            Assert.Equal(workAtCancel, ExposureSettlementFrameChargeTests.WorkBesidesFrames(observations));

            var again = OffChainExposureDecisionTests.Parse(source);
            Assert.Equal(expected.Metadata, again.Metadata);
            Assert.Equal(expected.Observations.RequiredAncestorSettlementFrames, again.Observations.RequiredAncestorSettlementFrames);
            Assert.Equal(ExposureSettlementFrameChargeTests.WorkBesidesFrames(expected.Observations),
                ExposureSettlementFrameChargeTests.WorkBesidesFrames(again.Observations));
            Assert.Equal(expected.Observations.SettlementAbsenceRefusals, again.Observations.SettlementAbsenceRefusals);
            Assert.Empty(ExposureCensus.CensusRunner.UnsuppliedRequirements(Root(source)));
        }
    }

    /// <summary>The new cancellation checkpoints, named for a public theory.</summary>
    public enum FrontEndCheckpoint
    {
        CheckSite,
        AbsenceTest,
    }

    // ── 6. Check sites: bounded, charged, and the same answer by either lookup ──────────────────────

    /// <summary>
    /// A reader <paramref name="depth"/> blocks deep reads two members of each of <paramref name="namespaces"/> root
    /// namespaces. Every member's body reads <c>F.G</c>, which no chain here holds.
    /// </summary>
    private static string DeepReader(int depth, int namespaces)
    {
        var source = new StringBuilder("F(g) = {\npublic G = g + 1\n0\n}\n");
        for (var i = 1; i <= namespaces; i++)
            source.Append($"N{i} = {{\npublic V = [F.G, {i}][1]\npublic U = [F.G, {i + 1}][1]\n}}\n");
        source.Append("D0(d) = {\n");
        for (var level = 1; level < depth; level++)
            source.Append($"D{level} = {{\n");
        source.Append("public Sum = ").AppendJoin(" + ", Enumerable.Range(1, namespaces).Select(i => $"N{i}.V + N{i}.U")).Append(" + d\n");
        source.Append("Sum\n");
        for (var level = depth - 1; level >= 1; level--)
            source.Append($"}}\nD{level}\n");
        return source.Append("}\nD0(1)\n").ToString();
    }

    /// <summary>
    /// CHECK-SITE WORK IS PER SITE AND SCOPE, NOT PER READ, AND A DEEP SITE PAYS ITS CHAIN ONCE. Every enclosing level
    /// settles the reads of the property it solves (one frame per level and read, <see cref="ExposureDepthWidthTests"/>),
    /// so each of the depth + 2 levels of the reader's chain is a site that looks each namespace up once: the read of a
    /// second member of the same namespace from the same site takes the kept answer and pays nothing. A site at least
    /// <see cref="PropertyExposureResolver.SettlementShare.CheckSiteMemo.IndexedDepth"/> levels deep indexes its chain once
    /// (one unit per level) and then pays the ancestors of each scope it looks up, so a lookup from a deep site costs less
    /// than one from a shallow site that walks its chain. The work is linear in the namespaces and, for a fixed width,
    /// in the depth. With no room to keep answers or indexes every lookup walks its chain, with the same metadata.
    /// </summary>
    [Fact]
    public void CheckSiteWork_IsChargedPerSiteAndScope_AndBoundedByTheChain()
    {
        long Work(int depth, int namespaces, out long checkpoints)
        {
            var source = DeepReader(depth, namespaces);
            // The unshared settlement is the oracle on the smaller shapes; the wide deep ones are measured only.
            if (depth * namespaces <= 40 * 32)
                OffChainExposureDecisionTests.AssertEveryModeAgrees(source);
            var observations = OffChainExposureDecisionTests.Parse(source).Observations;
            checkpoints = observations.CancellationCheckpointsOf(FrontEndCancellationCheckpoint.ExposureCheckSite);
            return observations.SettlementCheckSiteWork;
        }

        var shallow = Work(4, 32, out var shallowLookups);
        var shallowWide = Work(4, 64, out var shallowWideLookups);
        var deep = Work(40, 32, out var deepLookups);
        var deepWide = Work(40, 64, out var deepWideLookups);
        var deeper = Work(80, 32, out _);
        output.WriteLine($"check-site work: depth 4 x 32 = {shallow} ({shallowLookups} lookups), 4 x 64 = {shallowWide} ({shallowWideLookups}); "
            + $"depth 40 x 32 = {deep} ({deepLookups}), 40 x 64 = {deepWide} ({deepWideLookups}); depth 80 x 32 = {deeper}");
        // One lookup per namespace and enclosing level (the second member's read takes the kept answer).
        Assert.Equal(32L * (4 + 2), shallowWideLookups - shallowLookups);
        Assert.Equal(32L * (40 + 2), deepWideLookups - deepLookups);
        // A lookup from an indexed chain walks the scope's ancestors; one from a short chain walks the chain.
        var perShallowLookup = (double)(shallowWide - shallow) / (shallowWideLookups - shallowLookups);
        var perDeepLookup = (double)(deepWide - deep) / (deepWideLookups - deepLookups);
        Assert.InRange(perShallowLookup, 1, 8);
        Assert.InRange(perDeepLookup, 1, 4);
        // Linear in the namespaces, and in the depth for a fixed width (twice the sites, each with a chain twice as long
        // to index once).
        Assert.InRange((double)deepWide / deep, 1.5, 2.2);
        Assert.InRange((double)deeper / deep, 1.5, 2.5);

        // No room to keep an answer or an index: every lookup is computed by the chain walk, and nothing else changes.
        var source = DeepReader(40, 32);
        var kept = OffChainExposureDecisionTests.Parse(source);
        var previous = PropertyExposureResolver.ResidualCacheCapacityForTesting.Value;
        PropertyExposureResolver.ResidualCacheCapacityForTesting.Value = 0;
        try
        {
            var unkept = OffChainExposureDecisionTests.Parse(source);
            Assert.Equal(kept.Metadata, unkept.Metadata);
            Assert.True(unkept.Observations.SettlementCheckSiteWork > 4 * kept.Observations.SettlementCheckSiteWork);
            // Both members of a namespace are looked up, from nearly every site (about twice the lookups).
            var keptLookups = kept.Observations.CancellationCheckpointsOf(FrontEndCancellationCheckpoint.ExposureCheckSite);
            Assert.InRange(unkept.Observations.CancellationCheckpointsOf(FrontEndCancellationCheckpoint.ExposureCheckSite),
                2 * keptLookups - 2 * 32 - 2, 2 * keptLookups);
        }
        finally { PropertyExposureResolver.ResidualCacheCapacityForTesting.Value = previous; }
    }

    // ── 7. Deferred branches: the provisional and the materialized body use the same check sites ────

    private const string ModuleHost = "modules.example";
    private const string UnusedUrl = "https://modules.example/unused.kat";

    private static RunOptions Options() => new()
    {
        AllowedHosts = [ModuleHost],
        DownloadCode = static (url, _) => url == UnusedUrl
            ? ValueTask.FromResult("public ZzUnused = 0\n")
            : throw new InvalidOperationException($"unexpected download {url}"),
    };

    /// <summary>
    /// A LOAD-BEARING BRANCH IS CLASSIFIED FROM ITS PROVISIONAL BODY AND HELD TO IT WHEN IT MATERIALIZES. The decision's
    /// programs are written as the body of a clause that loads a module that provides nothing they name, beside the
    /// same text without the load (the construction of <see cref="DeferredProvisionalParitySweepTests"/>, which sweeps
    /// every conformance case, these included). Both twins parse clean, classify the family and its reader alike, and
    /// run to the same outcome: the check sites of the provisional contribution and of the materialized body agree, so
    /// site selection alone never reports <c>DeferredBranchForwardsEnclosingParameter</c>. A twin that holds a read that
    /// can never pass where it is written (THE NEVER-PASSING READ, owner decision of 2026-12-09, Option B; every shape
    /// but <c>genuine</c>, whose outcomes until that decision were <c>1</c>, <c>2</c>, <c>1</c> and a run-time
    /// <c>LocalOnlyProperty</c>) is refused with the same report in both: the plain one before the program runs, the
    /// deferred one when its region materializes, before the region's body runs.
    /// </summary>
    [Theory]
    [InlineData("path", "F.H(1)", "LocalOnlyProperty")]
    [InlineData("receiver-value", "F.H(1)", "LocalOnlyProperty")]
    [InlineData("opened-name", "F.H(1)", "LocalOnlyProperty")]
    [InlineData("witness-b", "F.X", "LocalOnlyProperty")]
    [InlineData("genuine", "F(5)", "7")]
    public async Task ADeferredBranch_AndItsPlainTwin_ClassifyAndRunAlike(string shape, string row, string outcome)
    {
        var body = shape switch
        {
            "witness-b" => "F(x) = {\npublic G = x + 1\npublic W = F.G\npublic X = [W, 7][1]\nX\n}\nR = F.W\n" + row + "\n",
            "genuine" => "F(x) = {\npublic G = x + 1\npublic H(k) = F.G + k\nH(1)\n}\n" + row + "\n",
            _ => NeverPassing(shape, row),
        };
        string Twin(string holder)
            => "ZzHost() = {\n  ZzFam(0) = 0\n  ZzFam(ZzN) = {\n" + body + "    ZzHold = " + holder + "\n  }\n  ZzRead = ZzFam(1)\n  ZzRead\n}\nZzHost()\n";
        var deferredSource = Twin($"load('{UnusedUrl}')");
        var plainSource = Twin("0");

        var plain = await Parser.ParseAsync(plainSource, Options());
        var deferred = await Parser.ParseAsync(deferredSource, Options());
        // The eager pass judges no provisional body: the deferred twin's never-passing reads wait for its region.
        var refused = shape != "genuine";
        Assert.Equal(refused, plain.Diagnostics.Count > 0);
        Assert.All(plain.Diagnostics, static diagnostic => Assert.True(SourceProvenance.IsNeverPassingRead(diagnostic), diagnostic.Message));
        Assert.Empty(deferred.Diagnostics);
        static (PropertyExposure, PropertyExposure) Exposures(ParseResult parsed)
        {
            var host = parsed.Root.Properties.Single(property => property.Name == "ZzHost").Value;
            return (host.Properties.Single(property => property.Name == "ZzFam").Exposure,
                host.Properties.Single(property => property.Name == "ZzRead").Exposure);
        }

        Assert.Equal(Exposures(plain), Exposures(deferred));

        // The deferred placeholder publishes the family's provisional contribution. Its members receive
        // their individual classifications when the region materializes. Compare the written F subtree
        // with its eager twin, including every required name and owner depth.
        static Algorithm.Conditional Family(ParseResult parsed) =>
            Assert.IsType<Algorithm.Conditional>(Member(parsed.Root, "ZzHost", "ZzFam").Value);
        var region = Assert.Single(Family(deferred).Branches, branch => branch.Body.DeferredRegion is not null).Body.DeferredRegion!;
        var loaded = await region.MaterializeAsync(CancellationToken.None);
        if (refused)
        {
            // The materialized body is judged before it is handed out: its never-passing reads refuse it.
            Assert.False(loaded.IsOk);
            AssertTheRefusals(plain.Diagnostics, KatLangError.FromEvalError(loaded.Error));
        }
        else
        {
            Assert.True(loaded.IsOk, loaded.IsOk ? "" : loaded.Error.ToString());
            var eagerBody = Assert.Single(Family(plain).Branches, branch => branch.Body.Properties.Any(property => property.Name == "F")).Body;
            Assert.Equal(ExposureSettlementFrameChargeTests.Metadata(Member(eagerBody, "F").Value),
                ExposureSettlementFrameChargeTests.Metadata(Member(loaded.Value, "F").Value));
        }

        static string Outcome(RunResult result) => result switch
        {
            RunResult.Success success => success.ToDisplayString(),
            RunResult.ParseFailure before => before.Errors[0].Code.ToString(),
            _ => string.Join(",", Assert.IsType<RunResult.EvalFailure>(result).Errors.Select(error => error.Code.ToString())),
        };
        var plainResult = await KatLangEngine.RunAsync(plainSource, Options());
        var deferredResult = await KatLangEngine.RunAsync(deferredSource, Options());
        var plainRun = Outcome(plainResult);
        var deferredRun = Outcome(deferredResult);
        Assert.Equal(outcome, plainRun);
        Assert.Equal(plainRun, deferredRun);
        Assert.DoesNotContain(nameof(KatLangErrorCode.DeferredBranchForwardsEnclosingParameter), deferredRun, StringComparison.Ordinal);
        if (refused)
        {
            Assert.IsType<RunResult.ParseFailure>(plainResult);
            AssertTheRefusals(plain.Diagnostics, Assert.Single(Assert.IsType<RunResult.EvalFailure>(deferredResult).Errors));
        }

        // A failed materialization is one error holding every diagnostic of the region, one line each, at the first one's
        // span: the plain twin's never-passing reads in its order, the first line inside the frames of the calls that
        // selected the region's branch.
        static void AssertTheRefusals(IReadOnlyList<Diagnostic> expected, KatLangError actual)
        {
            Assert.Equal(KatLangErrorCode.LocalOnlyProperty, actual.Code);
            Assert.Equal(expected[0].Span, actual.Span);
            var lines = actual.Message.ReplaceLineEndings("\n").Split('\n');
            Assert.True(lines.Length == expected.Count && lines[0].EndsWith(expected[0].Message, StringComparison.Ordinal),
                $"expected the refusals\n{string.Join("\n", expected.Select(static diagnostic => diagnostic.Message))}\nactual\n{actual.Message}");
            for (var i = 1; i < lines.Length; i++)
                Assert.Equal(expected[i].Message, lines[i]);
        }
    }

    // ── 8. Archived inputs that told the candidate rules apart ──────────────────────────────────────

    /// <summary>
    /// The fuzz input <c>g44_05754.kat</c> of the decision's archived differential, verbatim (SHA-256
    /// <c>E6586445FBE90D5D2C7BF95FADCEB6EF71DAEB8A84E656CA85EA5C5D145523CB</c> with LF lines and a final LF; the test
    /// checks it). A scratch refinement that DROPPED an owner from the absence record as soon as a member's crossed scope
    /// excluded it disagreed with its own unshared settlement on this input, on <c>f33_00868.kat</c> and on
    /// <c>f33_04210.kat</c>: another route reached the same key without crossing that scope, and a genuine requirement
    /// disappeared. The record keeps every owner a nested settlement found absent. The input has front-end errors;
    /// exposure classifies the recovered tree all the same.
    /// </summary>
    internal const string ExcludingScopeControl = """
        N = {
          open L
          M(z) = {
            public L = { Y } * Q.Q.B - { z } + P.P.Y
            A * Y.X - X * z * X.L.Y(Q.A)
          }
          public Y = {
            public L(0) = C({ { Q } })
            public L(p) = { Y } + p - { { B } } + C(2) * { p }
            public X = Y + 9 + X * X + B.B
            M = {
              N(p) = {
                X = p
                C = p
                N = p - M.N + N.M + p * P(B) + { p } * Q
                A
              }
              { 9 } * { X.A } * B + X(Y)
            }
            C = L.N
            P
          }
          N(q) = C.N.Q + L - L * A(M) + { q } - { C.C.Q }
          { L } * N.X.L * Y
        }
        Q = {
          X = {
            public M(z, y) = {
              open N.N
              Q = {
                public P = B * N.M.P(y) - C * M
                public C = B.A.B(P.C.P) + N(X.N.M) + N + Q - X - 5 * z
                5
              }
              P(0) = P.B(6) - y * L * C.A + z - y
              P(y) = z
              public X(0) = z * A(M.X) + y * { Q }
              public X(y) = Y - X.L - M(N.X) + y - N + z + { Q }
              L - z + P * A + z
            }
            Q = 3 + C - P.Y(A)
            { { M } }
          }
          public M(0) = Y(A.P)
          public M(x) = Q
          public P = {
            public C = Y.B
            { B } * { X } + A.Y
          }
          L - { P } * Q - Y * P - X - P.C
        }
        L = A.L
        Y(y) = M
        C(p) = {
          public M = N.N.X
          Y = Y(C)
          C = p + p + Y * p - C.Y + L
          A(x, z) = {
            public L = p + X.P(4) * x * P.B.A + { z }
            public Y(0) = C - P
            public Y(z) = { { P.B } }
            X
          }
          Y.N
        }
        { { 9 } } * Y - B - 2 + L

        """;

    /// <summary>
    /// THE RECORD KEEPS WHAT A NESTED SETTLEMENT FOUND ABSENT, WHICHEVER ROUTE MEETS ITS KEY NEXT. The hand-written control:
    /// <c>W</c>'s seed is settled at the root from the detached reader, through <c>K.T</c> (declared outside <c>F</c>) and
    /// directly; the reader inside <c>F</c> then meets the same key from a site that holds <c>F</c>. Had the settlement
    /// through <c>K.T</c> dropped <c>F</c> because <c>K</c>'s scope excludes it, the kept answer would hold from inside
    /// <c>F</c> and export <c>In</c>. The archived fuzz input is the program that found the unsound refinement.
    /// </summary>
    [Fact]
    public void AnOwnerExcludedOnOneRoute_StaysInTheRecord_ForTheRouteThatHoldsIt()
    {
        const string control = "K = { public T = [F.W, 5][1] }\nF(x) = {\npublic G = x + 1\npublic W = F.G\nIn = F.W\nIn\n}\n"
            + "ViaK = [K.T, 1][1]\nDirect = [F.W, 2][1]\n0\n";
        OffChainExposureDecisionTests.AssertEveryModeAgrees(control);
        var root = Root(control);
        AssertRequires(Member(root, "K", "T"));
        AssertRequires(Member(root, "ViaK"));
        AssertRequires(Member(root, "Direct"));
        AssertRequires(Member(root, "F", "W"), ("x", 0));
        AssertRequires(Member(root, "F", "In"), ("x", 0));
        Assert.True(OffChainExposureDecisionTests.Parse(control).Observations.SettlementAbsenceRefusals > 0);

        var source = ExcludingScopeControl.ReplaceLineEndings("\n");
        Assert.Equal("E6586445FBE90D5D2C7BF95FADCEB6EF71DAEB8A84E656CA85EA5C5D145523CB",
            Convert.ToHexString(System.Security.Cryptography.SHA256.HashData(Encoding.UTF8.GetBytes(source))));
        var metadata = new Dictionary<Mode, string>();
        foreach (var mode in new[] { Mode.Footprint, Mode.ExactBoundOwners, Mode.Unshared })
        {
            var parsed = InMode(mode, () => Parser.ParseObserved(source, options: null, new FrontEndTraversalObservations()));
            Assert.DoesNotContain(parsed.Diagnostics, diagnostic => diagnostic.Code == DiagnosticCode.StaticStructureLimitExceeded);
            Assert.Empty(ExposureCensus.CensusRunner.UnsuppliedRequirements(parsed.Root));
            metadata[mode] = string.Join("\n", parsed.Diagnostics.Select(diagnostic => $"{diagnostic.Code}@{diagnostic.Span}")) + "\n"
                + ExposureSettlementFrameChargeTests.Metadata(parsed.Root);
        }

        Assert.Equal(metadata[Mode.Unshared], metadata[Mode.Footprint]);
        Assert.Equal(metadata[Mode.Unshared], metadata[Mode.ExactBoundOwners]);
    }
}
