using KatLang.ParserFuzz;
using KatLang.TestInfrastructure;

namespace KatLang.Tests;

using Census = ExposureCensus.CensusRunner;
using Landing = ExposureConsultedLevelLandingTests;
using Mode = PropertyExposureResolver.SettlementShareMode;

/// <summary>
/// CAPTURE OWNER DEPTHS in the frontend fuzz invariants (<see cref="FrontEndInvariants.CheckCaptureOwnerDepths"/>,
/// <c>dotnet/fuzz/README.md</c>, Capture owner depths; harness only, no production or Lean rule). The frontend target
/// (<c>KATLANG_FUZZ_MODE=frontend</c>, <c>frontend-replay</c>) and the UTF-16 target, which calls the same stages, fail an
/// input whose published tree holds a capture requirement at a negative owner depth: a capture with no reachable owning
/// activation, which owner decision Q1 (2026-11-14) retired.
/// <para>THE OLD PATH. Until <c>cceb2dc2</c> (2026-11-28) production published such captures for the archived fuzz input
/// <c>g44_03532.kat</c> and its minimized form (<see cref="ExposureConsultedLevelLandingTests"/>). No build of the checkout
/// publishes them any more, so these tests give the invariant the old publication itself: today's tree of the same input
/// with exactly the captures the archived snapshots of <c>22dd3dd4</c> and <c>aac4b59d</c> recorded. Replaying the archived
/// inputs through <c>frontend-replay</c> against a build of <c>aac4b59d</c> is the same demonstration on the real path; it
/// needs that library and is recorded with the off-chain evidence, not here.</para>
/// <para>CONTROLS. A capture at depth zero, captures of enclosing owners, a clause binder's own frame, a body written in a
/// deconstruction's right-hand side, an opened provider and a declaration inside an output row all pass, with the reads an
/// attached reader makes succeeding and a detached one refused as before. Recovery trees are checked with their
/// diagnostics, a deferred branch with its provisional metadata and, once selected, its materialized body. The structural
/// fingerprint and the requirement fingerprint of the semantic differential keep their text.</para>
/// </summary>
public sealed class FrontEndCaptureOwnerDepthInvariantTests
{
    // ── Harness ─────────────────────────────────────────────────────────────

    private static T InMode<T>(Mode mode, Func<T> work)
    {
        var previous = PropertyExposureResolver.SettlementShareModeForTesting.Value;
        PropertyExposureResolver.SettlementShareModeForTesting.Value = mode;
        try { return work(); }
        finally { PropertyExposureResolver.SettlementShareModeForTesting.Value = previous; }
    }

    private static CapturedParameterRequirement Capture(string text)
    {
        var at = text.LastIndexOf('@');
        return new CapturedParameterRequirement(text[..at], int.Parse(text[(at + 1)..], System.Globalization.CultureInfo.InvariantCulture));
    }

    private static string[] Captures(Property property)
        => [.. (property.CaptureRequirements ?? []).Select(Census.Requirement)];

    /// <summary>
    /// Every capture requirement the trees publish, by a walk that shares nothing with the harness's: an explicit stack over
    /// the generic child enumeration of the structural preflight, as the census reads a tree. A node reached twice is read
    /// once, across all <paramref name="roots"/>.
    /// </summary>
    private static List<string> PublishedCaptures(params Algorithm[] roots)
    {
        var found = new List<string>();
        var seen = new HashSet<object>(ReferenceEqualityComparer.Instance);
        var pending = new Stack<object>(Enumerable.Reverse(roots));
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
                        found.AddRange(Captures(property).Select(capture => $"{property.Name}: {capture}"));
                        pending.Push(property.Value);
                    }
                    foreach (var open in algorithm.Opens) pending.Push(open);
                    foreach (var row in algorithm.Output) pending.Push(row);
                    break;
                default:
                    for (var i = 0; AstStructuralPreflight.TryGetChild(node, i, out var child); i++)
                        pending.Push(child);
                    break;
            }
        }

        found.Sort(StringComparer.Ordinal);
        return found;
    }

    /// <summary>The invariant passes and read every capture the independent walk finds.</summary>
    private static int AssertPasses(Algorithm root, params Algorithm[] materialized)
    {
        var read = FrontEndInvariants.CheckCaptureOwnerDepths(root, "frontend");
        var published = PublishedCaptures([root, .. materialized]);
        Assert.Equal(published.Count, read);
        Assert.DoesNotContain(published, capture => capture.Contains("@-", StringComparison.Ordinal));
        Assert.Empty(Census.UnsuppliedRequirements(root));
        return read;
    }

    private static string Outcome(RunResult result)
    {
        if (result is RunResult.Success success)
            return success.ToDisplayString();
        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(result).Errors);
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
        var inner = error.Source;
        while (inner is EvalError.WithContext context)
            inner = context.Inner;
        return "refused at " + Assert.IsType<EvalError.LocalOnlyProperty>(inner).PropertyName;
    }

    // ── The old publication ─────────────────────────────────────────────────

    /// <summary>
    /// What production published before <c>cceb2dc2</c>, per declaration: the archived input's four (snapshot of
    /// <c>22dd3dd4</c>, identical at <c>aac4b59d</c>) and the minimized input's two (<c>aac4b59d</c>). Each holds the
    /// consulted level's <c>z</c> at depth -1 beside the reader's own <c>z</c>.
    /// </summary>
    private static readonly (bool Minimized, string[] Path, string[] Old)[] OldPublication =
    [
        (false, ["B", "Q", "P", "X"], ["p@0", "q@1", "y@2", "z@-1", "z@0"]),
        (false, ["B", "Q", "P", "X", "X"], ["A@0", "p@1", "q@2", "y@3", "z@-1", "z@1"]),
        (false, ["B", "Q", "P", "X", "B"], ["A@0", "p@1", "q@2", "y@3", "z@-1", "z@1"]),
        (false, ["B", "Q", "P", "N"], ["p@0", "q@1", "y@2", "z@-1", "z@0"]),
        (true, ["Q", "P", "X"], ["p@0", "q@1", "z@-1", "z@0"]),
        (true, ["Q", "P", "X", "N"], ["C@0", "Y@0", "p@1", "q@2", "z@-1", "z@1"]),
    ];

    public static TheoryData<bool, string[], string[]> OldPublications
    {
        get
        {
            var rows = new TheoryData<bool, string[], string[]>();
            foreach (var (minimized, path, old) in OldPublication)
                rows.Add(minimized, path, old);
            return rows;
        }
    }

    /// <summary>
    /// One declaration of the old publication is enough: the invariant names the declaration, the required name and the
    /// depth, and lists what the declaration published. Today's publication of that declaration is the old one without the
    /// unreachable capture, and passes. The census's statement of the same invariant agrees on both trees.
    /// </summary>
    [Theory]
    [MemberData(nameof(OldPublications))]
    public void ADeclarationOfTheOldPublication_IsReported(bool minimized, string[] path, string[] old)
    {
        var today = SourceProvenance.ParseAllowingDiagnostics(minimized ? Landing.MinimizedInput : Landing.FuzzInput);
        Assert.NotEmpty(today.Diagnostics);
        var member = ExposureOpenChainComplexityTests.Member(today.Root, path);
        Assert.Equal(old.Where(capture => !capture.Contains("@-", StringComparison.Ordinal)), Captures(member));
        AssertPasses(today.Root);

        var republished = Census.Replace(today.Root, path, property => property with { CaptureRequirements = [.. old.Select(Capture)] });
        var error = Assert.Throws<FrontEndInvariantException>(() => FrontEndInvariants.CheckCaptureOwnerDepths(republished, "frontend"));
        Assert.StartsWith($"frontend tree publishes a capture requirement with no reachable owner: property '{path[^1]}' declared at ", error.Message);
        Assert.Contains($"requires 'z' at owner depth -1 (published captures: {string.Join(", ", old)}).", error.Message);
        Assert.Equal([$"root.{string.Join(".", path)}: z@-1"], Census.UnsuppliedRequirements(republished));
    }

    /// <summary>
    /// The whole old publication of each input: reported, whichever declaration the walk reaches first, and the census
    /// counts every one of its unreachable captures.
    /// </summary>
    [Theory]
    [InlineData(false, 4)]
    [InlineData(true, 2)]
    public void TheWholeOldPublication_IsReported(bool minimized, int declarations)
    {
        var republished = SourceProvenance.ParseAllowingDiagnostics(minimized ? Landing.MinimizedInput : Landing.FuzzInput).Root;
        var count = 0;
        foreach (var (_, path, old) in OldPublication.Where(row => row.Minimized == minimized))
        {
            republished = Census.Replace(republished, path, property => property with { CaptureRequirements = [.. old.Select(Capture)] });
            count++;
        }

        Assert.Equal(declarations, count);
        var error = Assert.Throws<FrontEndInvariantException>(() => FrontEndInvariants.CheckCaptureOwnerDepths(republished, "Parser.Parse"));
        Assert.StartsWith("Parser.Parse tree publishes a capture requirement with no reachable owner: property '", error.Message);
        Assert.Contains("requires 'z' at owner depth -1 ", error.Message);
        Assert.Equal(declarations, Census.UnsuppliedRequirements(republished).Count);
    }

    /// <summary>
    /// Any negative depth is reported, not only -1, and a declaration that publishes more captures than the message lists
    /// says how many there are. A names-only declaration, as a host builds it, publishes no position and is not judged.
    /// </summary>
    [Fact]
    public void EveryNegativeDepth_IsReported_AndADeclarationWithoutPositionsIsNot()
    {
        var parsed = SourceProvenance.ParseValid(Enclosing);
        string[] deep = ["Outer", "Mid", "Inner", "Deep"];

        var lower = Census.Replace(parsed.Root, deep, property => property with { CaptureRequirements = [new("a", -7), new("b", 1)] });
        var error = Assert.Throws<FrontEndInvariantException>(() => FrontEndInvariants.CheckCaptureOwnerDepths(lower, "frontend"));
        Assert.Contains("property 'Deep' declared at ", error.Message);
        Assert.Contains("requires 'a' at owner depth -7 (published captures: a@-7, b@1).", error.Message);

        var wide = Census.Replace(parsed.Root, deep, property => property with
        {
            CaptureRequirements = [.. Enumerable.Range(0, 20).Select(i => new CapturedParameterRequirement($"n{i:00}", i == 19 ? -1 : i))],
        });
        error = Assert.Throws<FrontEndInvariantException>(() => FrontEndInvariants.CheckCaptureOwnerDepths(wide, "frontend"));
        Assert.Contains("requires 'n19' at owner depth -1 (published captures: n00@0, ", error.Message);
        Assert.EndsWith("n15@15, ... (20 in all)).", error.Message);

        var namesOnly = Census.Replace(parsed.Root, deep, property => property with { CaptureRequirements = null });
        Assert.Equal(["a", "b"], ExposureOpenChainComplexityTests.Member(namesOnly, deep).RequiredAncestorParameters);
        Assert.Equal(PublishedCaptures(namesOnly).Count, FrontEndInvariants.CheckCaptureOwnerDepths(namesOnly, "frontend"));
    }

    // ── The repaired path and recovery ──────────────────────────────────────

    /// <summary>
    /// The archived input (27 diagnostics) and its minimized form (7) pass every stage of the frontend target, and in every
    /// share mode the invariant reads the same captures of the recovery tree, none of them negative.
    /// </summary>
    [Theory]
    [InlineData(false, 27)]
    [InlineData(true, 7)]
    public void TheArchivedInputs_PassEveryStage_WithTheirDiagnostics(bool minimized, int diagnostics)
    {
        var source = minimized ? Landing.MinimizedInput : Landing.FuzzInput;
        FrontEndInvariants.Check(source);

        var frontEnd = FrontEndPipeline.Process(source);
        Assert.Equal(diagnostics, frontEnd.Diagnostics.Count);
        Assert.False(frontEnd.HasDeferredModuleRegions);
        var read = AssertPasses(frontEnd.ElaboratedRoot);
        Assert.True(read > 0);
        foreach (var mode in new[] { Mode.Footprint, Mode.ExactBoundOwners, Mode.Unshared })
        {
            var published = InMode(mode, () => SourceProvenance.ParseAllowingDiagnostics(source));
            Assert.Equal(diagnostics, published.Diagnostics.Count);
            Assert.Equal(read, AssertPasses(published.Root));
        }
    }

    // ── Valid controls ──────────────────────────────────────────────────────

    private const string DepthZero = """
        F(x) = {
          public G = x + 1
          G
        }
        F(5)

        """;

    private const string Enclosing = """
        Outer(a) = {
          Mid(b) = {
            Inner = {
              public Deep = a + b
              Deep
            }
            Inner
          }
          Mid(2)
        }
        Outer(1)

        """;

    private const string FamilyBinder = """
        Host(a) = {
          Fam(0) = 0
          Fam(n) = {
            public Inner = n + a
            Inner
          }
          Fam(3)
        }
        Host(4)

        """;

    private const string DeconstructionSource = """
        F(x) = {
          a, b = ({
            public P = x + 1
            P
          }, 2)
          a + b
        }
        F(1)

        """;

    private const string OpenedProvider = """
        Q(q) = {
          L(z) = {
            open T.U
            T = {
              public U = {
                public C = 1
                z + q
              }
            }
            public D = C + 0
            D
          }
          L(3)
        }
        Q(5)

        """;

    private const string SameNamedOwners = """
        Outer(x) = {
          Mid(x) = {
            public Near = x + 1
            Near
          }
          public Far = x + Mid(10)
          Far
        }
        Outer(1)

        """;

    private const string OutputRowBlock = """
        F(x) = x + {
          P = x
          P
        }
        F(2)

        """;

    /// <summary>
    /// Clean programs whose captures the invariant must keep accepting, with the value an attached reader gets: the
    /// declaring owner's own parameter (depth zero), enclosing owners one and two levels out, a clause binder in its own
    /// frame above the selected body, same-named parameters of two owners, a body written in a deconstruction's right-hand
    /// side, an opened provider read at its consulted level, and a declaration inside an output row. The listed captures are
    /// every one the tree publishes.
    /// </summary>
    public static TheoryData<string, string, string[]> ValidControls => new()
    {
        { DepthZero, "6", ["G: x@0"] },
        { Enclosing, "3", ["Deep: a@2", "Deep: b@1", "Inner: a@1", "Inner: b@0", "Mid: a@0"] },
        { FamilyBinder, "7", ["Fam: a@0", "Inner: a@2", "Inner: n@1"] },
        { SameNamedOwners, "12", ["Far: x@0", "Near: x@0"] },
        { DeconstructionSource, "4", ["$deconstruct$0: x@0", "P: x@2", "a: x@0", "b: x@0"] },
        { OpenedProvider, "1", ["D: q@1", "D: z@0", "L: q@0", "U: q@2", "U: z@1"] },
        { OutputRowBlock, "4", ["P: x@1"] },
        { Landing.Clean("P.X + L(3)"), "1", ["B: q@1", "D: q@1", "D: z@0", "L: q@0", "P: q@0", "U: q@2", "U: z@1", "X: q@1"] },
    };

    [Theory]
    [MemberData(nameof(ValidControls))]
    public void ValidCaptures_PassEveryStage_AndServeAttachedReaders(string source, string value, string[] captures)
    {
        FrontEndInvariants.Check(source);
        var parsed = SourceProvenance.ParseValid(source);
        Assert.Equal(captures, PublishedCaptures(parsed.Root));
        Assert.Equal(captures.Length, AssertPasses(parsed.Root));
        Assert.Equal(value, Outcome(KatLangEngine.Run(source)));
    }

    /// <summary>
    /// A valid capture still refuses a reader without the owner's activation. <c>F.G</c> read outside <c>F</c> is
    /// <c>LocalOnlyProperty(G)</c>, and the invariant has nothing to say about it: the capture names a reachable owner.
    /// </summary>
    [Fact]
    public void AValidCapture_StillRefusesADetachedReader()
    {
        var source = DepthZero.Replace("F(5)", "F.G", StringComparison.Ordinal);
        FrontEndInvariants.Check(source);
        Assert.Equal(1, AssertPasses(SourceProvenance.ParseValid(source).Root));
        Assert.Equal("refused at G", Outcome(KatLangEngine.Run(source)));
    }

    // ── Deferred branches ───────────────────────────────────────────────────

    /// <summary>
    /// A deferred branch. The byte targets never produce one (the no-download pipeline defers nothing), so the tree comes
    /// from the asynchronous pipeline with an in-memory module. The eager family publishes its enclosing capture.
    /// Materialization publishes the nested member's positions as well.
    /// </summary>
    [Fact]
    public async Task ADeferredBranch_IsCheckedProvisionally_AndItsMaterializedBodyOnceSelected()
    {
        const string url = "https://katlang.org/capture-depth-unused.kat";
        var source = FamilyBinder.Replace("    public Inner", $"    Hold = load('{url}')\n    public Inner", StringComparison.Ordinal);
        var downloads = 0;
        var options = new RunOptions
        {
            DownloadCode = (requested, _) =>
            {
                Assert.Equal(url, requested);
                downloads++;
                return ValueTask.FromResult("public Unused = 0\n");
            },
        };

        var frontEnd = await FrontEndPipeline.ProcessAsync(source, options);
        Assert.False(frontEnd.HasErrors, string.Join("\n", frontEnd.Diagnostics));
        Assert.True(frontEnd.HasDeferredModuleRegions);
        var root = frontEnd.ElaboratedRoot;
        var family = Assert.IsType<Algorithm.Conditional>(ExposureOpenChainComplexityTests.Member(root, "Host", "Fam").Value);
        var region = Assert.IsType<DeferredModuleRegion>(family.Branches[1].Body.DeferredRegion);
        Assert.False(region.TryGetMaterialized(out _));

        var provisional = AssertPasses(root);
        Assert.Equal(["Fam: a@0"], PublishedCaptures(root));
        Assert.Equal(1, provisional);
        Assert.Equal(0, downloads);

        var materialized = await region.MaterializeAsync(CancellationToken.None);
        Assert.True(materialized.IsOk);
        Assert.Equal(1, downloads);
        Assert.True(region.TryGetMaterialized(out var selectedBody));
        var body = Assert.IsAssignableFrom<Algorithm>(selectedBody);
        Assert.Contains("Inner: a@2", PublishedCaptures(body));
        Assert.Contains("Inner: n@1", PublishedCaptures(body));

        var selected = AssertPasses(root, body);
        Assert.True(selected > provisional);
        Assert.Equal(PublishedCaptures(root).Count, provisional);
    }

    // ── Fingerprints ────────────────────────────────────────────────────────

    /// <summary>
    /// The structural fingerprint of the determinism and wrapper-parity stages holds no capture position: the old
    /// publication has the fingerprint of today's. That is why each repetition's tree is checked by itself, and why the
    /// invariant adds nothing to the fingerprint.
    /// </summary>
    [Fact]
    public void TheStructuralFingerprint_HoldsNoCapturePosition()
    {
        var today = SourceProvenance.ParseAllowingDiagnostics(Landing.MinimizedInput);
        var republished = Census.Replace(today.Root, ["Q", "P", "X"],
            property => property with { CaptureRequirements = [.. new[] { "p@0", "q@1", "z@-1", "z@0" }.Select(Capture)] });
        Assert.Throws<FrontEndInvariantException>(() => FrontEndInvariants.CheckCaptureOwnerDepths(republished, "frontend"));
        Assert.Equal(
            FrontEndFingerprint.Compute(today.Root, today.Diagnostics, hasDeferredModuleRegions: false),
            FrontEndFingerprint.Compute(republished, today.Diagnostics, hasDeferredModuleRegions: false));
        Assert.NotEqual(FrontEndMemoryProbe.RequirementFingerprint(today.Root), FrontEndMemoryProbe.RequirementFingerprint(republished));
    }

    /// <summary>
    /// The requirement fingerprint of the semantic differential (<c>fe-mem-diff</c>) reads declarations through the walk
    /// the invariant uses. Its text is what it was before they shared it: each declaration in walk order with its required
    /// names and its captures.
    /// </summary>
    [Fact]
    public void TheRequirementFingerprint_KeepsItsText()
    {
        // No body here is a callable alias: an alias adds a dump of its body, which is the structural fingerprint's text.
        const string nested = """
            Outer(a) = {
              Mid(b) = {
                public Deep = a + b
                Deep + 0
              }
              Mid(2) + 0
            }
            Outer(1)

            """;
        Assert.Equal(
            "property5:Outerreq[]cap[]"
            + "property3:Midreq[1:a]cap[1:a@0;]"
            + "property4:Deepreq[1:a1:b]cap[1:a@1;1:b@0;]",
            FrontEndMemoryProbe.RequirementFingerprint(SourceProvenance.ParseValid(nested).Root));
        // A declaration inside an output row, which a properties-only walk would not reach.
        Assert.Equal(
            "property1:Freq[]cap[]property1:Preq[1:x]cap[1:x@1;]",
            FrontEndMemoryProbe.RequirementFingerprint(SourceProvenance.ParseValid("F(x) = x + {\nP = x + 1\nP + 0\n}\nF(2)\n").Root));
    }

    // ── Seeds ───────────────────────────────────────────────────────────────

    /// <summary>
    /// The frontend seed corpus holds the minimized input, the clean program of its shape and a small program of valid
    /// depths, so a campaign starts from the defect's neighborhood. Each seed is the text these tests use and passes.
    /// </summary>
    [Theory]
    [InlineData("px_consulted_level_reader")]
    [InlineData("px_consulted_level_clean")]
    [InlineData("px_capture_depths")]
    public void TheTrackedSeeds_AreTheWitnesses_AndPassEveryStage(string seed)
    {
        var expected = seed switch
        {
            "px_consulted_level_reader" => Landing.MinimizedInput,
            "px_consulted_level_clean" => Landing.Clean("P.X + L(3)"),
            _ => Enclosing,
        };
        var path = Path.Combine(RepoRoot.Find(), "dotnet", "fuzz", "KatLang.ParserFuzz", "FrontendTestcases", seed);
        // UTF-8, as the byte targets decode their input (Program.DecodeSource).
        var source = System.Text.Encoding.UTF8.GetString(File.ReadAllBytes(path));
        Assert.Equal(expected.ReplaceLineEndings("\n"), source.ReplaceLineEndings("\n"));
        FrontEndInvariants.Check(source);
    }
}
