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
/// <para>DEFERRED BRANCHES IN THE CAMPAIGN. Stages 8 and 9 (<see cref="FrontEndModuleStage"/>) give every input that loads
/// the in-memory modules of <see cref="FrontEndModules"/>, so the campaign's own inputs reach provisional trees, untaken and
/// selected branches and the bodies selections publish. The tracked seeds pin what each reaches and the fetch boundaries;
/// an independent walk confirms the regions, bodies and captures the stages counted. A negative depth placed on any
/// declaration those trees hold, an output row's or a call argument's included, fails the invariant, while a non-negative
/// depth passes whichever level it names: that question belongs to exposure semantics.</para>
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

    internal static string[] Captures(Property property)
        => [.. (property.CaptureRequirements ?? []).Select(Census.Requirement)];

    /// <summary>
    /// Every capture requirement the trees publish, by a walk that shares nothing with the harness's (<see cref="Walk"/>).
    /// A node reached twice is read once, across all <paramref name="roots"/>.
    /// </summary>
    internal static List<string> PublishedCaptures(params Algorithm[] roots)
    {
        var found = new List<string>();
        foreach (var property in Declarations(roots))
            found.AddRange(Captures(property).Select(capture => $"{property.Name}: {capture}"));
        found.Sort(StringComparer.Ordinal);
        return found;
    }

    /// <summary>Every declaration the trees hold, those written inside expressions included (<see cref="Walk"/>).</summary>
    private static List<Property> Declarations(params Algorithm[] roots)
    {
        var found = new List<Property>();
        Walk(roots, enterPublishedBodies: false, found.Add, region: null);
        return found;
    }

    /// <summary>
    /// A walk that shares nothing with the harness's: an explicit stack over the generic child enumeration of the structural
    /// preflight, as the census reads a tree. A node reached twice is read once, across all <paramref name="roots"/>. A
    /// placeholder's provisional body is its branch's child; a body a selection published is not a child of anything, and
    /// the walk enters it from its region only when <paramref name="enterPublishedBodies"/> is set.
    /// </summary>
    internal static void Walk(IEnumerable<Algorithm> roots, bool enterPublishedBodies, Action<Property>? declaration, Action<DeferredModuleRegion>? region)
    {
        var seen = new HashSet<object>(ReferenceEqualityComparer.Instance);
        var pending = new Stack<object>(Enumerable.Reverse(roots));
        while (pending.TryPop(out var node))
        {
            if (!seen.Add(node)) continue;
            if (node is Algorithm { DeferredRegion: { } deferred } && seen.Add(deferred))
            {
                region?.Invoke(deferred);
                if (enterPublishedBodies && deferred.TryGetMaterialized(out var body))
                    pending.Push(body);
            }

            switch (node)
            {
                case Algorithm.Conditional conditional:
                    foreach (var open in conditional.Opens) pending.Push(open);
                    foreach (var branch in conditional.Branches) pending.Push(branch.Body);
                    break;
                case Algorithm algorithm:
                    foreach (var property in algorithm.Properties)
                    {
                        declaration?.Invoke(property);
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

    private const string CallArgumentBlock = """
        Keep(f) = f
        F(x) = Keep({
          P = x + 1
          P
        })
        F(2)

        """;

    /// <summary>
    /// Clean programs whose captures the invariant must keep accepting, with the value an attached reader gets: the
    /// declaring owner's own parameter (depth zero), enclosing owners one and two levels out, a clause binder in its own
    /// frame above the selected body, same-named parameters of two owners, a body written in a deconstruction's right-hand
    /// side, an opened provider read at its consulted level, and a declaration inside an output row and inside a call
    /// argument. The listed captures are every one the tree publishes.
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
        { CallArgumentBlock, "3", ["P: x@1"] },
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
    /// Since 2026-12-09 (Option B) the read can never pass where it is written, so the public run refuses it before
    /// running; the evaluator refuses it at <c>G</c> on the same tree.
    /// </summary>
    [Fact]
    public void AValidCapture_StillRefusesADetachedReader()
    {
        var source = DepthZero.Replace("F(5)", "F.G", StringComparison.Ordinal);
        FrontEndInvariants.Check(source);
        var root = SourceProvenance.ParseAllowingNeverPassingReads(source).Root;
        Assert.Equal(1, AssertPasses(root));
        NeverPassingReadTests.AssertRefusedBeforeRunning(KatLangEngine.Run(source), "G", 5, 1);
        var run = Evaluator.Run(new Expr.AlgorithmExpr(root));
        Assert.True(run.IsError);
        Assert.Equal("G", Assert.IsType<EvalError.LocalOnlyProperty>(EvaluatorTestSupport.Innermost(run.Error)).PropertyName);
    }

    // ── Deferred branches ───────────────────────────────────────────────────

    /// <summary>
    /// A deferred branch, built directly. The no-download pipeline of stages 1–7 defers nothing; stages 8 and 9 reach such
    /// trees from the campaign's own inputs (the section below). Here the tree comes from the asynchronous pipeline with a
    /// module of this test's own. The eager family publishes its enclosing capture; the placeholder's provisional body
    /// publishes none. Materialization publishes the nested member's positions as well.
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

    // ── Deferred branches in the campaign (stages 8 and 9) ──────────────────

    private static string Url(string module) => FrontEndModules.Prefix + module;

    private static string Short(string url)
        => url.StartsWith(FrontEndModules.Prefix, StringComparison.Ordinal) ? url[FrontEndModules.Prefix.Length..] : url;

    internal static string FuzzPath(params string[] parts)
        => Path.Combine([RepoRoot.Find(), "dotnet", "fuzz", "KatLang.ParserFuzz", .. parts]);

    // UTF-8, as the byte targets decode their input (Program.DecodeSource).
    internal static string SeedText(string directory, string seed)
        => System.Text.Encoding.UTF8.GetString(File.ReadAllBytes(FuzzPath(directory, seed)));

    /// <summary>The campaign's entry on one source, every stage included, and what stages 8 and 9 observed.</summary>
    internal static FrontEndModuleReport RunStages(string source)
    {
        var phase = FrontEndPhase.RawParse;
        FrontEndInvariants.Run(source, ref phase, out var modules);
        Assert.Equal(FrontEndPhase.DeferredSelection, phase);
        return Assert.IsType<FrontEndModuleReport>(modules);
    }

    private static string Describe(FrontEndModuleReport report)
        => $"{(report.Selectable ? "selectable" : "recovery")}: {report.Regions} region(s), {report.Materialized} materialized, "
            + $"{report.Refused} refused, {report.Untaken} untaken; requested [{string.Join(", ", report.Requested.Select(Short))}], "
            + $"{report.EagerRequests} eagerly";

    /// <summary>
    /// The deferred regions of a tree and the bodies their selections published, by the independent walk entering every
    /// published body from its region: each region and body once, in that walk's order.
    /// </summary>
    internal static (List<DeferredModuleRegion> Regions, List<Algorithm> Bodies) Deferred(Algorithm root)
    {
        var regions = new List<DeferredModuleRegion>();
        Walk([root], enterPublishedBodies: true, declaration: null, regions.Add);
        var bodies = new List<Algorithm>();
        foreach (var region in regions)
        {
            if (region.TryGetMaterialized(out var body))
                bodies.Add(body);
        }

        return (regions, bodies);
    }

    /// <summary>
    /// Republishes one declaration's capture positions IN PLACE: no API replaces the body a region published, and a
    /// <c>with</c> copy cannot reach a declaration an expression holds. Every test processes its own source, and the front
    /// end keeps no tree across operations, so nothing outside the test observes the change.
    /// </summary>
    private static void Republish(Property declaration, params string[] captures)
        => typeof(Property).GetProperty(nameof(Property.CaptureRequirements),
                System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.NonPublic)!
            .SetValue(declaration, captures.Select(Capture).ToArray());

    /// <summary>
    /// The inputs that load an in-memory module, with what stages 8 and 9 reach from each. A family of two load-bearing
    /// clauses: one selected, one untaken, and the untaken one's module never requested. A module with a deferred family of
    /// its own, selected inside the published body. Declarations held by call arguments and output rows, in the branch and
    /// in a module. Refused selections: an enclosing parameter the module would receive implicitly, a load cycle and invalid
    /// module source (a missing module stays untaken and is never requested). A recovery tree: checked provisionally, never
    /// selected. Modules loaded eagerly, one with a deferred family. Clean, selectable load-bearing clause families
    /// (<see cref="ClauseFamilySeeds"/>): one published branch, a published body that declares captures, a <c>load</c>
    /// holder, two published branches of one family, and published bodies that hold a load-bearing family of their own,
    /// written in the input and, one level further in, in a module. The last seed is in the corpus a default frontend
    /// campaign starts from.
    /// </summary>
    public static TheoryData<string, string, string> ModuleSeeds => new()
    {
        { "FrontendTestcases", "md_selected_untaken", "selectable: 2 region(s), 1 materialized, 0 refused, 1 untaken; requested [n.kat], 0 eagerly" },
        { "FrontendTestcases", "md_nested", "selectable: 2 region(s), 2 materialized, 0 refused, 0 untaken; requested [d.kat, a.kat], 0 eagerly" },
        { "FrontendTestcases", "md_expression_held", "selectable: 2 region(s), 1 materialized, 0 refused, 1 untaken; requested [a.kat, e.kat], 0 eagerly" },
        { "FrontendTestcases", "md_refused_forwarding", "selectable: 1 region(s), 0 materialized, 1 refused, 0 untaken; requested [y.kat], 0 eagerly" },
        { "FrontendTestcases", "md_refused_loads", "selectable: 3 region(s), 0 materialized, 2 refused, 1 untaken; requested [cycle.kat, bad.kat], 0 eagerly" },
        { "FrontendTestcases", "md_recovery", "recovery: 1 region(s), 0 materialized, 0 refused, 1 untaken; requested [], 0 eagerly" },
        { "FrontendTestcases", "md_eager_modules", "selectable: 1 region(s), 1 materialized, 0 refused, 0 untaken; requested [e.kat, d.kat, a.kat], 2 eagerly" },
        { "FrontendTestcases", "mc_value", "selectable: 1 region(s), 1 materialized, 0 refused, 0 untaken; requested [a.kat], 0 eagerly" },
        { "FrontendTestcases", "mc_capture", "selectable: 1 region(s), 1 materialized, 0 refused, 0 untaken; requested [a.kat], 0 eagerly" },
        { "FrontendTestcases", "mc_load_holder", "selectable: 1 region(s), 1 materialized, 0 refused, 0 untaken; requested [f.kat], 0 eagerly" },
        { "FrontendTestcases", "mc_alternating", "selectable: 3 region(s), 2 materialized, 0 refused, 1 untaken; requested [a.kat, f.kat], 0 eagerly" },
        { "FrontendTestcases", "mc_nested_root", "selectable: 2 region(s), 2 materialized, 0 refused, 0 untaken; requested [a.kat, f.kat], 0 eagerly" },
        { "FrontendTestcases", "mc_nested_module", "selectable: 3 region(s), 3 materialized, 0 refused, 0 untaken; requested [a.kat, d.kat], 0 eagerly" },
        { "Testcases", "clause_load_branch", "selectable: 3 region(s), 2 materialized, 0 refused, 1 untaken; requested [d.kat, a.kat], 0 eagerly" },
    };

    /// <summary>
    /// Each seed reaches stages 8 and 9 through the campaign's entry and stops at the expected fetch and materialization
    /// boundaries. An independent walk then finds the regions and published bodies the stages counted: every untaken
    /// region without an attempt, every refused one with one attempt and no body, and no consumer still waiting. The
    /// provisional check read every capture of the eager tree, placeholders as stored, and the final check every capture
    /// of that tree and the published bodies. None is negative.
    /// </summary>
    [Theory]
    [MemberData(nameof(ModuleSeeds))]
    public void TheModuleSeeds_ReachBothStages_AtTheExpectedFetchBoundaries(string directory, string seed, string expected)
    {
        var report = RunStages(SeedText(directory, seed));
        Assert.Equal(expected, Describe(report));
        AssertTheIndependentWalkAgrees(report);
    }

    /// <summary>
    /// The independent walk finds the regions and published bodies the stages counted: every untaken region without an
    /// attempt, every refused one with one attempt and no body, no consumer still waiting, and every capture of the eager
    /// tree and the published bodies, none of them negative. Shared with the reconstructed manifest examples
    /// (<see cref="ModuleClauseFamilyTests.TheManifestExamples_RebuildAndReplayInSelectionOrder"/>).
    /// </summary>
    internal static void AssertTheIndependentWalkAgrees(FrontEndModuleReport report)
    {
        Assert.Equal(report.Regions, report.Selected + report.Untaken);
        Assert.Equal(report.Selected, report.Materialized + report.Refused);

        var (regions, bodies) = Deferred(report.Root);
        Assert.Equal(report.Regions, regions.Count);
        Assert.Equal(report.Materialized, bodies.Count);
        Assert.Equal(report.Untaken, regions.Count(region => region.MaterializationAttempts == 0 && !region.IsMaterialized));
        Assert.Equal(report.Refused, regions.Count(region => region.MaterializationAttempts == 1 && !region.IsMaterialized));
        Assert.Equal(report.Materialized, regions.Count(region => region.MaterializationAttempts == 1 && region.IsMaterialized));
        Assert.All(regions, region => Assert.Equal(0, region.InFlightConsumers));

        Assert.Equal(PublishedCaptures(report.Root).Count, report.ProvisionalCaptures);
        var all = PublishedCaptures([report.Root, .. bodies]);
        Assert.Equal(all.Count, report.FinalCaptures);
        Assert.DoesNotContain(all, capture => capture.Contains("@-", StringComparison.Ordinal));
    }

    /// <summary>
    /// Every region a selection published, as "depth origin": depth 0 in the eager tree and d + 1 inside a body published at
    /// depth d; origin "input" for a region written in the input, otherwise the module whose text holds it. By the
    /// independent walk, each region once.
    /// </summary>
    internal static List<string> PublishedRegions(Algorithm root)
    {
        var published = new List<string>();
        var seen = new HashSet<DeferredModuleRegion>(ReferenceEqualityComparer.Instance);
        List<Algorithm> level = [root];
        for (var depth = 0; level.Count > 0; depth++)
        {
            var regions = new List<DeferredModuleRegion>();
            Walk(level, enterPublishedBodies: false, declaration: null, regions.Add);
            level = [];
            foreach (var region in regions)
            {
                if (!seen.Add(region) || !region.TryGetMaterialized(out var body))
                    continue;
                published.Add($"{depth} {(region.ImportChain.IsEmpty ? "input" : Short(region.ImportChain[^1]))}");
                level.Add(body);
            }
        }

        published.Sort(StringComparer.Ordinal);
        return published;
    }

    /// <summary>
    /// THE CLAUSE-FAMILY SEEDS (<c>mc_*</c>), with the value an evaluation gives and every region their selections publish.
    /// Two publish inside a published body: <c>mc_nested_root</c> a family written in the input, and <c>mc_nested_module</c>
    /// one more level down, the family of <c>d.kat</c> (depth 2).
    /// </summary>
    public static TheoryData<string, string, string[]> ClauseFamilySeeds => new()
    {
        { "mc_value", "2", ["0 input"] },
        { "mc_capture", "7", ["0 input"] },
        { "mc_load_holder", "3", ["0 input"] },
        { "mc_alternating", "4", ["0 input", "0 input"] },
        { "mc_nested_root", "3", ["0 input", "1 input"] },
        { "mc_nested_module", "2", ["0 input", "1 input", "2 d.kat"] },
    };

    /// <summary>
    /// The clause-family seeds are CLEAN and SELECTABLE, so a campaign starts from inputs whose branches stage 9 selects.
    /// Without a downloader each reports unavailable loads and nothing else. With the in-memory modules the front end
    /// reports nothing, no selection is refused, exactly the listed regions publish a body, and an evaluation gives a value
    /// requesting exactly what the stages requested.
    /// </summary>
    [Theory]
    [MemberData(nameof(ClauseFamilySeeds))]
    public async Task TheClauseFamilySeeds_AreCleanAndSelectable_AndPublishAtTheirDepths(string seed, string value, string[] published)
    {
        var source = SeedText("FrontendTestcases", seed);
        var withoutModules = FrontEndPipeline.Process(source);
        Assert.NotEmpty(withoutModules.Diagnostics);
        Assert.All(withoutModules.Diagnostics, diagnostic => Assert.Equal(DiagnosticCode.LoadElaborationUnavailable, diagnostic.Code));

        var options = new RunOptions
        {
            DownloadCode = new FrontEndModuleDownloader().Download,
            SourceProcessingLimits = FrontEndModuleStage.Limits,
        };
        var withModules = await FrontEndPipeline.ProcessAsync(source, options);
        Assert.Empty(withModules.Diagnostics);
        Assert.True(withModules.HasDeferredModuleRegions);

        var report = RunStages(source);
        Assert.True(report.Selectable);
        Assert.Equal(0, report.Refused);
        Assert.Equal(published, PublishedRegions(report.Root));

        var downloader = new FrontEndModuleDownloader();
        var run = await KatLangEngine.RunAsync(source, new RunOptions
        {
            DownloadCode = downloader.Download,
            SourceProcessingLimits = FrontEndModuleStage.Limits,
        });
        Assert.Equal(value, Assert.IsType<RunResult.Success>(run).ToDisplayString());
        Assert.Equal(report.Requested, downloader.Log);
    }

    /// <summary>
    /// Every tracked seed that names an in-memory module is a row of <see cref="ModuleSeeds"/>, so none goes unchecked.
    /// </summary>
    [Fact]
    public void EverySeedNamingAnInMemoryModule_IsListed()
    {
        var onDisk = new[] { "FrontendTestcases", "Testcases" }
            .SelectMany(directory => Directory.EnumerateFiles(FuzzPath(directory))
                .Where(file => File.ReadAllText(file).Contains(FrontEndModules.Prefix, StringComparison.Ordinal))
                .Select(file => $"{directory}/{Path.GetFileName(file)}"))
            .Order(StringComparer.Ordinal);
        var listed = ModuleSeeds.Select(row => $"{row[0]}/{row[1]}").Order(StringComparer.Ordinal);
        Assert.Equal(onDisk, listed);
    }

    /// <summary>
    /// Stages 8 and 9 run only for a source whose no-download front end kept a load directive: a load-free source, and
    /// one whose <c>load</c> and module URL sit in a string and a comment, end at stage 7.
    /// </summary>
    [Theory]
    [InlineData(Enclosing)]
    [InlineData("A = 'load(x)' # open 'https://katlang.org/fuzz/a.kat'\nA\n")]
    public void ASourceWithoutALoadDirective_SkipsStages8And9(string source)
    {
        var phase = FrontEndPhase.RawParse;
        FrontEndInvariants.Run(source, ref phase, out var modules);
        Assert.Null(modules);
        Assert.Equal(FrontEndPhase.WrapperParity, phase);
    }

    /// <summary>
    /// A selection is the call an evaluation makes on selecting the branch. Evaluating the same source with the same
    /// downloader requests the stages' modules first, in the same order. Where the program also takes the branch the
    /// stages left untaken, it then requests that branch's module, once.
    /// </summary>
    [Theory]
    [InlineData("md_nested", "2", new[] { "d.kat", "a.kat" })]
    [InlineData("md_selected_untaken", "11", new[] { "n.kat", "f.kat" })]
    public async Task AnEvaluation_RequestsWhatTheStagesSelectionsRequest(string seed, string value, string[] requested)
    {
        var source = SeedText("FrontendTestcases", seed);
        var report = RunStages(source);
        var downloader = new FrontEndModuleDownloader();
        var run = await KatLangEngine.RunAsync(source, new RunOptions
        {
            DownloadCode = downloader.Download,
            SourceProcessingLimits = FrontEndModuleStage.Limits,
        });

        Assert.Equal(value, Assert.IsType<RunResult.Success>(run).ToDisplayString());
        Assert.Equal(requested, downloader.Log.Select(Short));
        Assert.Equal(report.Requested, downloader.Log.Take(report.Requested.Count));
    }

    /// <summary>
    /// The in-memory modules are a frozen table: every URL is <c>https</c> under the default allowed host and named in the
    /// libFuzzer dictionary, a request returns the same text every time and is logged, and any other URL fails like a
    /// missing file. Nothing else is read.
    /// </summary>
    [Fact]
    public async Task TheInMemoryModules_AreFrozenOfflineAndInTheDictionary()
    {
        var dictionary = File.ReadAllText(Path.Combine(RepoRoot.Find(), "dotnet", "fuzz", "katlang.dict"));
        foreach (var (url, text) in FrontEndModules.Sources)
        {
            var uri = new Uri(url);
            Assert.Equal(Uri.UriSchemeHttps, uri.Scheme);
            Assert.Equal("katlang.org", uri.Host);
            Assert.StartsWith(FrontEndModules.Prefix, url, StringComparison.Ordinal);
            Assert.Contains($"=\"'{url}'\"", dictionary, StringComparison.Ordinal);

            var downloader = new FrontEndModuleDownloader();
            var first = downloader.Download(url, CancellationToken.None);
            var second = downloader.Download(url, CancellationToken.None);
            Assert.True(first.IsCompletedSuccessfully);
            Assert.True(second.IsCompletedSuccessfully);
            Assert.Same(text, await first);
            Assert.Same(text, await second);
            Assert.Equal([url, url], downloader.Log);
        }

        var missing = new FrontEndModuleDownloader();
        var refused = missing.Download(Url("missing.kat"), CancellationToken.None);
        Assert.True(refused.IsFaulted);
        await Assert.ThrowsAsync<KeyNotFoundException>(async () => await refused);
        Assert.Equal([Url("missing.kat")], missing.Log);
    }

    /// <summary>
    /// One input requests at most the stages' module count, however many modules it names: forty eager opens of unknown
    /// modules end after sixteen requests, and the refusals leave a recovery tree with nothing to select.
    /// </summary>
    [Fact]
    public void OneInput_RequestsAtMostTheStagesModuleCount()
    {
        var targets = string.Join(", ", Enumerable.Range(0, 40).Select(i => $"'{Url($"m{i:00}.kat")}'"));
        var report = RunStages($"open {targets}\n1\n");
        Assert.Equal(16, FrontEndModuleStage.Limits.MaxModuleCount);
        Assert.Equal(FrontEndModuleStage.Limits.MaxModuleCount, report.Requested.Count);
        Assert.Equal(report.Requested.Count, report.EagerRequests);
        Assert.False(report.Selectable);
        Assert.Equal(0, report.Regions);
    }

    [Fact]
    public void ManySelectableBranches_StopAtFourSelections_AndShareTheDownload()
    {
        var clauses = Enumerable.Range(0, 12).Select(i => $"F({i}) = {{\n  open '{Url("a.kat")}'\n  A\n}}");
        var report = RunStages(string.Join("\n", clauses) + "\nF(0)\n");

        Assert.True(report.Selectable);
        Assert.Equal(12, report.Regions);
        Assert.Equal(4, report.Materialized);
        Assert.Equal(0, report.Refused);
        Assert.Equal(8, report.Untaken);
        Assert.Equal(0, report.EagerRequests);
        Assert.Equal([Url("a.kat")], report.Requested);
    }

    /// <summary>
    /// The stages replay from the bytes alone: two runs over one seed request the same modules in the same order, select
    /// the same branches and publish trees with the same requirement metadata.
    /// </summary>
    [Fact]
    public void TheStages_ReplayFromTheBytesAlone()
    {
        var source = SeedText("FrontendTestcases", "md_expression_held");
        var first = RunStages(source);
        var second = RunStages(source);
        Assert.Equal(Describe(first), Describe(second));
        Assert.Equal((first.ProvisionalCaptures, first.FinalCaptures), (second.ProvisionalCaptures, second.FinalCaptures));
        Assert.Equal(FrontEndMemoryProbe.RequirementFingerprint(first.Root), FrontEndMemoryProbe.RequirementFingerprint(second.Root));
        Assert.Equal(
            Deferred(first.Root).Bodies.Select(FrontEndMemoryProbe.RequirementFingerprint),
            Deferred(second.Root).Bodies.Select(FrontEndMemoryProbe.RequirementFingerprint));
    }

    // ── A negative depth in any visited tree ────────────────────────────────

    /// <summary>
    /// Declarations in every kind of tree the stages check: <c>-1</c> is the eager tree with placeholders as stored, and
    /// <c>i &gt;= 0</c> the i-th body the independent walk finds published.
    /// </summary>
    public static TheoryData<string, string, int> VisitedDeclarations => new()
    {
        { "md_expression_held", "R", -1 },  // a call argument in the untaken branch's provisional body
        { "md_expression_held", "S", -1 },  // an output row in the untaken branch's provisional body
        { "md_expression_held", "U", -1 },  // the selected branch's placeholder, which stays in the eager tree
        { "md_expression_held", "U", 0 },   // a call argument in the body the selection published
        { "md_expression_held", "V", 0 },   // an output row in that body
        { "md_expression_held", "P", 0 },   // a loaded module's output row inside that body
        { "md_expression_held", "Q", 0 },   // a loaded module's call argument inside that body
        { "md_nested", "Z", 1 },            // the body published inside a published body
        { "md_eager_modules", "Q", -1 },    // a module's call argument spliced by the eager front end
        { "md_recovery", "W", -1 },         // the untaken branch of a recovery tree
        { "mc_capture", "Z", 0 },           // a published body's capture of the clause binder and the host's parameter
        { "mc_nested_root", "W", 1 },       // a body published inside a published body, both written in the input
    };

    /// <summary>
    /// A negative depth on any declaration the stages visit fails the invariant: the whole tree's check, which is the final
    /// check of stage 9, and, inside a published body, that body's own check. Before the change the tree passes with the
    /// count the stages read.
    /// </summary>
    [Theory]
    [MemberData(nameof(VisitedDeclarations))]
    public void ANegativeDepth_InAnyTreeTheModuleStagesVisit_FailsTheInvariant(string seed, string name, int tree)
    {
        var report = RunStages(SeedText("FrontendTestcases", seed));
        var bodies = Deferred(report.Root).Bodies;
        var holder = tree < 0 ? report.Root : bodies[tree];
        var declaration = Assert.Single(Declarations(holder), property => property.Name == name);
        Assert.Equal(report.FinalCaptures, FrontEndInvariants.CheckCaptureOwnerDepths(report.Root, "module frontend after selection"));

        Republish(declaration, [.. Captures(declaration), "ghost@-1"]);

        var error = Assert.Throws<FrontEndInvariantException>(
            () => FrontEndInvariants.CheckCaptureOwnerDepths(report.Root, "module frontend after selection"));
        Assert.StartsWith(
            $"module frontend after selection tree publishes a capture requirement with no reachable owner: property '{name}'",
            error.Message);
        Assert.Contains("requires 'ghost' at owner depth -1 (published captures: ", error.Message);
        if (tree >= 0)
        {
            error = Assert.Throws<FrontEndInvariantException>(
                () => FrontEndInvariants.CheckCaptureOwnerDepths(bodies[tree], "materialized branch body"));
            Assert.StartsWith($"materialized branch body tree publishes a capture requirement with no reachable owner: property '{name}'", error.Message);
        }
    }

    /// <summary>
    /// Without modules, too: a declaration an output row holds and one a call argument holds publish a capture the walk
    /// reads, and a negative depth on either fails the check of the frontend tree.
    /// </summary>
    [Theory]
    [InlineData(OutputRowBlock)]
    [InlineData(CallArgumentBlock)]
    public void ANegativeDepth_OnADeclarationAnExpressionHolds_FailsTheInvariant(string source)
    {
        var root = SourceProvenance.ParseValid(source).Root;
        var declaration = Assert.Single(Declarations(root), property => property.Name == "P");
        Assert.Equal(["x@1"], Captures(declaration));
        Assert.Equal(1, AssertPasses(root));

        Republish(declaration, "x@1", "ghost@-1");

        var error = Assert.Throws<FrontEndInvariantException>(() => FrontEndInvariants.CheckCaptureOwnerDepths(root, "frontend"));
        Assert.Contains("property 'P' declared at ", error.Message);
        Assert.Contains("requires 'ghost' at owner depth -1 (published captures: x@1, ghost@-1).", error.Message);
    }

    /// <summary>
    /// NON-NEGATIVE IS ALL THE INVARIANT ASKS. <c>U</c>, declared in the block <c>Keep</c> receives inside the selected
    /// branch, requires <c>Host</c>'s <c>y</c> three levels out. Republished at its own level or the branch body's, neither
    /// of which binds a <c>y</c>, or past the outermost level of the chain, it passes with the same count read: which level
    /// binds a name is exposure semantics, pinned by <see cref="ExposureConsultedLevelLandingTests"/>,
    /// <c>ExposureCheckSiteTests</c> and the census, not by this invariant. Only a negative depth fails it.
    /// </summary>
    [Fact]
    public void ANonNegativeDepth_Passes_WhicheverLevelItNames()
    {
        var report = RunStages(SeedText("FrontendTestcases", "md_expression_held"));
        var body = Assert.Single(Deferred(report.Root).Bodies);
        var declaration = Assert.Single(Declarations(body), property => property.Name == "U");
        Assert.Equal(["y@3"], Captures(declaration));
        var read = FrontEndInvariants.CheckCaptureOwnerDepths(report.Root, "module frontend after selection");
        Assert.Equal(report.FinalCaptures, read);

        foreach (var depth in new[] { 0, 1, 63 })
        {
            Republish(declaration, $"y@{depth}");
            Assert.Equal(read, FrontEndInvariants.CheckCaptureOwnerDepths(report.Root, "module frontend after selection"));
        }

        Republish(declaration, "y@-1");
        var error = Assert.Throws<FrontEndInvariantException>(
            () => FrontEndInvariants.CheckCaptureOwnerDepths(report.Root, "module frontend after selection"));
        Assert.Contains("property 'U' declared at ", error.Message);
        Assert.Contains("requires 'y' at owner depth -1 (published captures: y@-1).", error.Message);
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
    /// The frontend seed corpus holds the minimized input, the clean program of its shape, a small program of valid depths
    /// and the re-entry shape whose reader outside the consulted level is written in an output row's block (the witness
    /// that the consulted level's landing is still needed), so a campaign starts from the defect's neighborhood. Each seed
    /// is the text these tests use and passes.
    /// </summary>
    [Theory]
    [InlineData("px_consulted_level_reader")]
    [InlineData("px_consulted_level_clean")]
    [InlineData("px_consulted_level_reentry")]
    [InlineData("px_capture_depths")]
    public void TheTrackedSeeds_AreTheWitnesses_AndPassEveryStage(string seed)
    {
        var expected = seed switch
        {
            "px_consulted_level_reader" => Landing.MinimizedInput,
            "px_consulted_level_clean" => Landing.Clean("P.X + L(3)"),
            "px_consulted_level_reentry" => Landing.ReentryShape("row reader"),
            _ => Enclosing,
        };
        var path = Path.Combine(RepoRoot.Find(), "dotnet", "fuzz", "KatLang.ParserFuzz", "FrontendTestcases", seed);
        // UTF-8, as the byte targets decode their input (Program.DecodeSource).
        var source = System.Text.Encoding.UTF8.GetString(File.ReadAllBytes(path));
        Assert.Equal(expected.ReplaceLineEndings("\n"), source.ReplaceLineEndings("\n"));
        FrontEndInvariants.Check(source);
    }
}
