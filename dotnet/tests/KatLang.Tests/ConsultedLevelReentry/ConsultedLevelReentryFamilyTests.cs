using System.Globalization;
using System.Text;
using KatLang.ParserFuzz;
using static KatLang.ParserFuzz.ConsultedLevelReentryFamily;

namespace KatLang.Tests;

using Landing = ExposureConsultedLevelLandingTests;

/// <summary>
/// The consulted-level re-entry family (<see cref="ConsultedLevelReentryFamily"/>; THE CONSULTED LEVEL IS A LANDING,
/// <c>docs/design/language-rules/evaluator-and-hosting.md</c>): 27 generated programs in which a reader inside <c>L</c>
/// selects <c>L</c>'s member <c>D</c> through <c>L</c>'s name or a transparent alias and a later reader selects it from
/// outside, each with a control whose binding is owned at an outer level. The frontend fuzz seed
/// <c>px_consulted_level_reentry</c> is one case, verbatim (<see cref="FrontEndCaptureOwnerDepthInvariantTests"/> keeps
/// the seed file itself).
///
/// <para><b>Admission</b> (every case): the frontend fuzz target's applicable checks pass, the program parses
/// without diagnostics, every settlement share mode publishes the unshared settlement's metadata with no requirement
/// that no level of its chain can supply (<see cref="ExposureConsultedLevelLandingTests"/>'s harness), and C#'s
/// classification of every declaration, those written inside expressions included, is the constructed one. Both
/// engines return the constructed value.</para>
///
/// <para><b>Lean.</b> <c>lean/CoreTests/ConsultedLevelReentryFamily.lean</c> holds each case's unmodified front-end tree
/// and requires Lean's own derivation (<c>derivedExposures</c>, from the tree with its carried metadata erased) to state
/// the constructed classification of every declaration. <c>MayCaptureCallsLeanArtifactTests</c> lists the same trees, so
/// the Q-59 comparison with C#'s carried metadata and its three controls run on them in
/// <c>lean/KatLangArityLaws/ExposureJudgmentCorpus.lean</c>.</para>
///
/// <para><b>What the suite cannot show</b>: that the landing is what the re-entry cases depend on. That needs a build
/// without it, which is a scratch experiment (<c>docs/design/differential-observations.md</c>, "Consulted-level
/// re-entry family", records the receipts): there every re-entry case published <c>z@-1</c> on its outside reader in
/// production and ExactBoundOwners, and no control changed.</para>
/// </summary>
public sealed class ConsultedLevelReentryFamilyTests
{
    private const string ArtifactPath = "lean/CoreTests/ConsultedLevelReentryFamily.lean";
    private const string SeedId = "clr/root-level/name-member/row-name";

    public static TheoryData<string> CaseIds()
    {
        var data = new TheoryData<string>();
        foreach (var reentryCase in Cases)
            data.Add(reentryCase.Id);
        return data;
    }

    private static ConsultedLevelReentryCase CaseById(string id) => Cases.Single(reentryCase => reentryCase.Id == id);

    // ── The family ──────────────────────────────────────────────────────────

    /// <summary>
    /// The family's shape: every (route, inside reader, outside reader) once among the re-entry cases, each binding and
    /// the outside alias spread over the levels of every other factor, and one control per re-entry case that differs
    /// from it in the binding alone.
    /// </summary>
    [Fact]
    public void TheFamily_TakesEveryShapeOnce_WithOneOuterBindingControlEach()
    {
        Assert.Equal(54, Cases.Count);
        Assert.Equal(Cases.Count, Cases.Select(static c => c.Id).Distinct(StringComparer.Ordinal).Count());
        Assert.Equal(Cases.Count, Cases.Select(static c => c.LeanName).Distinct(StringComparer.Ordinal).Count());
        Assert.Equal(Cases.Count, Cases.Select(static c => c.Source).Distinct(StringComparer.Ordinal).Count());

        var reentry = Cases.Where(static c => !c.IsControl).ToList();
        var controls = Cases.Where(static c => c.IsControl).ToList();
        Assert.Equal(27, reentry.Count);
        Assert.Equal(27, reentry.Select(static c => (c.Route, c.Inside, c.Outside)).Distinct().Count());
        Assert.All(reentry, static c => Assert.True(c.ReadsLevelBinder));
        foreach (var binding in new[] { Binding.RootLevel, Binding.WrappedLevel, Binding.WrappedBoth })
        {
            var ofBinding = reentry.Where(c => c.Binding == binding).ToList();
            Assert.Equal(9, ofBinding.Count);
            foreach (var route in Enum.GetValues<Route>())
                Assert.Equal(3, ofBinding.Count(c => c.Route == route));
            foreach (var inside in Enum.GetValues<InsideReader>())
                Assert.Equal(3, ofBinding.Count(c => c.Inside == inside));
            foreach (var outside in Enum.GetValues<OutsideReader>())
                Assert.Equal(3, ofBinding.Count(c => c.Outside == outside));
            Assert.Equal(3, ofBinding.Count(static c => c.OutsideRoute == OutsideRoute.Alias));
        }

        foreach (var route in Enum.GetValues<Route>())
            Assert.Equal(3, reentry.Count(c => c.Route == route && c.OutsideRoute == OutsideRoute.Alias));
        foreach (var inside in Enum.GetValues<InsideReader>())
            Assert.Equal(3, reentry.Count(c => c.Inside == inside && c.OutsideRoute == OutsideRoute.Alias));
        foreach (var outside in Enum.GetValues<OutsideReader>())
            Assert.Equal(3, reentry.Count(c => c.Outside == outside && c.OutsideRoute == OutsideRoute.Alias));

        Assert.Equal(27, controls.Count);
        Assert.All(controls, static c => Assert.False(c.ReadsLevelBinder));
        Assert.Equal(
            reentry.Select(static c => c with { Binding = Binding.WrappedOuter }),
            controls);
    }

    /// <summary>
    /// The seed is kept and is one case: the tracked frontend seed's text is exactly the re-entry case whose factors
    /// are all at their first level, which is the landing tests' row-reader shape. Every other case is a different
    /// program to the front end: no two cases publish the same parse and requirement fingerprints, and the readers the
    /// landing protects sit at six different positions, reached through three inside routes and three holders.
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

        var metadata = Cases.Select(static c => Landing.Parse(c.Source, PropertyExposureResolver.SettlementShareMode.Footprint).Metadata).ToList();
        Assert.Equal(Cases.Count, metadata.Distinct(StringComparer.Ordinal).Count());

        var protectedReaders = Cases.Where(static c => !c.IsControl)
            .Select(static c => string.Join("/", c.ExpectedDeclarations.Single(d => d.Name == "X").Path))
            .Distinct(StringComparer.Ordinal)
            .Order(StringComparer.Ordinal)
            .ToList();
        Assert.Equal(["#/#/X", "#/M/#/X", "#/M/P/R/X", "#/M/P/X", "#/P/R/X", "#/P/X"], protectedReaders);
    }

    // ── Admission ───────────────────────────────────────────────────────────

    /// <summary>
    /// Every case passes the frontend target, parses cleanly, publishes the unshared settlement in every share mode with
    /// nothing unsupplied, and publishes the constructed classification of every declaration: the outside reader never
    /// requires <c>L</c>'s <c>z</c>, and keeps <c>m</c> when <c>M</c> binds it.
    /// </summary>
    [Theory]
    [MemberData(nameof(CaseIds))]
    public void EveryCase_IsAdmitted_AndPublishesTheConstructedClassification(string id)
    {
        var reentryCase = CaseById(id);
        FrontEndInvariants.Check(reentryCase.Source);
        var published = Landing.AssertEveryModeIsTheUnsharedSettlement(reentryCase.Source);
        Assert.Empty(published.Diagnostics);

        // Compare in written order. Elaboration can reorder declarations, and two aliases named A can have different owners.
        var expected = reentryCase.ExpectedDeclarations.Select(static d => Describe(d.Name, d.Requirements));
        var walker = new ClassificationWalker();
        walker.VisitAlgorithm(published.Root);
        Assert.Equal(expected, walker.Declarations.Values);
    }

    /// <summary>Both engines and the async twin return the constructed value of every case.</summary>
    [Theory]
    [MemberData(nameof(CaseIds))]
    public async Task EveryCase_RunsToTheConstructedValue_OnBothEngines(string id)
    {
        var reentryCase = CaseById(id);
        foreach (var result in await Landing.BothEngines(reentryCase.Source))
            Assert.Equal(reentryCase.ExpectedValue, Landing.Outcome(result));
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
    /// The generated Lean module holds, for every case, the encoding of the SAME elaborated tree C# published, with a
    /// guard written from the constructed classification — the expectation C# is checked against above, never an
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

    /// <summary>One derivation guard per case and the count guard; every constructed declaration is in its case's guard.</summary>
    [Fact]
    public void GeneratedLeanModule_GuardsEveryDeclarationOfEveryCase()
    {
        var module = GenerateLeanModule();
        Assert.Equal(Cases.Count + 1, module.Split('\n').Count(static line => line.StartsWith("#guard ", StringComparison.Ordinal)));
        Assert.All(Cases, reentryCase =>
        {
            var guard = Guard(reentryCase);
            Assert.Contains(guard, module, StringComparison.Ordinal);
            Assert.Equal(reentryCase.ExpectedDeclarations.Count, guard.Split('\n').Count(static line => line.StartsWith("    ", StringComparison.Ordinal)));
        });
    }

    private static string GenerateLeanModule()
    {
        var reentry = Cases.Count(static c => !c.IsControl);
        var builder = new StringBuilder();
        builder.Append(string.Create(CultureInfo.InvariantCulture, $$"""
            import KatLang
            import CoreTests.ExposureJudgment

            /-!
            GENERATED by ConsultedLevelReentryFamilyTests from ConsultedLevelReentryFamily: never edit by hand.
            Regenerate with KATLANG_REGENERATE_CONSULTED_LEVEL_REENTRY_FAMILY=1 and the filter
            ConsultedLevelReentryFamilyTests.GeneratedLeanModule, then build CoreTests and KatLangArityLaws.

            THE CONSULTED-LEVEL RE-ENTRY FAMILY. `L(z)` opens `T.U`, and `U`, declared in `L`'s member `T`, reads a
            binding by its bare name. A reader inside `L` selects `L`'s member `D` through `L`'s name or a transparent
            alias `A = L`, written as `B`'s value or in a block held by a call argument or a list item, and a later
            reader outside `L` selects `D` from an output row's block, a sibling's member or a member one level further
            down. In the {{reentry}} re-entry cases the binding is `L`'s own `z` (alone or beside an enclosing `m`), and
            every inside route, inside holder and outside reader occur together once; each has a control in which the
            binding is owned at an outer level (`m` alone). The frontend fuzz seed `px_consulted_level_reentry` is the
            case `{{SeedId}}`, verbatim.

            Generated {{Cases.Count}}, admitted {{Cases.Count}}, checked {{Cases.Count}}. Every case passes the frontend
            fuzz target, parses without diagnostics, publishes the unshared settlement's metadata in every share mode
            with no unsupplied requirement, and publishes the constructed classification of every declaration on the
            C# side. Each tree below is that unmodified front-end tree (LeanAstEncoder), and each guard requires Lean's
            own derivation (`derivedExposures`, which erases the carried metadata) to state the same constructed
            classification of every declaration: exported or local-only, the required names and the owner positions.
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


            """).ReplaceLineEndings("\n"));

        foreach (var reentryCase in Cases)
        {
            builder.Append(CultureInfo.InvariantCulture, $"-- {reentryCase.Id}\n");
            foreach (var line in reentryCase.Source.TrimEnd('\n').Split('\n'))
                builder.Append("--   ").Append(line).Append('\n');
            var root = SourceProvenance.ParseValid(reentryCase.Source).Root;
            builder.Append(CultureInfo.InvariantCulture, $"def {reentryCase.LeanName} : Expr :=\n  {LeanAstEncoder.EncodeProgram(root)}\n");
            builder.Append(Guard(reentryCase)).Append('\n');
        }

        SemanticExplorerLeanArtifactTests.AppendCountGuard(builder, "familyCaseIds", [.. Cases.Select(static c => c.Id)], 54,
            "The generated cases: every inside route, inside holder and outside reader of the re-entry cases, then their outer-binding controls.");
        builder.Append("end ConsultedLevelReentryFamily\n");
        return builder.ToString();
    }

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
