using System.Globalization;
using System.Security.Cryptography;
using System.Text;
using KatLang.ParserFuzz;
using KatLang.TestInfrastructure;

namespace KatLang.Tests;

using Family = ModuleClauseFamily;
using Owner = FrontEndCaptureOwnerDepthInvariantTests;

/// <summary>
/// THE MODULE CLAUSE FAMILY (<see cref="ModuleClauseFamily"/>; <c>dotnet/fuzz/README.md</c>, Deferred branches; harness
/// only, no production or Lean rule): 25 generated frontend inputs whose load-bearing clause branches stages 8 and 9 of
/// the frontend fuzz target select and publish at constructed depths and origins. 19 publishing cases cross the depth-0
/// lead with what its selected body nests, down to a depth-3 publication, and rotate the captures of the deepest
/// declaration. 6 mixed cases keep, as clean programs, the six outcomes of the 2026-12-02 campaigns that published one
/// body and had another selection refused.
///
/// <para>Every case is checked against what the stages and an evaluation reach. With the modules served its front end
/// reports nothing. The stage report and the independent walk of <see cref="FrontEndCaptureOwnerDepthInvariantTests"/>
/// find the constructed regions, publications, refusals and requests. The deepest published declaration holds the
/// constructed captures. An evaluation returns the constructed value or fails with the refusal, requesting a prefix of
/// what the stages requested. The replay path (<c>frontend-clause-replay</c>), the seed export
/// (<c>frontend-clause-source --write</c>) and the observation of any file (<c>frontend-clause-observe</c>) are checked
/// as commands.</para>
///
/// <para>What the suite cannot show: what a campaign started from the family retains. The matched comparison with the
/// <c>mc_*</c> seeds is recorded in the README (Module clause family).</para>
///
/// <para>The 37 replay examples in <c>dotnet/fuzz/manifests/module-clause-mixed.tsv</c> each published a
/// body and had a selection refused. Their byte edits, SHA-256 and ordered observations are checked here.</para>
/// </summary>
public sealed class ModuleClauseFamilyTests
{
    // ── Harness ─────────────────────────────────────────────────────────────

    public static TheoryData<string> CaseIds()
    {
        var data = new TheoryData<string>();
        foreach (var clause in Family.Cases)
            data.Add(clause.Id);
        return data;
    }

    private static ModuleClauseCase CaseById(string id) => Family.Cases.Single(clause => clause.Id == id);

    private static RunOptions Options(FrontEndModuleDownloader downloader) => new()
    {
        DownloadCode = downloader.Download,
        SourceProcessingLimits = FrontEndModuleStage.Limits,
    };

    private static string[] Split(string joined) => joined.Length == 0 ? [] : joined.Split(", ");

    private static string[] Lines(StringWriter writer)
        => [.. writer.ToString().Split('\n', StringSplitOptions.RemoveEmptyEntries).Select(static line => line.TrimEnd('\r'))];

    /// <summary>
    /// Every region as <c>depth origin</c> by the independent walk (<see cref="FrontEndCaptureOwnerDepthInvariantTests.Walk"/>),
    /// one publication depth at a time: the published and the refused ones, sorted, and how many were never attempted.
    /// Depth 0 is the eager tree, d + 1 a body published at depth d; the origin is <c>input</c> or the module whose text
    /// holds the family.
    /// </summary>
    private static (string[] Published, string[] Refused, int Untaken) Places(Algorithm root)
    {
        var published = new List<string>();
        var refused = new List<string>();
        var untaken = 0;
        var seen = new HashSet<DeferredModuleRegion>(ReferenceEqualityComparer.Instance);
        List<Algorithm> level = [root];
        for (var depth = 0; level.Count > 0; depth++)
        {
            var regions = new List<DeferredModuleRegion>();
            Owner.Walk(level, enterPublishedBodies: false, declaration: null, regions.Add);
            level = [];
            foreach (var region in regions)
            {
                if (!seen.Add(region))
                    continue;
                var place = Family.Place(depth, region.ImportChain.IsEmpty ? "input" : Family.Short(region.ImportChain[^1]));
                if (region.TryGetMaterialized(out var body))
                {
                    published.Add(place);
                    level.Add(body);
                }
                else if (region.MaterializationAttempts == 1)
                {
                    refused.Add(place);
                }
                else
                {
                    Assert.Equal(0, region.MaterializationAttempts);
                    untaken++;
                }
            }
        }

        return ([.. published.Order(StringComparer.Ordinal)], [.. refused.Order(StringComparer.Ordinal)], untaken);
    }

    // ── The family ──────────────────────────────────────────────────────────

    /// <summary>The case ids in enumeration order: the family's stable identity, and the order every command lists.</summary>
    private static readonly string[] Ids =
    [
        "mcf/single/leaf/none",
        "mcf/single/module/own",
        "mcf/single/input/all",
        "mcf/single/input-module/none",
        "mcf/single/input-input/own",
        "mcf/single/input-alternating/all",
        "mcf/single/input-input-module/none",
        "mcf/alternating/leaf/own",
        "mcf/alternating/module/all",
        "mcf/alternating/input/none",
        "mcf/alternating/input-module/own",
        "mcf/alternating/input-input/all",
        "mcf/alternating/input-alternating/none",
        "mcf/eager-module/leaf/all",
        "mcf/eager-module/module/none",
        "mcf/eager-module/input/own",
        "mcf/eager-module/input-module/all",
        "mcf/eager-module/input-input/none",
        "mcf/eager-module/input-alternating/own",
        "mcf/mixed/sibling/invalid-url",
        "mcf/mixed/sibling/missing-module",
        "mcf/mixed/sibling/undeclared",
        "mcf/mixed/nested/invalid-url",
        "mcf/mixed/nested/missing-module",
        "mcf/mixed/nested/unforwardable",
    ];

    /// <summary>
    /// The family's shape: every lead with every nesting except the depth-3 chain under the two leads that select two
    /// depth-0 branches; the capture rotating with both, so that each lead meets each capture at least twice and each
    /// nesting offered under all three leads meets each capture once; and the six (site, cause) mixed cases on their base
    /// templates, without captures. Ids, sources and seed file names are distinct, and every source is LF text without
    /// tabs, ending in a line end.
    /// </summary>
    [Fact]
    public void TheFamily_CrossesLeadsAndNestings_RotatesCaptures_AndKeepsSixMixedCases()
    {
        Assert.Equal(Ids, Family.Cases.Select(static clause => clause.Id));
        Assert.Equal(Family.Cases.Count, Family.Cases.Select(static clause => clause.Source).Distinct(StringComparer.Ordinal).Count());
        Assert.Equal(Family.Cases.Count, Family.Cases.Select(static clause => Family.FileName(clause.Id)).Distinct(StringComparer.Ordinal).Count());
        Assert.All(Family.Cases, static clause =>
        {
            Assert.Equal(clause.Id.Replace('/', '_'), Family.FileName(clause.Id));
            Assert.StartsWith("mcf_", Family.FileName(clause.Id), StringComparison.Ordinal);
            Assert.DoesNotContain('\r', clause.Source);
            Assert.DoesNotContain('\t', clause.Source);
            Assert.EndsWith("\n", clause.Source, StringComparison.Ordinal);
        });

        var publishing = Family.Cases.Where(static clause => !clause.IsMixed).ToList();
        Assert.Equal(19, publishing.Count);
        Assert.All(publishing, static clause =>
        {
            Assert.Equal(((int)clause.Lead + (int)clause.Nest) % 3, (int)clause.Capture);
            Assert.Null(clause.Site);
            Assert.Null(clause.Cause);
        });
        foreach (var lead in Enum.GetValues<Family.Lead>())
        {
            var nests = Enum.GetValues<Family.Nest>().Where(nest => lead == Family.Lead.Single || nest != Family.Nest.InputInputModule);
            Assert.Equal(nests, publishing.Where(clause => clause.Lead == lead).Select(static clause => clause.Nest));
            foreach (var capture in Enum.GetValues<Family.Capture>())
            {
                var meetings = lead == Family.Lead.Single && capture == Family.Capture.None ? 3 : 2;
                Assert.Equal(meetings, publishing.Count(clause => clause.Lead == lead && clause.Capture == capture));
            }
        }

        foreach (var nest in Enum.GetValues<Family.Nest>().Where(static nest => nest != Family.Nest.InputInputModule))
            Assert.Equal(Enum.GetValues<Family.Capture>(), publishing.Where(clause => clause.Nest == nest).Select(static clause => clause.Capture).Order());

        var mixed = Family.Cases.Where(static clause => clause.IsMixed).ToList();
        Assert.Equal(
            Enum.GetValues<Family.RefusalSite>().SelectMany(static site => Enum.GetValues<Family.RefusalCause>().Select(cause => (site, cause))),
            mixed.Select(static clause => (clause.Site!.Value, clause.Cause!.Value)));
        Assert.All(mixed, static clause =>
        {
            var sibling = clause.Site == Family.RefusalSite.Sibling;
            Assert.Equal(sibling ? Family.Lead.Alternating : Family.Lead.Single, clause.Lead);
            Assert.Equal(sibling ? Family.Nest.Leaf : Family.Nest.Input, clause.Nest);
            Assert.Equal(Family.Capture.None, clause.Capture);
        });
    }

    // ── Selection and publication ───────────────────────────────────────────

    /// <summary>
    /// EVERY CASE against what the stages and an evaluation reach. Without a downloader its front end reports unavailable
    /// loads and nothing else; with the modules served it reports nothing and keeps deferred regions, so stage 9 selects.
    /// The stage report counts the constructed regions, publications, refusals, untaken branches and requests, and the
    /// independent walk finds every published and refused region at its constructed depth and origin, every other one
    /// never attempted and no consumer waiting. The checks read every capture the trees hold, none at a negative depth,
    /// and the deepest published declaration of a publishing case holds exactly its constructed captures. An evaluation
    /// with a fresh downloader returns the constructed value, or fails with the refusal's code, requesting what the
    /// stages requested up to that selection. The replay path observes the constructed outcome.
    /// </summary>
    [Theory]
    [MemberData(nameof(CaseIds))]
    public async Task EveryCase_IsSelectedPublishedAndRefused_WhereItIsConstructed(string id)
    {
        var clause = CaseById(id);
        var expected = clause.Expected;
        var source = clause.Source;

        var withoutModules = FrontEndPipeline.Process(source);
        Assert.NotEmpty(withoutModules.Diagnostics);
        Assert.All(withoutModules.Diagnostics, static diagnostic => Assert.Equal(DiagnosticCode.LoadElaborationUnavailable, diagnostic.Code));
        var withModules = await FrontEndPipeline.ProcessAsync(source, Options(new FrontEndModuleDownloader()));
        Assert.Empty(withModules.Diagnostics);
        Assert.True(withModules.HasDeferredModuleRegions);

        var report = Owner.RunStages(source);
        Assert.True(report.Selectable);
        Assert.Equal(expected.Regions, report.Regions);
        Assert.Equal(expected.Untaken, report.Untaken);
        Assert.Equal(Split(expected.Published).Length, report.Materialized);
        Assert.Equal(Split(expected.Refused).Length, report.Refused);
        Assert.Equal(expected.Requested, Family.Join(report.Requested.Select(Family.Short)));
        Assert.Equal(expected.EagerRequests, report.EagerRequests);

        var (regions, bodies) = Owner.Deferred(report.Root);
        Assert.Equal(report.Regions, regions.Count);
        Assert.Equal(report.Materialized, bodies.Count);
        Assert.All(regions, static region => Assert.Equal(0, region.InFlightConsumers));
        var (published, refused, untaken) = Places(report.Root);
        Assert.Equal(Split(expected.Published), published);
        Assert.Equal(Split(expected.Refused).Select(static entry => entry[..entry.LastIndexOf(' ')]), refused);
        Assert.Equal(report.Untaken, untaken);

        Assert.Equal(Owner.PublishedCaptures(report.Root).Count, report.ProvisionalCaptures);
        var captures = Owner.PublishedCaptures([report.Root, .. bodies]);
        Assert.Equal(captures.Count, report.FinalCaptures);
        Assert.DoesNotContain(captures, static capture => capture.Contains("@-", StringComparison.Ordinal));
        if (!clause.IsMixed)
        {
            var deepest = Assert.Single(bodies.SelectMany(static body => body.Properties), property => property.Name == clause.DeepestDeclaration);
            Assert.Equal(clause.DeepestCaptures, Owner.Captures(deepest).Order(StringComparer.Ordinal));
        }

        var downloader = new FrontEndModuleDownloader();
        var run = await KatLangEngine.RunAsync(source, Options(downloader));
        var evaluation = run is RunResult.Success success
            ? "value " + success.ToDisplayString()
            : "error " + Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors).Code;
        Assert.Equal(expected.Evaluation, evaluation);
        Assert.Equal(expected.EvaluationRequested, Family.Join(downloader.Log.Select(Family.Short)));
        Assert.Equal(downloader.Log, report.Requested.Take(downloader.Log.Count));

        Assert.Equal(expected, Family.Observe(source));
    }

    /// <summary>
    /// NEW SHAPES. A publication shape is the sorted multiset of the places stage 9 published in one input. The tracked
    /// seeds that name an in-memory module take six; the family's 19 publishing cases take 17. Five are shared: one body at
    /// depth 0, two (<c>mc_alternating</c>), a written family at depth 1 (<c>mc_nested_root</c>), <c>d.kat</c>'s at depth 1
    /// (<c>md_nested</c>) or below that at depth 2 (<c>mc_nested_module</c>). The twelve others are new: a third written
    /// level, two bodies of a nested family, <c>d.kat</c>'s family at depth 3, nesting under two depth-0 bodies, and the
    /// eagerly opened <c>d.kat</c>'s depth-0 body beside a written family. Two cases repeat another case's shape: under the
    /// eager lead a nested <c>open</c> of <c>d.kat</c> adds no region, since the root's splice already listed its family.
    /// </summary>
    [Fact]
    public void TheFamily_AddsTwelvePublicationShapes_ToTheTrackedSeeds()
    {
        var seeds = new HashSet<string>(StringComparer.Ordinal);
        foreach (var directory in new[] { "FrontendTestcases", "Testcases" })
        {
            foreach (var file in Directory.EnumerateFiles(Owner.FuzzPath(directory)))
            {
                var phase = FrontEndPhase.RawParse;
                var source = Owner.SeedText(directory, Path.GetFileName(file));
                FrontEndInvariants.Run(source, ref phase, out var modules);
                if (modules is { Materialized: > 0 })
                    seeds.Add(Family.Join(Owner.PublishedRegions(modules.Root)));
            }
        }
        Assert.Equal(
            ["0 d.kat", "0 input", "0 input, 0 input", "0 input, 1 d.kat", "0 input, 1 input", "0 input, 1 input, 2 d.kat"],
            seeds.Order(StringComparer.Ordinal));

        var shapes = Family.Cases.Where(static clause => !clause.IsMixed).Select(static clause => clause.Expected.Published).ToList();
        var family = shapes.ToHashSet(StringComparer.Ordinal);
        Assert.Equal(17, family.Count);
        Assert.Equal(["0 d.kat, 0 input", "0 d.kat, 0 input, 1 input"], shapes.GroupBy(static shape => shape).Where(static group => group.Count() > 1).Select(static group => group.Key).Order(StringComparer.Ordinal));
        Assert.Equal(
            ["0 input", "0 input, 0 input", "0 input, 1 d.kat", "0 input, 1 input", "0 input, 1 input, 2 d.kat"],
            family.Intersect(seeds).Order(StringComparer.Ordinal));
        Assert.Equal(
            [
                "0 d.kat, 0 input",
                "0 d.kat, 0 input, 1 input",
                "0 d.kat, 0 input, 1 input, 1 input",
                "0 d.kat, 0 input, 1 input, 2 input",
                "0 input, 0 input, 1 d.kat",
                "0 input, 0 input, 1 input",
                "0 input, 0 input, 1 input, 1 input",
                "0 input, 0 input, 1 input, 2 d.kat",
                "0 input, 0 input, 1 input, 2 input",
                "0 input, 1 input, 1 input",
                "0 input, 1 input, 2 input",
                "0 input, 1 input, 2 input, 3 d.kat",
            ],
            family.Except(seeds).Order(StringComparer.Ordinal));
    }

    /// <summary>
    /// THE SOURCE REPORT'S SIX MIXED OUTCOMES (README, Clean clause-family seeds): for each retained mutant that published
    /// one body and had another selection refused, the mixed case that reaches the same publication and refusal as a clean
    /// program. The mutant is named by the SHA-256 prefix of the README's row.
    /// </summary>
    [Fact]
    public void TheMixedCases_ReachTheSixMixedOutcomesOfTheSourceReport()
    {
        (string Mutant, string Id, string Published, string Refused)[] outcomes =
        [
            ("4b47cb8e2784", "mcf/mixed/sibling/invalid-url", "0 input", "0 input InvalidLoadUrl"),
            ("de9cc59293a6", "mcf/mixed/sibling/missing-module", "0 input", "0 input LoadFetchFailed"),
            ("f8df45ce7581", "mcf/mixed/sibling/undeclared", "0 input", "0 input UndeclaredIdentifier"),
            ("d03bd80fd27a", "mcf/mixed/nested/invalid-url", "0 input", "1 input InvalidLoadUrl"),
            ("74ac2b0c9f1d", "mcf/mixed/nested/missing-module", "0 input", "1 input LoadFetchFailed"),
            ("e5b2c484f858", "mcf/mixed/nested/unforwardable", "0 input", "1 input UnforwardableParameter"),
        ];

        Assert.Equal(Family.Cases.Where(static clause => clause.IsMixed).Select(static clause => clause.Id), outcomes.Select(static outcome => outcome.Id));
        foreach (var (mutant, id, published, refused) in outcomes)
        {
            var expected = CaseById(id).Expected;
            Assert.True(expected.Published == published && expected.Refused == refused, $"{id} (the report's {mutant}): {expected}");
        }
    }

    private sealed record Example(string Run, string Sha256, string Seed, string Published, string Refused, string Edits);

    private static IReadOnlyList<Example> Examples { get; } = ReadExamples();

    private static List<Example> ReadExamples()
    {
        var lines = File.ReadAllLines(Path.Combine(RepoRoot.Find(), "dotnet", "fuzz", "manifests", "module-clause-mixed.tsv"));
        if (lines[0] != "run\tsha256\tseed\tpublished\trefused\tedits")
            throw new InvalidDataException($"Unexpected example manifest header: {lines[0]}");
        return [.. lines.Skip(1).Select(static line => line.Split('\t')).Select(static cells => cells.Length == 6
            ? new Example(cells[0], cells[1], cells[2], cells[3], cells[4], cells[5])
            : throw new InvalidDataException($"An example manifest row needs six cells: {string.Join('\t', cells)}"))];
    }

    public static TheoryData<string> ManifestHashes()
    {
        var data = new TheoryData<string>();
        foreach (var example in Examples)
            data.Add(example.Sha256);
        return data;
    }

    /// <summary>
    /// The bytes a manifest row rebuilds, as <c>replay-module-clause-examples.ps1</c> rebuilds them: its seed's bytes with
    /// its edits applied in the listed order. A P row's seed is a tracked frontend seed; a G row's is a case of the family,
    /// as <c>frontend-clause-source --write</c> writes it.
    /// </summary>
    private static byte[] Rebuild(Example example)
    {
        var seed = example.Run.StartsWith("P-", StringComparison.Ordinal)
            ? File.ReadAllBytes(Owner.FuzzPath("FrontendTestcases", example.Seed))
            : Encoding.UTF8.GetBytes(Family.Cases.Single(clause => Family.FileName(clause.Id) == example.Seed).Source);
        var bytes = new List<byte>(seed);
        foreach (var edit in example.Edits.Split(' '))
        {
            var parts = edit.Split(':');
            var offset = int.Parse(parts[0], CultureInfo.InvariantCulture);
            bytes.RemoveRange(offset, int.Parse(parts[1], CultureInfo.InvariantCulture));
            bytes.InsertRange(offset, Convert.FromHexString(parts[2]));
        }

        return [.. bytes];
    }

    [Theory]
    [MemberData(nameof(ManifestHashes))]
    public void TheManifestExamples_RebuildAndReplayInSelectionOrder(string sha256)
    {
        var example = Examples.Single(row => row.Sha256 == sha256);
        var bytes = Rebuild(example);
        Assert.Equal(sha256, Convert.ToHexStringLower(SHA256.HashData(bytes)));

        var source = Encoding.UTF8.GetString(bytes);
        var stages = Assert.IsType<ModuleClauseStages>(Family.TryObserveStages(source));
        Assert.True(stages.Selectable);
        Assert.NotEmpty(stages.Published);
        Assert.NotEmpty(stages.Refusals);
        Assert.Equal(example.Published, Family.Join(stages.Published));
        Assert.Equal(example.Refused, Family.Join(stages.Refusals));
        Owner.AssertTheIndependentWalkAgrees(Owner.RunStages(source));
    }

    [Fact]
    public void TheManifestKeepsAllThirtySevenDistinctMixedOutcomes()
    {
        Assert.Equal(37, Examples.Count);
        Assert.Equal(31, Examples.Count(static example => example.Run.StartsWith("G-", StringComparison.Ordinal)));
        Assert.Equal(6, Examples.Count(static example => example.Run.StartsWith("P-", StringComparison.Ordinal)));
        Assert.Equal(37, Examples.Select(static example => (example.Published, example.Refused)).Distinct().Count());
        Assert.Equal(37, Examples.Select(static example => example.Sha256).Distinct(StringComparer.Ordinal).Count());
    }

    /// <summary>
    /// With an alternating lead the depth-3 module would need a fifth selection. With an eager lead the same module
    /// was already listed at depth 0. Both finish with the shape of their input-input case.
    /// </summary>
    [Theory]
    [InlineData(false, "mcf/alternating/input-input/all", 2)]
    [InlineData(true, "mcf/eager-module/input-input/none", 1)]
    public void TheDepthThreeChain_PublishesAtDepthThreeOnlyUnderTheSingleLead(bool eager, string comparable, int untaken)
    {
        Assert.Equal(4, FrontEndModuleStage.MaxSelections);
        var lead = eager ? Family.Lead.EagerModule : Family.Lead.Alternating;
        var excluded = ModuleClauseCase.Publishing(lead, Family.Nest.InputInputModule, Family.Capture.None);
        Assert.DoesNotContain(excluded.Id, Ids);

        var observed = Family.Observe(excluded.Source);
        Assert.Equal(excluded.Expected, observed);
        Assert.Equal(CaseById(comparable).Expected.Published, observed.Published);
        Assert.Equal(untaken, observed.Untaken);
    }

    // ── Commands ────────────────────────────────────────────────────────────

    /// <summary>
    /// <c>frontend-clause-source</c> lists the ids in order, prints one case's source, and writes every case as a seed file
    /// named by its id, UTF-8 without a byte order mark. A second write keeps the identical files; a file holding other
    /// bytes is never overwritten and fails the command; other files are left alone. An unknown id prints the usage.
    /// </summary>
    [Fact]
    public void TheSourceCommand_ListsPrintsAndWritesTheCases()
    {
        var output = new StringWriter();
        var error = new StringWriter();
        Assert.Equal(0, Family.RunSource(["frontend-clause-source"], output, error));
        Assert.Equal(Ids, Lines(output));

        var clause = Family.Cases[^1];
        output = new StringWriter();
        Assert.Equal(0, Family.RunSource(["frontend-clause-source", clause.Id], output, error));
        Assert.Equal(clause.Source, output.ToString());
        Assert.Empty(error.ToString());

        Assert.Equal(2, Family.RunSource(["frontend-clause-source", "mcf/none"], output, error));
        Assert.StartsWith("usage: frontend-clause-source", error.ToString(), StringComparison.Ordinal);

        var directory = Path.Combine(Path.GetTempPath(), "katlang-module-clause-family-" + Guid.NewGuid().ToString("N"));
        try
        {
            Directory.CreateDirectory(directory);
            var unrelated = Path.Combine(directory, "unrelated.kat");
            File.WriteAllText(unrelated, "1\n");

            output = new StringWriter();
            error = new StringWriter();
            Assert.Equal(0, Family.RunSource(["frontend-clause-source", "--write", directory], output, error));
            Assert.Equal($"frontend-clause-source: 25 case(s) in {directory}: 25 written, 0 already present, 0 conflict(s).", Assert.Single(Lines(output)));
            Assert.Empty(error.ToString());
            Assert.Equal(26, Directory.GetFiles(directory).Length);
            Assert.All(Family.Cases, written => Assert.Equal(Encoding.UTF8.GetBytes(written.Source), File.ReadAllBytes(Path.Combine(directory, Family.FileName(written.Id)))));

            output = new StringWriter();
            Assert.Equal(0, Family.RunSource(["frontend-clause-source", "--write", directory], output, error));
            Assert.Equal($"frontend-clause-source: 25 case(s) in {directory}: 0 written, 25 already present, 0 conflict(s).", Assert.Single(Lines(output)));

            var changed = Path.Combine(directory, Family.FileName(clause.Id));
            File.WriteAllText(changed, "changed\n");
            output = new StringWriter();
            Assert.Equal(1, Family.RunSource(["frontend-clause-source", "--write", directory], output, error));
            Assert.Equal($"frontend-clause-source: 25 case(s) in {directory}: 0 written, 24 already present, 1 conflict(s).", Assert.Single(Lines(output)));
            Assert.Equal($"conflict: {changed} exists with other content; not overwritten", Assert.Single(Lines(error)));
            Assert.Equal("changed\n", File.ReadAllText(changed));
            Assert.Equal("1\n", File.ReadAllText(unrelated));
        }
        finally
        {
            Directory.Delete(directory, recursive: true);
        }
    }

    /// <summary>
    /// <c>frontend-clause-replay</c> replays every case, or the named ones, against its constructed outcome, one line each,
    /// and ends with the number of distinct publication shapes its matching publishing cases reached. An unknown id fails
    /// before anything runs.
    /// </summary>
    [Fact]
    public void TheReplayCommand_MatchesEveryCase_AndRejectsAnUnknownId()
    {
        var output = new StringWriter();
        var error = new StringWriter();
        Assert.Equal(0, Family.RunReplay(["frontend-clause-replay"], output, error));
        Assert.Equal(
            [
                .. Family.Cases.Select(static clause => $"ok   {clause.Id}: {clause.Expected}"),
                "frontend-clause-replay: 25 case(s), 0 mismatch(es); 17 distinct publication shape(s) without a refusal.",
            ],
            Lines(output));
        Assert.Empty(error.ToString());

        output = new StringWriter();
        Assert.Equal(0, Family.RunReplay(["frontend-clause-replay", Ids[0], Ids[^1]], output, error));
        Assert.Equal(
            [
                $"ok   {Ids[0]}: {CaseById(Ids[0]).Expected}",
                $"ok   {Ids[^1]}: {CaseById(Ids[^1]).Expected}",
                "frontend-clause-replay: 2 case(s), 0 mismatch(es); 1 distinct publication shape(s) without a refusal.",
            ],
            Lines(output));

        output = new StringWriter();
        Assert.Equal(2, Family.RunReplay(["frontend-clause-replay", Ids[0], "mcf/none"], output, error));
        Assert.Equal("unknown case id: mcf/none", Assert.Single(Lines(error)));
        Assert.Empty(output.ToString());
    }

    /// <summary>
    /// <c>frontend-clause-observe</c> prints what stages 8 and 9 reach on any file, in the replay's terms and without an
    /// evaluation: a case's constructed stages for its source, and a line saying the stages did not run for a load-free
    /// one. A directory's files come in ordinal order; no path, or a missing one, prints the usage or the path and fails
    /// before anything runs.
    /// </summary>
    [Fact]
    public void TheObserveCommand_PrintsWhatTheStagesReach_OnAnyFile()
    {
        var clause = CaseById("mcf/mixed/nested/unforwardable");
        var directory = Path.Combine(Path.GetTempPath(), "katlang-module-clause-observe-" + Guid.NewGuid().ToString("N"));
        try
        {
            Directory.CreateDirectory(directory);
            var family = Path.Combine(directory, "family.kat");
            var loadFree = Path.Combine(directory, "load-free.kat");
            File.WriteAllText(family, clause.Source);
            File.WriteAllText(loadFree, "A = 1\nA\n");

            var output = new StringWriter();
            var error = new StringWriter();
            Assert.Equal(0, Family.RunObserve(["frontend-clause-observe", directory], output, error));
            Assert.Equal(
                [
                    $"{family}: {clause.Expected.Stages}",
                    $"{loadFree}: no load directive; stages 8 and 9 did not run",
                    "frontend-clause-observe: 2 input(s), 1 reached stages 8 and 9, 0 failure(s).",
                ],
                Lines(output));
            Assert.Empty(error.ToString());
            Assert.StartsWith(clause.Expected.Stages + "; evaluation ", clause.Expected.ToString(), StringComparison.Ordinal);

            output = new StringWriter();
            Assert.Equal(0, Family.RunObserve(["frontend-clause-observe", family], output, error));
            Assert.Equal($"{family}: {clause.Expected.Stages}", Lines(output)[0]);

            output = new StringWriter();
            Assert.Equal(2, Family.RunObserve(["frontend-clause-observe", family, Path.Combine(directory, "missing.kat")], output, error));
            Assert.Equal($"no such file or directory: {Path.Combine(directory, "missing.kat")}", Assert.Single(Lines(error)));
            Assert.Empty(output.ToString());

            error = new StringWriter();
            Assert.Equal(2, Family.RunObserve(["frontend-clause-observe"], output, error));
            Assert.StartsWith("usage: frontend-clause-observe", error.ToString(), StringComparison.Ordinal);
        }
        finally
        {
            Directory.Delete(directory, recursive: true);
        }
    }
}
