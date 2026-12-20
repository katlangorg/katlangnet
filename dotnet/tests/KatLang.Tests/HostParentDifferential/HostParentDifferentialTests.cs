using System.Globalization;
using System.Text;
using System.Text.RegularExpressions;
using KatLang.ParserFuzz;
using KatLang.Tests.LanguageSpec;

namespace KatLang.Tests;

/// <summary>
/// HOST-DIFF-1: generates and pins <c>lean/CoreTests/HostParentDifferential.lean</c>, the Lean/C#
/// differential corpus of HOST-BUILT ASTs with pre-wired <see cref="ScopeCtx"/> parent chains
/// (<see cref="HostParentDifferentialCorpus"/>). For every case the ONE constructed program graph is
/// evaluated by C# on every route (<see cref="HostParentDifferentialHarness"/>) and encoded for Lean
/// by <see cref="LeanAstEncoder"/>; the artifact guards Lean's neutral observation and published
/// zero-argument cache entries against the recorded C# ones, on success and on failure alike
/// (KL-06), and, on success, the Lean exporter's <c>kl-struct-v1</c> text of the value against the C#
/// encoder's text of the C# value (KL-07 pilot, <see cref="StructuralIdentityExamples"/>), and, for a case with a reviewed
/// <c>tick()</c> count, the final tick counter against that count, which C# must reach on every route that reports one
/// (<see cref="RequireReviewedTicks"/>; every case that names a tick builtin or ticks on a route must have one,
/// <see cref="ReviewedTicks"/>), and, for every comparable case, its held plan events (<see cref="HeldPlanEventTrace"/>);
/// <c>lake build CoreTests</c> compiles it (it is imported by <c>lean/CoreTests.lean</c>). The divergent partition is empty: HP-14b is comparable
/// since HOST-LEAN-O6, and the R-1 held member call witnesses HP-25a…h since the owner decision of 2026-12-05.
///
/// Regenerate with:
///   $env:KATLANG_REGENERATE_HOST_PARENT_DIFFERENTIAL = "1"
///   dotnet test ./dotnet/KatLang.slnx --filter HostParentDifferential
/// That run writes the artifact and then fails by design (see <see cref="ArtifactRegeneration"/>);
/// review the diff, clear the flag, rerun, and run <c>lake build CoreTests</c>.
/// </summary>
public class HostParentDifferentialTests
{
    private const string ArtifactRelativePath = "lean/CoreTests/HostParentDifferential.lean";

    [Fact]
    public void GeneratedLeanArtifact_MatchesCurrentCSharpObservations()
    {
        var expected = GenerateArtifact();
        var path = Path.Combine(RepoRoot.Find(), ArtifactRelativePath);
        var flag = RegenerationFlags.HostParentDifferential;

        ArtifactRegeneration.VerifyOrRegenerate(
            flag,
            ArtifactRelativePath,
            regenerate: () => expected,
            verify: () =>
            {
                Assert.True(File.Exists(path),
                    $"{ArtifactRelativePath} is missing. Set {flag}=1 and rerun this test to generate it (that run fails by design).");
                var actual = File.ReadAllText(path).ReplaceLineEndings("\n");
                Assert.True(expected == actual,
                    $"{ArtifactRelativePath} is out of date with the host-parent corpus or the current C# observations. " +
                    $"Set {flag}=1 and rerun this test to regenerate it (that run fails by design), review the diff, and run " +
                    "`lake build CoreTests` to check the Lean side. " +
                    SemanticExplorerLeanArtifactTests.DescribeFirstDifference(expected, actual));
            },
            afterRegenerating: "run `lake build CoreTests` to check the Lean side");
    }

    [Fact]
    public void GeneratedModule_IsImportedByTheCanonicalCoreTestsTarget()
    {
        var root = File.ReadAllText(Path.Combine(RepoRoot.Find(), "lean/CoreTests.lean")).ReplaceLineEndings("\n");
        Assert.Contains("\nimport CoreTests.HostParentDifferential\n", root, StringComparison.Ordinal);
    }

    /// <summary>Stable, unique ids; every HP-01..HP-14 family of the HOST-DIFF-1 matrix is present, plus DECON-CACHE-2's HP-15, KL-06's HP-16, KL-07's HP-17, EXPORTED-DETACHED's HP-18, R-1's HP-19, its open route HP-20 (with the open-target rule's HP-20h/i), its escaped projection HP-21, the open-target rule's witnesses HP-22, the returned callables across detached reads HP-23, the receivers' evidence HP-24 (link receivers' callees, planned invocations' receivers, dotted receivers' heads), the early-route witnesses of the held member call HP-25, the further receiver shapes HP-26 (prefixed heads, dotted-call and name receivers), the plain sites' demand order HP-27, the Invoke() executions' callees HP-28, and the source witnesses of three alias studies: the retained alias with no property of its own HP-29 (R-1), the VALUE terminal's second chase over a dot-result receiver HP-30 and the alias chases under nested activations HP-31, the source witnesses of the `.Algorithm` route classification HP-32, the duplicate name rule over the structural parent search's programs HP-33, the alias declaration rule HP-34, the host-built runtime-row aliases whose `.Algorithm` route selects a declared member HP-35, the alias declaration rule's written-target comparison constructor by constructor HP-36, its declaration fields HP-37, the open walk's copies of one admitted alias declaration HP-38, Option K's worksheet with its two successful controls HP-39, the duplicate name rule over the direct member selection's programs HP-40, a duplicate name before a missing output HP-41, the declaration structure rules HP-42, and the duplicate name rule over the `open` target's programs HP-43.</summary>
    [Fact]
    public void CorpusIds_AreStableUnique_AndCoverTheWholeMatrix()
    {
        var cases = HostParentDifferentialCorpus.AllCases();
        Assert.All(cases, c => Assert.Matches("^HP-[0-9]{2}[a-z]+$", c.Id));
        Assert.Equal(cases.Count, cases.Select(c => c.Id).Distinct(StringComparer.Ordinal).Count());
        Assert.Equal(cases.Count, cases.Select(c => c.LeanName).Distinct(StringComparer.Ordinal).Count());
        var families = cases.Select(c => c.Id[..5]).Distinct(StringComparer.Ordinal).Order(StringComparer.Ordinal).ToList();
        Assert.Equal(Enumerable.Range(1, 43).Select(n => $"HP-{n:00}"), families);
        Assert.All(cases, c => Assert.False(string.IsNullOrWhiteSpace(c.Description), c.Id));
    }

    /// <summary>
    /// The comparable / divergent partition is exact and reviewed: a case can leave the comparable
    /// partition only by being named here with its machine-checked divergence. HOST-LEAN-O6 emptied it
    /// (HP-14b, O6-18, Q-19 over empty host levels, is comparable). From December 2026 it held the R-1
    /// HEAD-REPEAT witnesses HP-25a…h: Lean's member route selected the receiver's member path again when the
    /// plan executed, and C# executed over the member its route had selected. The owner's decision of
    /// 2026-12-05 (Option A, ledger R-1: every execution of a held member call resolves its member path again)
    /// made C# agree, and the partition is empty again: the eight are comparable, and
    /// <see cref="HeldMemberCallWitnesses_BothEnginesAdmitTheExecution_WithLeansValueAndPublications"/> pins their
    /// reviewed outcome.
    /// </summary>
    [Fact]
    public void Partition_DivergentCasesAreExactlyTheReviewedShapes()
    {
        var divergent = HostParentDifferentialCorpus.AllCases().Where(c => c.Divergence is not null)
            .Select(c => c.Id).ToList();
        Assert.Empty(divergent);
    }

    /// <summary>
    /// The pinned coverage floors: the CURRENT counts of the corpus. They may only be RAISED (or
    /// lowered in a reviewed diff that deliberately removes cases, or turns successful cases into
    /// failures whose guards <see cref="ExpectedFailureCacheGuardNames"/> then pins); the coverage-drop
    /// controls (<see cref="CoverageDropControl_LosingOneUnitOfAMetricFailsTheRatchet"/>) fail while a
    /// floor is below its current count, so a floor cannot go stale after cases are added. (The
    /// success-cache-guard floor fell from 254 to 245 with the open-target rule of ledger R-1, November
    /// 2026: HP-20h/i and HP-22b/c/e/f/g/h/j, one success guard each, are refusals now; it rose to 252 with the
    /// admission-evidence witnesses HP-22t…y, ledger R-1, to 258 with the receiver-callee witnesses HP-24a/b/d/e/f, and to 268 with
    /// the planned-invocation receiver and dotted receiver-head witnesses HP-24g/h/i/k/l/m/n/o/q/r, and to 286 with the
    /// early-route controls HP-25i/k/n and the further receiver shapes HP-26a/c/d/e/g/h/i/k, and to 293 with the plain sites'
    /// order witnesses HP-27a/c/d, to 301 with the invoke-site witnesses HP-28a/b/c/d/e/g/h, and to 308 with the alias studies'
    /// successful source witnesses HP-30a/b/c and HP-31d, and to 318 with the `.Algorithm` route classification's successful
    /// witnesses HP-32a/c/d/e/h. HP-33g…k raised it to 329 and the alias declaration controls
    /// HP-34b/d/f/h/n/p/r/s/t/u/v/w raised it to 372. The comparable floor rose from 228
    /// to 246 with HP-25i…n and HP-26: the eight early-route witnesses HP-25a…h were then reviewed divergences; to 250 with
    /// HP-27, to 258 with HP-28, to 267 with HP-29 to HP-31, and to 276 with HP-32. HP-33 and HP-34 raised the comparable
    /// floor to 313, and the owner decision of 2026-12-05 to 327: HP-25a…h, refused in both engines, are comparable failures,
    /// and the held member call's source witnesses HP-25o…t joined them (their two successes HP-25q/s raised the success-guard
    /// floor to 376). The S6 refusal's collision control HP-29c (owner decision of 2026-12-04 on the refusal's reason) raised
    /// the comparable floor to 328. The pre-wired floor rose from 125 to 132 with HP-33d…i and HP-34z. The host-built
    /// `.Algorithm` member routes HP-35 raised the comparable floor to 340 and, with their nine successes HP-35a…g/k/l, the
    /// success-cache-guard floor to 396; none has a pre-wired parent. The written-target comparison HP-36 raised the comparable
    /// floor to 360 and, with its three successes HP-36e/f/g, the success-cache-guard floor to 406; none has a pre-wired parent.
    /// The declaration fields HP-37 raised the comparable floor to 377 and, with their eight successes HP-37d/e/g/h/k/l/m/n,
    /// the success-cache-guard floor to 430; none has a pre-wired parent. The reference heads through a pre-wired host level
    /// HP-33l…o and the open walk's copies of one admitted alias declaration HP-38 raised the comparable floor to 389, the
    /// pre-wired floor to 136 (HP-33l…o) and, with their five successes HP-33n and HP-38e…h, the success-cache-guard floor
    /// to 444. Option K's worksheet and its two successful controls HP-39 raised the comparable floor to 392 and, with the
    /// controls HP-39b/c, the success-cache-guard floor to 446. HP-40 adds 17 comparable direct member selections and seven named cache guards
    /// on its five successes HP-40m…q, bringing the floors to 409 and 453. Neither family has a pre-wired parent. The body admission
    /// order HP-41 adds three comparable failures, raising the comparable floor to 412; it has no success and no pre-wired parent.
    /// The held member call's WC4 and its two plans of one path text HP-25u/v/w add three comparable failures, raising the
    /// comparable floor to 415; none succeeds or has a pre-wired parent. The algorithm body rule (owner decision of
    /// 2026-12-08, option 4) turned DECON-CACHE-2's HP-15a…e into comparable failures, refused in both engines; their
    /// constructed-anew twins HP-15f…j and the declaration structure rules' witnesses and controls HP-42 raise the comparable
    /// floor to 429, the pre-wired floor to 137 (HP-42g) and, with the twins' and HP-42a/e/f/g/h/i's successes, the
    /// success-cache-guard floor to 471. The bare-first order of the host-built `.Algorithm` member route HP-35m and its
    /// source control HP-35n (2026-12-08) raise the comparable floor to 431 and, with their two successes, the
    /// success-cache-guard floor to 475; neither has a pre-wired parent. The written-target comparison's numbers in a static
    /// target HP-36u/v (owner decision of 2026-12-08, option 2) raise the comparable floor to 433 and, with HP-36u's three
    /// guards, the success-cache-guard floor to 478; neither has a pre-wired parent. The replay of the copies HP-38i…m
    /// (owner decision of 2026-12-09 on list storage, option A) raises the comparable floor to 438 and, with three guards
    /// on each of its successes HP-38i/j/l, the success-cache-guard floor to 487; none has a pre-wired parent. The
    /// duplicate refusal of an `open` target's member step HP-43 (owner decision of 2026-12-09, option 1) raises the comparable
    /// floor to 464, the pre-wired floor to 139 (HP-43q/r) and, with the sixteen guards of its six successes HP-43s…v/y/z, the
    /// success-cache-guard floor to 503. The held plan evidence join's window witness HP-25x (2026-12-09), a comparable
    /// failure, and the crossed member miss HP-43aa raise the comparable floor to 466. Neither has a pre-wired parent. The
    /// duplicate name rule (owner decision of 2026-12-10, option A-1) refuses at admission the fourteen controls that
    /// returned a value beside or below a level declaring a name twice — HP-33g/h/i/j/k/n, HP-40n/o/p/q and HP-43u/v/y/z,
    /// thirty success guards — so the success-cache-guard floor fell to 473; the comparable and pre-wired floors are
    /// unchanged, and <see cref="ExpectedFailureCacheGuardNames"/> pins the fourteen as failures. The one declaration
    /// rule (owner decision of 2026-12-10, option B-2) refuses at admission the five copies that returned a value though
    /// they differ from their declaration — HP-34u, HP-37n, HP-38e, HP-42a and HP-42h, sixteen success guards — and
    /// admits as one declaration the rebuilt lists of HP-14k/l/o and HP-38c/d, seven success guards; with the fourth
    /// guard of the reworked wiring control HP-42g the success-cache-guard floor fell to 465. The comparable and
    /// pre-wired floors are unchanged. The pre-wired scope of a block a declaration writes (owner decision of 2026-12-11)
    /// adds the refused copies HP-42j/k, the same-parent control HP-42l and the shared member record of two declarations'
    /// copies HP-42m, raising the comparable floor to 470, the pre-wired floor to 142 (HP-42j/k/l) and, with the five
    /// guards of each of HP-42l and HP-42m, the success-cache-guard floor to 475. Evaluation without detachment (owner
    /// decision of 2026-12-12, option B with B1 (ii)) turns eighty refusals into values — an exported calculation inherits
    /// nothing from its reader, and no retained cell is judged — so 305 comparable cases succeed and the
    /// success-cache-guard floor rose to 603; the comparable and pre-wired floors are unchanged. Deleting the internal
    /// sequence join and the empty sequence's depth (Q-53, owner decision of 2026-12-16) keeps both affected ids: HP-10i now
    /// writes the group <c>((), 1)</c> and <c>(()*, 1)</c> as two host properties, one more success guard, and HP-36r compares
    /// <c>()</c> with <c>[]</c>; its equal-copy control HP-36w is one more comparable failure. The floors are 471 and 604.)
    /// </summary>
    private const int MinimumComparableCases = 471;
    private const int MinimumComparableCasesWithPreWiredParents = 142;
    private const int MinimumSuccessCacheGuards = 604;

    private const string ComparableMetric = "comparable";
    private const string PreWiredMetric = "pre-wired";
    private const string SuccessCacheGuardMetric = "success-cache-guards";

    /// <summary>The three ratcheted metrics of a case list; cache guards are read back from the GENERATED text.</summary>
    private sealed record HostParentCoverage(int Comparable, int PreWired, int SuccessCacheGuards);

    private static bool HasPreWiredParent(HostParentCase hostCase)
        => LeanAstEncoder.EncodeExpr(hostCase.Program).Contains("Algorithm.withParent (some ", StringComparison.Ordinal);

    private static HostParentCoverage MeasureCoverage(IReadOnlyList<HostParentCase> cases)
    {
        var comparable = cases.Where(c => c.Divergence is null).ToList();
        var wired = comparable.Count(HasPreWiredParent);
        var successes = comparable.Where(c => HostParentDifferentialHarness.Observe(c).IsSuccess).ToList();
        var guards = EmittedCacheGuards.Parse(GenerateArtifact(cases));
        Assert.All(successes, c => Assert.Single(guards.Totals(c.LeanName)));
        var cacheGuards = successes.Sum(c => guards.Names(c.LeanName).Select(g => g.Name).Distinct(StringComparer.Ordinal).Count());
        return new(comparable.Count, wired, cacheGuards);
    }

    /// <summary>The metrics of <paramref name="coverage"/> that are below their pinned floor, each with its message.</summary>
    private static List<(string Metric, string Message)> CoverageShortfalls(HostParentCoverage coverage)
    {
        var shortfalls = new List<(string Metric, string Message)>();
        if (coverage.Comparable < MinimumComparableCases)
        {
            shortfalls.Add((ComparableMetric,
                $"Comparable host-parent differential coverage shrank below {MinimumComparableCases} (actual {coverage.Comparable})."));
        }

        if (coverage.PreWired < MinimumComparableCasesWithPreWiredParents)
        {
            shortfalls.Add((PreWiredMetric,
                $"Comparable cases with an encoded pre-wired parent shrank below {MinimumComparableCasesWithPreWiredParents} (actual {coverage.PreWired})."));
        }

        if (coverage.SuccessCacheGuards < MinimumSuccessCacheGuards)
        {
            shortfalls.Add((SuccessCacheGuardMetric,
                $"Per-property cache guards on successful cases shrank below {MinimumSuccessCacheGuards} (actual {coverage.SuccessCacheGuards})."));
        }

        return shortfalls;
    }

    /// <summary>
    /// Coverage ratchet: an encoder regression cannot pass silently — a case that stops encoding
    /// fails generation loudly — and a case moved to the divergent partition breaks the exact id
    /// list above. Cache guards are read back from the GENERATED artifact: the SUCCESS floor is
    /// pinned here, and failing cases by exact enumeration
    /// (<see cref="FidelityRatchet_ComparableFailuresKeepTheirPublicationGuards"/>, KL-06).
    /// </summary>
    [Fact]
    public void FidelityRatchet_ComparableHostParentCoverageCannotSilentlyShrink()
    {
        var shortfalls = CoverageShortfalls(MeasureCoverage(HostParentDifferentialCorpus.AllCases()));
        Assert.True(shortfalls.Count == 0, string.Join(" ", shortfalls.Select(s => s.Message)));
    }

    /// <summary>
    /// Coverage-drop controls, one per ratcheted metric. Each takes ONE unit of exactly one metric
    /// away from the current corpus (in memory; the corpus is untouched) and requires the ratchet to
    /// report exactly that metric:
    /// <list type="bullet">
    /// <item><c>comparable</c>: HP-16a is removed. It fails and has no pre-wired parent, so only the
    /// comparable count drops.</item>
    /// <item><c>pre-wired</c>: HP-02f keeps its id but runs HP-16a's parent-free program. Both fail,
    /// so the comparable count and the success cache guards stay as they are.</item>
    /// <item><c>success-cache-guards</c>: HP-10g stops watching <c>Large</c>, a property it never
    /// publishes, which removes that one named guard and nothing else.</item>
    /// </list>
    /// A floor below the current count absorbs the drop, so a control also fails whenever its floor
    /// is stale: raise the floor to the count the message reports.
    /// </summary>
    [Theory]
    [InlineData(ComparableMetric)]
    [InlineData(PreWiredMetric)]
    [InlineData(SuccessCacheGuardMetric)]
    public void CoverageDropControl_LosingOneUnitOfAMetricFailsTheRatchet(string metric)
    {
        var all = HostParentDifferentialCorpus.AllCases();
        HostParentCase Named(string id) => all.Single(c => c.Id == id);
        var failingWithoutParent = Named("HP-16a");
        var failingWithParent = Named("HP-02f");
        var watchingAnUnpublishedName = Named("HP-10g");

        // The premises that make each drop hit one metric only.
        Assert.False(HostParentDifferentialHarness.Observe(failingWithoutParent).IsSuccess);
        Assert.False(HasPreWiredParent(failingWithoutParent));
        Assert.False(HostParentDifferentialHarness.Observe(failingWithParent).IsSuccess);
        Assert.True(HasPreWiredParent(failingWithParent));
        var watching = HostParentDifferentialHarness.Observe(watchingAnUnpublishedName);
        Assert.True(watching.IsSuccess);
        Assert.Contains("Large", watchingAnUnpublishedName.WatchedProperties);
        Assert.Equal(0, watching.Published("Large"));

        IReadOnlyList<HostParentCase> reduced = metric switch
        {
            ComparableMetric => all.Where(c => c.Id != failingWithoutParent.Id).ToList(),
            PreWiredMetric => all.Select(c => c.Id == failingWithParent.Id ? c with { Program = failingWithoutParent.Program } : c).ToList(),
            SuccessCacheGuardMetric => all.Select(c => c.Id == watchingAnUnpublishedName.Id
                ? c with { WatchedProperties = c.WatchedProperties.Where(name => name != "Large").ToList() }
                : c).ToList(),
            _ => throw new ArgumentOutOfRangeException(nameof(metric), metric, "Unknown coverage metric."),
        };

        var current = MeasureCoverage(all);
        var dropped = MeasureCoverage(reduced);
        var expected = metric switch
        {
            ComparableMetric => current with { Comparable = current.Comparable - 1 },
            PreWiredMetric => current with { PreWired = current.PreWired - 1 },
            _ => current with { SuccessCacheGuards = current.SuccessCacheGuards - 1 },
        };
        Assert.Equal(expected, dropped);

        var shortfalls = CoverageShortfalls(dropped);
        Assert.True(shortfalls.Count == 1 && shortfalls[0].Metric == metric,
            $"Dropping one unit of '{metric}' ({current} -> {dropped}) must fail the ratchet on exactly that metric, but it reported " +
            $"[{string.Join(", ", shortfalls.Select(s => s.Metric))}]. A floor below the current count is stale: raise it to the current count.");
    }

    /// <summary>
    /// KL-06: every comparable case C# observes FAILING, enumerated by hand (not by the generator or
    /// the harness), with the names its cache guards compare: its watched properties plus every name
    /// C# published before the failure. HP-14i publishes <c>R</c> twice before failing; the HP-16
    /// witnesses are a failure after a publication, a failing owner chain and a failed owner with a
    /// published dependency (owner <c>Run</c> and dependency <c>P</c> both named).
    /// </summary>
    private static readonly (string Id, string[] Names)[] ExpectedFailureCacheGuardNames =
    [
        ("HP-02f", []), ("HP-03b", []), ("HP-03d", []),
        ("HP-05c", []), ("HP-05d", []), ("HP-05e", []), ("HP-05f", []), ("HP-05g", []), ("HP-05h", []), ("HP-05i", []), ("HP-05j", []),
        ("HP-08g", []), ("HP-08h", []), ("HP-08i", []), ("HP-08j", []),
        ("HP-13c", []), ("HP-13d", []), ("HP-13e", []), ("HP-13m", ["M"]),
        ("HP-14b", ["F"]), ("HP-14g", []), ("HP-14i", ["R"]),
        ("HP-14s", []), ("HP-14t", []), ("HP-14u", []),
        // The one declaration rule refuses DECON-CACHE-2's record copies that change what is written under their
        // declaration, before anything is published.
        ("HP-15a", ["a", "c"]), ("HP-15b", ["a", "c"]), ("HP-15c", ["a", "c"]), ("HP-15d", ["a", "c"]), ("HP-15e", ["a", "c"]),
        ("HP-16a", ["X"]), ("HP-16b", ["P", "Run"]), ("HP-16c", ["P", "Run"]),
        // EXPORTED-DETACHED's trees that are still refused (owner decision 2026-12-12, option B, turned the others into
        // values: an exported calculation inherits nothing from its reader): an exported host property reading a name no
        // level binds (HP-18a/b), a local-only host property reading its unactivated host level's parameter (HP-18c), a
        // falsely exported P navigating a local-only member outside its owner's call (HP-18g/h; in HP-18g the owner's call
        // first publishes P and Q), and a static owner's parameter invoked or transported by a navigated member (HP-18p/q).
        ("HP-18a", ["P"]), ("HP-18b", ["P"]), ("HP-18c", ["P"]),
        ("HP-18g", ["P", "Q"]), ("HP-18h", ["P", "Q"]),
        ("HP-18p", []), ("HP-18q", []),
        // The open-target rule's witnesses that are still refused: a sibling target that can never pass, and the
        // ambiguous host tree, the sibling first and (since option B: until then refused at Sub) its own direct use.
        ("HP-22l", ["P"]),
        ("HP-22n", ["P"]), ("HP-22o", ["P"]),
        // The name invocation receiver's control: both lookups of R are admitted before its VALUE divides by zero.
        ("HP-26l", ["P", "R"]),
        // The S6 refusal's host-built collision control: the conditional member's refusal, before anything is published.
        ("HP-29c", []),
        ("HP-31a", ["Box", "V"]), ("HP-31b", ["Box", "V"]), ("HP-31c", ["Box", "V"]),
        // The `.Algorithm` route classification's Example(y) control: its division by zero after Held was published.
        ("HP-32i", ["Held"]),
        // The duplicate name rule over the structural parent search's programs: a level a child looks a name up through
        // declares a name twice — read as a value, as an open target's head (plain and dotted) or as a static reference's
        // head, shadowed by a nearer declaration (HP-33g/i/j/n) or beside the name that is read (HP-33h/k) — and the program
        // is refused at admission, before anything is published.
        ("HP-33a", ["D", "Leaf"]), ("HP-33b", ["Lib", "P"]), ("HP-33c", ["Lib", "P"]), ("HP-33d", ["V"]), ("HP-33e", ["A"]),
        ("HP-33f", ["K"]), ("HP-33g", ["V"]), ("HP-33h", ["V", "W"]), ("HP-33i", ["A"]), ("HP-33j", ["D", "Leaf"]),
        ("HP-33k", ["D", "Leaf"]),
        // The same through a pre-wired host level under a static reference: the name run, the member path, the dotted
        // target's receiver walk, and a nearer declaration that shadows the duplicate (HP-33n).
        ("HP-33l", ["A"]), ("HP-33m", ["K"]), ("HP-33n", ["A"]), ("HP-33o", ["K"]),
        // The one declaration rule, an alias's target (FWD-03): every SYN_W variant, the copy in a nested level and the
        // level-kind witnesses are refused at admission (nothing published); with a fresh R the carrier variants fail with
        // the carrier's missing output.
        ("HP-34a", ["A", "R", "C"]), ("HP-34c", ["A", "R", "C"]), ("HP-34e", ["A", "R", "C"]), ("HP-34g", ["A", "R", "C"]),
        ("HP-34i", ["A", "R", "C"]), ("HP-34j", ["A", "R", "C"]), ("HP-34k", ["A", "R", "C"]), ("HP-34l", ["A", "R", "C"]),
        ("HP-34m", ["A", "R", "C", "m"]), ("HP-34o", ["A", "P"]), ("HP-34q", ["A", "P"]), ("HP-34u", ["A", "C", "D", "L"]),
        ("HP-34x", ["C", "D"]), ("HP-34y", ["C", "D"]), ("HP-34z", ["A", "B"]),
        // The host-built `.Algorithm` member routes: the branch-only member refused (nothing published), and the intrinsic
        // control over Box's value (Box published).
        ("HP-35i", ["A", "Algorithm"]), ("HP-35j", ["A", "Box"]),
        // The written-target comparison: every pair whose targets differ in one field is refused at admission (nothing
        // published), and the admitted compound and empty-sequence pairs reach the walk, which reports E's
        // explicitParamsRequireOutput first.
        ("HP-36a", ["A", "B"]), ("HP-36b", ["A", "B"]), ("HP-36c", ["A", "B"]), ("HP-36d", ["A", "B"]), ("HP-36h", ["A", "B"]),
        ("HP-36i", ["A", "B"]), ("HP-36j", ["A", "B"]), ("HP-36k", ["A", "B"]), ("HP-36l", ["A", "B"]), ("HP-36m", ["A", "B"]),
        ("HP-36n", ["A", "B"]), ("HP-36o", ["A", "B"]), ("HP-36p", ["A", "B"]), ("HP-36q", ["A", "B"]), ("HP-36r", ["A", "B"]),
        ("HP-36s", ["A", "B"]), ("HP-36t", ["A", "B"]), ("HP-36v", ["A", "B"]), ("HP-36w", ["A", "B"]),
        // An alias's kind, opens and own declarations: every copy that changes one is refused at admission, wherever it is
        // declared (nothing published, the tick never runs), as is the target-and-kind copy, by its target; the fresh
        // carrier without an X of its own fails to find one after A.X published G's X.
        ("HP-37a", ["A", "B"]), ("HP-37b", ["A", "B"]), ("HP-37c", ["A", "B", "X"]), ("HP-37f", ["A", "B"]), ("HP-37i", ["A", "B"]),
        ("HP-37j", ["A", "B"]), ("HP-37n", ["A", "L"]), ("HP-37o", ["A", "B"]), ("HP-37p", ["A", "B"]), ("HP-37q", ["A", "B"]),
        // Copies of one declaration under the open walk: a copy of the block U that declares another N, in an alias's
        // target or among its own declarations, opened together or alone, one that also adds an output row, and a rebuilt
        // member list holding another declaration are refused before evaluation.
        ("HP-38a", ["A", "B"]), ("HP-38b", ["A", "B"]), ("HP-38e", ["Ra", "Rb"]),
        ("HP-38k", ["Ra", "Rb"]), ("HP-38m", ["A", "B"]),
        // The duplicate name rule over the direct member selection's programs: Mid declares a name twice, in both orders and
        // spelled like an intrinsic, whatever the program does with Mid — select the name, select another (HP-40n/o), miss
        // (HP-40p) or never demand the selection (HP-40q) — each refused at admission, before anything is published.
        ("HP-40a", ["D"]), ("HP-40b", ["D"]), ("HP-40c", ["D"]), ("HP-40d", ["D"]), ("HP-40e", ["D", "X"]), ("HP-40f", ["A", "D"]),
        ("HP-40g", ["A", "D"]), ("HP-40h", ["D"]), ("HP-40i", ["string"]), ("HP-40j", ["Algorithm"]), ("HP-40k", ["D"]),
        ("HP-40l", ["D"]), ("HP-40n", ["D", "E"]), ("HP-40o", ["D", "E"]), ("HP-40p", ["E"]), ("HP-40q", ["D"]),
        // A duplicate name before a missing output: the property read, the anonymous row and the explicit call of one body
        // that has both are refused for D at admission, before anything is published.
        ("HP-41a", ["D", "Mid"]), ("HP-41b", ["D"]), ("HP-41c", ["D", "Mid"]),
        // The one declaration rule over standalone algorithms: an open list, an output row, a parameter list, a branch list
        // and the own declarations changed in a record copy.
        ("HP-42a", ["G", "H", "X"]), ("HP-42b", ["A", "B"]), ("HP-42c", ["F", "G"]), ("HP-42d", ["F", "G"]), ("HP-42h", ["A", "B", "P"]),
        // A block the copy writes, pre-wired under another host parent: an `open` target (HP-42j) and a member (HP-42k).
        ("HP-42j", ["A", "B", "Run", "V", "Y"]), ("HP-42k", ["A", "B", "Z"]),
        // The duplicate name rule over the `open` target's programs: Mid, or a pre-wired level, declares a name twice, in
        // both orders, whatever the `open` target does — step through the name, written or crossed, step through another
        // (HP-43u/v), miss (HP-43w/x/aa), or go unconsulted (HP-43y/z) — each refused at admission, before anything is
        // published.
        ("HP-43a", ["D", "P"]), ("HP-43b", ["D", "P"]), ("HP-43c", ["D", "P"]), ("HP-43d", ["D", "P"]), ("HP-43e", ["Algorithm", "P"]),
        ("HP-43f", ["D", "P"]), ("HP-43g", ["A", "D", "P"]), ("HP-43h", ["A", "D", "P"]), ("HP-43i", ["A", "D", "P"]),
        ("HP-43j", ["A", "B", "D", "P"]), ("HP-43k", ["A", "D", "P"]), ("HP-43l", ["A", "Algorithm", "P"]), ("HP-43m", ["A", "D", "P"]),
        ("HP-43n", ["D", "P"]), ("HP-43o", ["D", "P"]), ("HP-43p", ["D", "P"]), ("HP-43q", ["Mid", "P"]), ("HP-43r", ["Mid", "P"]),
        ("HP-43u", ["D", "E", "P"]), ("HP-43v", ["A", "D", "E", "P"]), ("HP-43w", ["D", "E", "P"]), ("HP-43x", ["A", "P"]),
        ("HP-43y", ["D", "P"]), ("HP-43z", ["D", "P"]), ("HP-43aa", ["A", "D", "E", "P"]),
    ];

    /// <summary>
    /// KL-06 coverage ratchet for FAILING cases, pinned separately from the success floor: the
    /// comparable failing cases are exactly <see cref="ExpectedFailureCacheGuardNames"/>, and for each
    /// the generated artifact keeps its error guards (the neutral <c>err</c> observation and, for a
    /// supported failure, the structured payload) plus ONE total guard and exactly one guard per
    /// expected name — zero counts and cases with no name included. A failing case cannot appear,
    /// vanish or lose a publication guard unreviewed.
    /// </summary>
    [Fact]
    public void FidelityRatchet_ComparableFailuresKeepTheirPublicationGuards()
    {
        var cases = HostParentDifferentialCorpus.AllCases();
        var failing = cases.Where(c => c.Divergence is null)
            .Select(c => (Case: c, Observation: HostParentDifferentialHarness.Observe(c)))
            .Where(pair => !pair.Observation.IsSuccess)
            .ToDictionary(pair => pair.Case.Id, StringComparer.Ordinal);
        Assert.Equal(ExpectedFailureCacheGuardNames.Select(e => e.Id).Order(StringComparer.Ordinal),
            failing.Keys.Order(StringComparer.Ordinal));

        var artifact = GenerateArtifact(cases);
        var lines = artifact.Split('\n');
        var guards = EmittedCacheGuards.Parse(artifact);
        foreach (var (id, names) in ExpectedFailureCacheGuardNames)
        {
            var (hostCase, observation) = failing[id];
            var lean = hostCase.LeanName;
            Assert.Single(lines, line => line.StartsWith($"#guard obs {lean} == \"err ", StringComparison.Ordinal));
            if (observation.ErrorPayload is not null)
                Assert.Single(lines, line => line.StartsWith($"#guard errorObs {lean} == .matched ", StringComparison.Ordinal));
            Assert.Equal(observation.PublishedTotal, Assert.Single(guards.Totals(lean)));
            var expected = names.Order(StringComparer.Ordinal).Select(name => (name, observation.Published(name)));
            Assert.Equal(expected, guards.Names(lean).OrderBy(g => g.Name, StringComparer.Ordinal));
        }
    }

    /// <summary>
    /// KL-06 witnesses with their reviewed C# observations: each fails with <c>div0</c>, keeps its
    /// structured payload, and has pinned published entries — a failure after a publication keeps
    /// <c>X</c>, a failing owner chain publishes nothing, a failed owner <c>Run</c> keeps its successful
    /// dependency <c>P</c>. The generator emits exactly these guard lines. Mutating only HP-16c's
    /// <c>P</c> count to zero fails that named Lean guard alone, its error guards still matching.
    /// </summary>
    [Theory]
    [InlineData("HP-16a", "X=1", 1)]
    [InlineData("HP-16b", "P=0 Run=0", 0)]
    [InlineData("HP-16c", "P=1 Run=0", 1)]
    public void FailedRunPublications_CSharpObservesTheReviewedEntries_AndTheArtifactGuardsThem(string id, string entries, int total)
    {
        var hostCase = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == id);
        Assert.Null(hostCase.Divergence);
        var expected = entries.Split(' ').Select(entry => entry.Split('='))
            .Select(pair => (Name: pair[0], Count: int.Parse(pair[1], CultureInfo.InvariantCulture))).ToList();

        var observation = HostParentDifferentialHarness.Observe(hostCase);
        Assert.Equal("err div0", observation.Neutral);
        Assert.Equal(new SharedErrorPayload("div0", [], []), observation.ErrorPayload);
        Assert.All(expected, e => Assert.Equal(e.Count, observation.Published(e.Name)));
        Assert.Equal(total, observation.PublishedTotal);

        var lean = hostCase.LeanName;
        string[] expectedGuards =
        [
            $"#guard obs {lean} == \"err div0\"",
            $"#guard errorObs {lean} == .matched (some {{ kind := \"div0\", names := [], counts := [] }})",
            .. expected.Select(e => $"#guard cacheEntries {lean} \"{e.Name}\" == some {e.Count}"),
            $"#guard cacheTotal {lean} == some {total}",
            // No held plan (HeldPlanEventTrace): every comparable case pins its trace, here empty.
            $"#guard heldPlanEvents {lean} == some []",
        ];
        Assert.Equal(expectedGuards, GenerateArtifact([hostCase]).Split('\n').Where(line => line.StartsWith("#guard ", StringComparison.Ordinal)
            && line.Contains($" {lean} ", StringComparison.Ordinal)));
    }

    /// <summary>
    /// KL-07 pilot ratchet, read back from the GENERATED text: every comparable SUCCESSFUL case has
    /// exactly one <c>structural</c> guard, pinning the C# encoder's identity of its typed value (which
    /// decodes back to a value equal to the plain run's), and no failing case has one.
    /// </summary>
    [Fact]
    public void FidelityRatchet_EverySuccessfulCaseKeepsItsStructuralGuard()
    {
        // The count after the alias studies' witnesses HP-30a/b/c and HP-31d (December 2026; the floor had trailed at 138),
        // the `.Algorithm` route classification's successful witnesses HP-32a/c/d/e/h, the duplicate refusal's controls HP-33g…k,
        // the twelve successful alias declaration controls in HP-34, and the held member call's successful source witnesses
        // HP-25q/s, the nine successful host-built `.Algorithm` member routes and their source controls in HP-35,
        // the four admitted written-target controls HP-36e/f/g/u, the eight admitted declaration-field controls
        // HP-37d/e/g/h/k/l/m/n, the five successful controls HP-33n and HP-38e…h, Option K's two successful controls HP-39b/c,
        // the member duplicate refusal's five controls HP-40m…q, the bare-first order HP-35m and its source control HP-35n, and
        // the algorithm body rule's constructed-anew twins HP-15f…j and successful declaration structure cases HP-42a/e/f/g/h/i
        // (that rule made DECON-CACHE-2's HP-15a…e refusals, so the count rose by six; the floor trailed at 221 until 2026-12-08),
        // and the copies' replay controls HP-38i/j/l (2026-12-09), and the `open` step refusal's six controls HP-43s…v/y/z
        // (2026-12-09). The duplicate name rule (owner decision of 2026-12-10, option A-1) made fourteen of these controls
        // refusals — HP-33g/h/i/j/k/n, HP-40n/o/p/q and HP-43u/v/y/z — so the count fell by fourteen.
        const int MinimumStructuralGuards = 223;

        var cases = HostParentDifferentialCorpus.AllCases();
        var lines = GenerateArtifact(cases).Split('\n');
        var guards = lines.Where(line => line.StartsWith("#guard structural hp_", StringComparison.Ordinal)
            && line.Contains(" == some ", StringComparison.Ordinal)).ToList();
        var successes = 0;
        foreach (var hostCase in cases.Where(c => c.Divergence is null))
        {
            var observation = HostParentDifferentialHarness.Observe(hostCase);
            var ofCase = guards.Where(line => line.StartsWith($"#guard structural {hostCase.LeanName} ", StringComparison.Ordinal)).ToList();
            if (!observation.IsSuccess)
            {
                Assert.Null(observation.StructuralIdentity);
                Assert.Empty(ofCase);
                continue;
            }

            successes++;
            var identity = Assert.IsType<string>(observation.StructuralIdentity);
            Assert.Equal($"#guard structural {hostCase.LeanName} == some {LeanAstEncoder.QuoteString(identity)}", Assert.Single(ofCase));
            Assert.True(MetamorphicStructuralIdentity.TryDecode(identity, out var decoded, out var problem), $"{hostCase.Id}: {problem}");
            Assert.True(Result.ValueComparer.Equals(Evaluator.Run(hostCase.Program).Value, decoded), hostCase.Id);
        }

        Assert.Equal(successes, guards.Count);
        Assert.True(successes >= MinimumStructuralGuards,
            $"Structural guards on successful host-parent cases shrank below {MinimumStructuralGuards} (actual {successes}).");
    }

    /// <summary>
    /// KL-07 acceptance, C# half: HP-17a (the two strings <c>a</c>, <c>b</c>) and HP-17b (the ONE
    /// host-built string <c>a', 'b</c>) are different values with one neutral text and the reviewed
    /// identities. The generated artifact pins that neutral text on both, their distinct identities, and
    /// guards that neither Lean value has the other's identity. Substituting either program for the
    /// other in a scratch copy of the artifact fails the structural guard while the neutral guard
    /// still passes (recorded in <c>docs/design/differential-observations.md</c>).
    /// </summary>
    [Fact]
    public void NeutralCollisionPair_SharesTheNeutralTextButNotTheIdentity()
    {
        var twoStrings = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == "HP-17a");
        var oneString = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == "HP-17b");
        Assert.Equal([("HP-17a", "HP-17b")], HostParentDifferentialCorpus.NeutralCollisionPairs);
        Assert.False(Result.ValueComparer.Equals(Evaluator.Run(twoStrings.Program).Value, Evaluator.Run(oneString.Program).Value));

        var left = HostParentDifferentialHarness.Observe(twoStrings);
        var right = HostParentDifferentialHarness.Observe(oneString);
        Assert.Equal("ok raw=L['a', 'b'] n=1", left.Neutral);
        Assert.Equal(left.Neutral, right.Neutral);
        Assert.Equal("kl-struct-v1:3:t1:at1:bl2:0,1,;", left.StructuralIdentity);
        Assert.Equal("kl-struct-v1:2:t6:a', 'bl1:0,;", right.StructuralIdentity);

        string[] expected =
        [
            "#guard obs hp_17a == \"ok raw=L['a', 'b'] n=1\"",
            "#guard structural hp_17a == some \"kl-struct-v1:3:t1:at1:bl2:0,1,;\"",
            "#guard obs hp_17b == \"ok raw=L['a', 'b'] n=1\"",
            "#guard structural hp_17b == some \"kl-struct-v1:2:t6:a', 'bl1:0,;\"",
            "#guard structural hp_17a != some \"kl-struct-v1:2:t6:a', 'bl1:0,;\"",
            "#guard structural hp_17b != some \"kl-struct-v1:3:t1:at1:bl2:0,1,;\"",
        ];
        Assert.Equal(expected, GenerateArtifact([twoStrings, oneString]).Split('\n')
            .Where(line => line.StartsWith("#guard obs ", StringComparison.Ordinal) || line.StartsWith("#guard structural ", StringComparison.Ordinal)));
    }

    /// <summary>
    /// The C# half of each known divergence: the C# routes observe exactly the reviewed C# value, and
    /// it differs from the Lean value the generated artifact pins, so neither side can drift into a
    /// fake agreement (or a different disagreement) unnoticed. The partition is empty today
    /// (<see cref="Partition_DivergentCasesAreExactlyTheReviewedShapes"/>).
    /// </summary>
    [Fact]
    public void KnownDivergences_CSharpObservesExactlyTheReviewedValue()
    {
        var lines = GenerateArtifact(HostParentDifferentialCorpus.AllCases()).Split('\n');
        foreach (var hostCase in HostParentDifferentialCorpus.AllCases().Where(c => c.Divergence is not null))
        {
            var divergence = hostCase.Divergence!;
            Assert.Equal(divergence.CSharpNeutral, HostParentDifferentialHarness.Observe(hostCase).Neutral);
            Assert.Contains($"#guard obs {hostCase.LeanName} == {LeanAstEncoder.QuoteString(divergence.LeanNeutral)}", lines);
            Assert.Contains($"#guard obs {hostCase.LeanName} != {LeanAstEncoder.QuoteString(divergence.CSharpNeutral)}", lines);
        }
    }

    /// <summary>
    /// THE HELD MEMBER CALL'S WITNESSES, AGREED (ledger R-1; owner decision 2026-12-05, Option A). HP-25a…h were the corpus's
    /// reviewed divergences until that decision. Each keeps its forced exposure (only <c>P</c> and <c>Q</c> exported, unlike
    /// the ordinary-source witness W of <c>docs/design/experiments/receiver-head/</c>) and requires of every C# route the
    /// outcome of Lean's model: the late execution under <c>Q</c> selects the held plan's member path again, at the open step
    /// <c>Sub</c> (HP-25a…f) or at the local-only member <c>Mk</c> (HP-25g/h), and is admitted, since an exported calculation
    /// inherits nothing from its reader and reads the plan inside <c>F(1)</c>'s activation (owner decision 2026-12-12,
    /// option B). <c>P</c> and <c>Q</c> are published once each. Until option B both engines refused that execution with
    /// <c>localOnlyProperty</c> (<c>captured</c>), after <c>P</c> was published and before <c>Q</c> was. Being comparable,
    /// each case's generated guards require Lean's neutral text and publications to be these.
    /// </summary>
    [Fact]
    public void HeldMemberCallWitnesses_BothEnginesAdmitTheExecution_WithLeansValueAndPublications()
    {
        var cases = HostParentDifferentialCorpus.AllCases();
        var lines = GenerateArtifact(cases).Split('\n');
        Assert.Equal(["HP-25a", "HP-25b", "HP-25c", "HP-25d", "HP-25e", "HP-25f", "HP-25g", "HP-25h"],
            HeldMemberCallWitnesses.Select(w => w.Id));
        foreach (var (id, neutral) in HeldMemberCallWitnesses)
        {
            var hostCase = cases.Single(c => c.Id == id);
            Assert.Null(hostCase.Divergence);
            Assert.Equal(["P", "Q"], hostCase.WatchedProperties);
            var observation = HostParentDifferentialHarness.Observe(hostCase);
            Assert.Equal(neutral, observation.Neutral);
            Assert.Null(observation.ErrorPayload);
            Assert.Equal((1, 1, 2), (observation.Published("P"), observation.Published("Q"), observation.PublishedTotal));
            var lean = hostCase.LeanName;
            Assert.Contains($"#guard obs {lean} == {LeanAstEncoder.QuoteString(neutral)}", lines);
            Assert.Contains($"#guard cacheEntries {lean} \"P\" == some 1", lines);
            Assert.Contains($"#guard cacheEntries {lean} \"Q\" == some 1", lines);
            Assert.Contains($"#guard cacheTotal {lean} == some 2", lines);
        }
    }

    /// <summary>
    /// THE HELD MEMBER CALL FROM ORDINARY SOURCE, IN BOTH ENGINES (ledger R-1; owner decision 2026-12-05). HP-25o recreates the
    /// tracked replay's witness W with an argument view for the held data. The original source is pinned (<c>docs/design/experiments/receiver-head/witness.kat</c>, compared byte for byte
    /// with <see cref="HostParentDifferentialCorpus.HeldMemberCallWitness"/>) under the front end's own classification, which
    /// Lean's exposure judgment derives too. Each source witness pins, on every C# route, the outcome and publications of the
    /// rule of owner decision 2026-12-12 (option B: an exported calculation inherits nothing from its reader), under which
    /// every execution of a held call is admitted inside its plan's call: W gives WC2's five values (HP-25o), WC1 reads
    /// the stored view count in place of early route selection (HP-25p), WC2 is unchanged (HP-25q), and the repeated
    /// invocation of one held call gives the controls' value, directly and through the opened path (HP-25r, HP-25t; HP-25s
    /// is their control); WC4 (HP-25u) and the two held plans of one path text (HP-25v; through the opened path, HP-25w)
    /// give values too. Each publishes <c>P</c> once, and <c>Q</c> once where <c>Q</c> runs (the controls HP-25q and
    /// HP-25s never read it). Until option B these were the refusals of the brief's table: W refused at the execution's
    /// selection of <c>Mk</c>, WC1 at the first selection, the repeated invocation at its second execution (at <c>Sub</c>
    /// through the opened path), WC4 the reuse of the named alias <c>A</c> before anything published, and the first of two
    /// plans under <c>Q</c>. Being comparable, each case's generated guards require Lean to observe the same.
    /// </summary>
    [Fact]
    public void HeldMemberCallSourceWitnesses_BothEnginesObserveTheReviewedOutcomes()
    {
        var tracked = File.ReadAllText(Path.Combine(RepoRoot.Find(), "docs/design/experiments/receiver-head/witness.kat")).ReplaceLineEndings("\n");
        Assert.Equal(HostParentDifferentialCorpus.HeldMemberCallWitness, tracked);
        // Keep the original program as a control. Its lists finish before A(1) now.
        Assert.Equal("S[7, L[6], L[6], 1, 6]", SemanticExplorerHarness.Neutral(
            Assert.IsType<RunResult.Success>(KatLangEngine.Run(tracked)).Value));
        var cases = HostParentDifferentialCorpus.AllCases();
        var lines = GenerateArtifact(cases).Split('\n');
        foreach (var (id, neutral, q) in new (string, string, int)[]
        {
            ("HP-25o", "ok raw=S[7, 1, 1, 1, 6] n=5", 1),
            ("HP-25p", "ok raw=S[7, 1, 1, 1, 6] n=5", 1),
            ("HP-25q", "ok raw=S[7, 1, 1, 1, 6] n=5", 0),
            ("HP-25r", "ok raw=S[7, 1, 1, 6, 6, 6] n=6", 1),
            ("HP-25s", "ok raw=S[7, 1, 1, 6, 6, 6] n=6", 0),
            ("HP-25t", "ok raw=S[7, 1, 1, 6, 6, 6] n=6", 1),
            ("HP-25u", "ok raw=S[7, 1, 1, 1, 6] n=5", 1),
            ("HP-25v", "ok raw=S[7, 2, 2, 1, 6, 6] n=6", 1),
            ("HP-25w", "ok raw=S[7, 2, 2, 1, 6, 6] n=6", 1),
        })
        {
            var hostCase = cases.Single(c => c.Id == id);
            Assert.True(hostCase.JudgesExposure, id);
            Assert.Null(hostCase.Divergence);
            var observation = HostParentDifferentialHarness.Observe(hostCase);
            Assert.Equal(neutral, observation.Neutral);
            Assert.Null(observation.ErrorPayload);
            Assert.Equal((1, q, 1 + q), (observation.Published("P"), observation.Published("Q"), observation.PublishedTotal));
            var lean = hostCase.LeanName;
            Assert.Contains($"#guard obs {lean} == {LeanAstEncoder.QuoteString(neutral)}", lines);
            Assert.Contains($"#guard cacheEntries {lean} \"P\" == some 1", lines);
            Assert.Contains($"#guard cacheEntries {lean} \"Q\" == some {q}", lines);
        }
    }

    /// <summary>
    /// The first output of HP-25a…h counts a list holding a view. Q reads its cell after A(1). The outcome keeps the owner decision of 2026-12-12
    /// (option B; until then each late execution was refused, at the open step <c>Sub</c> in HP-25a…f and at the local-only
    /// member <c>Mk</c> in HP-25g/h). Reviewed constants: the C# observation, which the generated guards require of Lean.
    /// </summary>
    internal static IReadOnlyList<(string Id, string Neutral)> HeldMemberCallWitnesses { get; } =
    [
        ("HP-25a", "ok raw=S[1, 1, 2] n=1"), ("HP-25b", "ok raw=S[1, 1, 2] n=1"),
        ("HP-25c", "ok raw=S[1, 6, 2] n=1"), ("HP-25d", "ok raw=S[1, 6, 2] n=1"),
        ("HP-25e", "ok raw=S[1, 2, 2] n=1"), ("HP-25f", "ok raw=S[1, 2, 2] n=1"),
        ("HP-25g", "ok raw=S[1, 1, 2] n=1"), ("HP-25h", "ok raw=S[1, 1, 2] n=1"),
    ];

    /// <summary>Encoding is a pure function of the graph: two encodings of one case are identical.</summary>
    [Fact]
    public void Encoding_IsDeterministic_AndEveryCaseEncodes()
    {
        foreach (var hostCase in HostParentDifferentialCorpus.AllCases())
            Assert.Equal(LeanAstEncoder.EncodeExpr(hostCase.Program), LeanAstEncoder.EncodeExpr(hostCase.Program));
    }

    /// <summary>
    /// Declaration fidelity of the encoded corpus itself (HOST-LEAN-O6): a property declared in a host
    /// level carries ONE declaration identity per property OBJECT — the one-object cases (HP-09a,
    /// HP-12c) and the distinct-object cases that share a property, a list or a record copy (HP-08b..d)
    /// alike, the declaring OBJECT being the host token instead (<see cref="HostScopeTokens_FollowScopeObjectIdentity"/>)
    /// — and the fresh-object case (HP-08a) none at all.
    /// </summary>
    [Theory]
    [InlineData("HP-09a", 1, 2)]
    [InlineData("HP-12c", 4, 8)]
    [InlineData("HP-08b", 1, 2)]
    [InlineData("HP-08c", 1, 2)]
    [InlineData("HP-08d", 1, 2)]
    [InlineData("HP-08a", 0, 0)]
    public void HostScopeIdentities_FollowObjectIdentity(string id, int distinctIds, int occurrences)
    {
        var hostCase = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == id);
        var encoded = LeanAstEncoder.EncodeExpr(hostCase.Program);
        var hostLevelIds = Regex.Matches(encoded, @"ScopeCtx\.mk none \[\] \[\] \[(?<props>.*?)\] \[\] \[\] none \(some \(\.host \d+\)\)")
            .SelectMany(m => Regex.Matches(m.Groups["props"].Value, @"identity := some \(\.shared (\d+)\)").Select(x => x.Groups[1].Value))
            .ToList();
        Assert.Equal(occurrences, hostLevelIds.Count);
        Assert.Equal(distinctIds, hostLevelIds.Distinct(StringComparer.Ordinal).Count());
    }

    /// <summary>
    /// HOST-LEAN-O6 encoder fidelity of the corpus itself: the encoded program carries exactly one Lean
    /// host-scope token per original host <see cref="ScopeCtx"/> OBJECT it reaches — one object
    /// reached through several edges (HP-09a, HP-12c, HP-14a, HP-14f) is one token, distinct objects
    /// (fresh, record copies, levels sharing a list or a property, empty levels, ancestors) are
    /// distinct tokens.
    /// </summary>
    [Theory]
    [InlineData("HP-09a", 1)]
    [InlineData("HP-09b", 3)]
    [InlineData("HP-12c", 1)]
    [InlineData("HP-12d", 2)]
    [InlineData("HP-08d", 2)]
    [InlineData("HP-08e", 4)]
    [InlineData("HP-14a", 1)]
    [InlineData("HP-14b", 2)]
    [InlineData("HP-14e", 2)]
    [InlineData("HP-14f", 1)]
    [InlineData("HP-14i", 2)]
    [InlineData("HP-14j", 1)]
    public void HostScopeTokens_FollowScopeObjectIdentity(string id, int tokens)
    {
        var hostCase = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == id);
        var encoded = LeanAstEncoder.EncodeExpr(hostCase.Program);
        var distinct = Regex.Matches(encoded, @"\(some \(\.host (\d+)\)\)").Select(m => int.Parse(m.Groups[1].Value, CultureInfo.InvariantCulture))
            .Distinct().Order().ToList();
        Assert.Equal(Enumerable.Range(0, tokens), distinct);
    }

    /// <summary>
    /// HOST-LEAN-O6 migration and its new witnesses, with the reviewed C# observations. HP-14b was the
    /// pinned divergence (C# <c>err ambiguousOpen</c>, Lean <c>ok raw=7 n=1</c>); its C# expectation is
    /// UNCHANGED and Lean now agrees through the generated guard. HP-14e/g/i separate identities that only
    /// an empty host ANCESTOR distinguishes (cache owner, NEED-04 callable, runtime-alias binding cell);
    /// HP-14f/h/j are their one-object controls. HP-14k/l/o hold a declaration and a copy of it whose nonempty
    /// list is rebuilt alike: one written declaration, so one callable and one provider (the one declaration rule).
    /// </summary>
    [Theory]
    [InlineData("HP-14a", "ok raw=7 n=1")]
    [InlineData("HP-14b", "err ambiguousOpen")]
    [InlineData("HP-14e", "ok raw=S[1, 2] n=2")]
    [InlineData("HP-14f", "ok raw=S[1, 1] n=2")]
    [InlineData("HP-14g", "err type")]
    [InlineData("HP-14h", "ok raw=0 n=1")]
    [InlineData("HP-14i", "err type")]
    [InlineData("HP-14j", "ok raw=0 n=1")]
    [InlineData("HP-14k", "ok raw=0 n=1")]
    [InlineData("HP-14l", "ok raw=0 n=1")]
    [InlineData("HP-14m", "ok raw=0 n=1")]
    [InlineData("HP-14n", "ok raw=0 n=1")]
    [InlineData("HP-14o", "ok raw=7 n=1")]
    [InlineData("HP-14p", "ok raw=7 n=1")]
    [InlineData("HP-14q", "ok raw=S[7, 7] n=2")]
    [InlineData("HP-14r", "ok raw=S[7, 7] n=2")]
    public void HostLeanO6Cases_CSharpObservesTheReviewedValue(string id, string expected)
    {
        var hostCase = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == id);
        Assert.Null(hostCase.Divergence);
        Assert.Equal(expected, HostParentDifferentialHarness.Observe(hostCase).Neutral);
    }

    /// <summary>
    /// KL-04: HP-05j and HP-05k differ ONLY in absent versus explicitly empty exact-owner metadata on
    /// a member naming an input no level binds. C# refuses the first (structured LocalOnlyProperty
    /// payload) and returns 7 for the second, so their encodings must differ exactly there: the
    /// generated guards then pin Lean's outcome on each to these reviewed C# observations.
    /// </summary>
    [Fact]
    public void ExactOwnerListPresence_CasesKeepDistinctEncodingsAndReviewedObservations()
    {
        var absent = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == "HP-05j");
        var empty = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == "HP-05k");
        Assert.Null(absent.Divergence);
        Assert.Null(empty.Divergence);

        var refused = HostParentDifferentialHarness.Observe(absent);
        Assert.Equal("err localOnlyProperty", refused.Neutral);
        Assert.Equal(new SharedErrorPayload("localOnlyProperty", ["L", "captured"], []), refused.ErrorPayload);
        var accepted = HostParentDifferentialHarness.Observe(empty);
        Assert.Equal("ok raw=7 n=1", accepted.Neutral);
        Assert.Null(accepted.ErrorPayload);

        Assert.NotEqual(LeanAstEncoder.EncodeExpr(absent.Program), LeanAstEncoder.EncodeExpr(empty.Program));
        Assert.Equal(
            "(.algorithmExpr (alg [] [] [privateProp \"Box\" (alg [] [] "
            + "[publicLocalProp \"L\" (.localCapturedAncestorParams [\"absent\"]) (alg [] [] [] [.num 7])] [])] "
            + "[(.dotCall (.resolve \"Box\") \"L\" none)]))",
            LeanAstEncoder.EncodeExpr(absent.Program));
        Assert.Equal(
            "(.algorithmExpr (alg [] [] [privateProp \"Box\" (alg [] [] "
            + "[{ (publicLocalProp \"L\" (.localCapturedAncestorParams [\"absent\"]) (alg [] [] [] [.num 7])) with requiredOwnerDepths := some [] }] [])] "
            + "[(.dotCall (.resolve \"Box\") \"L\" none)]))",
            LeanAstEncoder.EncodeExpr(empty.Program));
    }

    /// <summary>
    /// THE ALIAS STUDIES' SOURCE WITNESSES HP-29 TO HP-31, C# half: the reviewed C# observation of each, written by hand from
    /// the source reports (HP-30c and HP-31d by arithmetic), not from a run; the generated guards then require Lean's to be
    /// the same. HP-29a was the
    /// propertyless-alias refusal S6 with <c>aliasReuseRefusal</c>'s placeholder payload and its reason
    /// <c>unnamedAliasReuse</c> (owner decision of 2026-12-04), and HP-29b its reader-first control,
    /// <c>UnknownName(y)</c>; since the owner decision of 2026-12-12 (option B) an exported calculation inherits nothing
    /// from its reader and no retained cell is judged, so both read X's row afresh: <c>[7, 1, 6]</c> and its reader-first
    /// order <c>[7, 6, 1]</c>, with P and X published once each. HP-30a…c read the <c>.Algorithm</c> alias over a
    /// dot-result receiver (and its inert control) by
    /// VALUE, 7 each time; HP-31a…c fail as the activation experiment recorded (arity; missing output twice) and HP-31d returns
    /// F(10) + F(20) = 116 + 196 = 312 (each F(x) = 36 + 8x). Every one is comparable and judged by Lean's exposure judgment.
    /// HP-29c, host-built and so not judged, is pinned by <see cref="UnnamedAliasCollisionControl_CSharpObservesTheConditionalPayload"/>.
    /// </summary>
    [Theory]
    [InlineData("HP-29a", "ok raw=S[7, 1, 6] n=3", null, new string[0], new int[0])]
    [InlineData("HP-29b", "ok raw=S[7, 6, 1] n=3", null, new string[0], new int[0])]
    [InlineData("HP-30a", "ok raw=7 n=1", null, new string[0], new int[0])]
    [InlineData("HP-30b", "ok raw=7 n=1", null, new string[0], new int[0])]
    [InlineData("HP-30c", "ok raw=S[7, 7] n=2", null, new string[0], new int[0])]
    [InlineData("HP-31a", "err arity", "arity", new string[0], new[] { 0, 1 })]
    [InlineData("HP-31b", "err missingOutput", "missingOutput", new string[0], new int[0])]
    [InlineData("HP-31c", "err missingOutput", "missingOutput", new string[0], new int[0])]
    [InlineData("HP-31d", "ok raw=312 n=1", null, new string[0], new int[0])]
    public void AliasStudyWitnesses_CSharpObservesTheReviewedOutcome(string id, string neutral, string? kind, string[] names, int[] counts)
    {
        var hostCase = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == id);
        Assert.Null(hostCase.Divergence);
        Assert.True(hostCase.JudgesExposure, id);
        var observation = HostParentDifferentialHarness.Observe(hostCase);
        Assert.Equal(neutral, observation.Neutral);
        Assert.Equal(kind is null ? null : new SharedErrorPayload(kind, names, counts), observation.ErrorPayload);
    }

    /// <summary>
    /// THE S6 REFUSAL'S COLLISION CONTROL HP-29c, C# half, written by hand: a host-built conditional family's member whose
    /// refusal has the description, name and exposure of HP-29a's former placeholders, so its shared payload is that name
    /// and exposure kind alone, where HP-29a's ended with <c>unnamedAliasReuse</c> until 2026-12-12 (the error's reason
    /// field, which held the exposure reason here, was removed on 2026-12-14). The root
    /// reads a conditional branch's member from outside the branch, a refusal of member accessibility that stays; the
    /// generated guards require Lean's evaluator to observe the same on the same tree.
    /// </summary>
    [Fact]
    public void UnnamedAliasCollisionControl_CSharpObservesTheConditionalPayload()
    {
        var hostCase = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == "HP-29c");
        Assert.Null(hostCase.Divergence);
        Assert.False(hostCase.JudgesExposure);
        var observation = HostParentDifferentialHarness.Observe(hostCase);
        Assert.Equal("err localOnlyProperty", observation.Neutral);
        Assert.Equal(new SharedErrorPayload("localOnlyProperty", ["alias", "conditional"], []), observation.ErrorPayload);
    }

    /// <summary>
    /// THE `.Algorithm` ROUTE CLASSIFICATION'S SOURCE WITNESSES HP-32, C# half (ledger R-1; owner decision 2026-12-04): the
    /// observation Lean reports for each, written by hand from the Lean runs of the comparison
    /// (<c>docs/design/experiments/algorithm-route-admission.md</c>). Until that
    /// decision C# recorded the selected member while the route was only classified, so HP-32a/c/d refused A's reuse with
    /// <c>[A, exported]</c> and published nothing, HP-32b did the same at <c>B(1)</c>, and HP-32e refused it at <c>B(3)</c>
    /// with P alone published. The controls HP-32f/g (the access recorded before the judgment) and HP-32h/i (no retained
    /// cell) observed the same before and after; from the owner decision of 2026-12-07 the refusal of HP-32f/g ended with
    /// the reason <c>namedAliasReuse</c>, because A is an alias with a property of its own. Since the owner decision of
    /// 2026-12-12 (option B) an exported calculation inherits nothing from its reader and no retained cell is judged: P's
    /// calculation evaluates A's row afresh, so HP-32b reads the member under Q (P and Q published once each) and HP-32f/g
    /// return their rows with P published once. The harness compares values and
    /// shared error payloads across the five C# routes, named publications on the generic and optimized routes, and the
    /// total on the suspending async route.
    /// The generated guards check the corresponding Lean observations.
    /// </summary>
    [Theory]
    [InlineData("HP-32a", "ok raw=S[7, L[6], 1, L[6]] n=4", null, new string[0], "P=1 Q=0", 1)]
    [InlineData("HP-32b", "ok raw=S[7, L[6], 1, L[6], 6] n=5", null, new string[0], "P=1 Q=1", 2)]
    [InlineData("HP-32c", "ok raw=S[7, L[6], 5, L[6]] n=4", null, new string[0], "P=1 Q=0", 1)]
    [InlineData("HP-32d", "ok raw=S[7, L[6], 5, L[6]] n=4", null, new string[0], "P=1 Q=0", 1)]
    [InlineData("HP-32e", "ok raw=S[7, L[6], L[6], 1, L[6]] n=5", null, new string[0], "P=1 Q=0 P2=1", 2)]
    [InlineData("HP-32f", "ok raw=S[7, L[6], 6, L[6]] n=4", null, new string[0], "P=1 Q=0", 1)]
    [InlineData("HP-32g", "ok raw=S[7, L[6], 1, L[6]] n=4", null, new string[0], "P=1 Q=0", 1)]
    [InlineData("HP-32h", "ok raw=1 n=1", null, new string[0], "Held=1", 1)]
    [InlineData("HP-32i", "err div0", "div0", new string[0], "Held=1", 1)]
    public void AlgorithmRouteClassificationWitnesses_CSharpObservesLeansOutcome(
        string id, string neutral, string? kind, string[] names, string publications, int total)
    {
        var hostCase = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == id);
        Assert.Null(hostCase.Divergence);
        Assert.True(hostCase.JudgesExposure, id);
        var observation = HostParentDifferentialHarness.Observe(hostCase);
        Assert.Equal(neutral, observation.Neutral);
        Assert.Equal(kind is null ? null : new SharedErrorPayload(kind, names, []), observation.ErrorPayload);
        foreach (var entry in publications.Split(' '))
        {
            var pair = entry.Split('=');
            Assert.Equal(int.Parse(pair[1], CultureInfo.InvariantCulture), observation.Published(pair[0]));
        }
        Assert.Equal(total, observation.PublishedTotal);
    }

    /// <summary>
    /// THE PORTABLE `.Algorithm` ROUTE CASES ARE THE REVIEWED HP-32 PROGRAMS. The AR-R1 witness HP-32a (2026-12-05) and its
    /// controls HP-32f and HP-32g (2026-12-07) are also canonical conformance cases, whose sources are written out
    /// literally in <c>conformance/features/call-reference-demand.json</c>. Each source must be
    /// <see cref="HostParentDifferentialCorpus.AlgorithmRouteWitness"/> with the reviewed operation and held call. Its
    /// elaborated tree must encode to the same Lean term as the host-parent case's tree: once the way the host-parent
    /// artifact encodes a case, and once the way the specification derives its Lean program and root-row facts. Its
    /// hand-written expectations must be that case's reviewed observation (the rows of
    /// <see cref="AlgorithmRouteClassificationWitnesses_CSharpObservesLeansOutcome"/>) over the case's watched names. So the
    /// portable cases and the host-parent cross-checks cannot drift apart.
    /// </summary>
    [Theory]
    [InlineData("algorithm-route-argument-count-permits-binding-reuse", "HP-32a",
        "ok raw=S[7, L[6], 1, L[6]] n=4", null, new string[0], "P=1 Q=0")]
    [InlineData("algorithm-route-value-use-reuses-the-binding", "HP-32f",
        "ok raw=S[7, L[6], 6, L[6]] n=4", null, new string[0], "P=1 Q=0")]
    [InlineData("algorithm-route-dot-form-reuses-the-binding", "HP-32g",
        "ok raw=S[7, L[6], 1, L[6]] n=4", null, new string[0], "P=1 Q=0")]
    public void AlgorithmRoutePortableCases_AreTheReviewedWitnessPrograms(
        string specId, string hostId, string neutral, string? kind, string[] names, string publications)
    {
        var specCase = Assert.Single(LanguageSpecCorpus.AllCases(), c => c.Id == specId);
        var hostCase = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == hostId);
        Assert.True(hostCase.JudgesExposure, hostId);
        Assert.False(HasPreWiredParent(hostCase), hostId);

        var reviewedSource = hostId switch
        {
            "HP-32a" => HostParentDifferentialCorpus.AlgorithmRouteWitness(),
            "HP-32f" => HostParentDifferentialCorpus.AlgorithmRouteWitness(args: "v + 0"),
            "HP-32g" => HostParentDifferentialCorpus.AlgorithmRouteWitness(callee: "Box.Algorithm(5)"),
            _ => throw new ArgumentOutOfRangeException(nameof(hostId)),
        };
        Assert.Equal(reviewedSource, specCase.Source);
        var hostRoot = Assert.IsType<Expr.AlgorithmExpr>(hostCase.Program).Algorithm;
        Assert.Equal(LeanAstEncoder.EncodeExpr(hostCase.Program),
            LeanAstEncoder.EncodeExpr(new Expr.AlgorithmExpr(SourceProvenance.ParseValid(specCase.Source).Root)));
        Assert.Equal(LeanAstEncoder.EncodeProgram(hostRoot), specCase.LeanProgram);
        Assert.Equal(LeanAstEncoder.EncodeRootRowInputs(hostRoot), specCase.LeanRootRows);

        Assert.Equal(neutral, specCase.CanonicalNeutral);
        Assert.Equal(kind is null ? null : new SharedErrorPayload(kind, names, []), specCase.ExpectedErrorPayload);
        var portable = Assert.IsType<CachePublicationExpectation>(specCase.ExpectedCachePublications);
        Assert.Equal(CachePublicationExpectation.Parse(publications).Entries, portable.Entries);
        Assert.Equal(hostCase.WatchedProperties.Order(StringComparer.Ordinal), portable.Entries.Select(entry => entry.Name));
    }

    /// <summary>
    /// HP-39 IS OPTION K'S PORTABLE CASE AND ITS TWO PROBES (owner decision recorded 2026-12-06). The case
    /// <c>exported-property-reads-through-callable-of-its-own-call</c> (named <c>…-refused-through-…</c> until the owner
    /// decision of 2026-12-12, option B, under which its exported calculation inherits nothing from its reader and its row
    /// returns the probes' value) and its probes are written out literally in
    /// <c>conformance/features/call-reference-demand.json</c>; the probes run in the source runner only, and HP-39 makes
    /// them durable Lean checks. Each row's source must be the JSON text — the case's source for HP-39a (<paramref name="probeIndex"/>
    /// -1), the probe's for HP-39b/c — and it must be <see cref="HostParentDifferentialCorpus.OptionKWorksheet"/> over the
    /// worksheet's one common prefix with the reviewed rows. The source, parsed independently here, must encode to the same
    /// Lean term as the host-parent tree (and, for the case, to the specification's derived program and root-row facts),
    /// and the C# observation must be the hand-written expectation: <c>ok raw=1 n=1</c> with P published once for the case
    /// and for each probe. So the generated host-parent guards check exactly the programs the source runner runs, and the
    /// two cannot drift apart.
    /// </summary>
    [Theory]
    [InlineData("HP-39a", -1, "B(1)", "ok raw=1 n=1", null, new string[0], 1)]
    [InlineData("HP-39b", 0, "F.P", "ok raw=1 n=1", null, new string[0], 1)]
    [InlineData("HP-39c", 1, "C = F(2).Algorithm\nC(1)", "ok raw=1 n=1", null, new string[0], 1)]
    public void OptionKPortableCase_HostParentRowsAreItsWorksheetAndProbes(
        string hostId, int probeIndex, string rows, string neutral, string? kind, string[] names, int publishedP)
    {
        var specCase = Assert.Single(LanguageSpecCorpus.AllCases(), c => c.Id == "exported-property-reads-through-callable-of-its-own-call");
        var hostCase = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == hostId);
        Assert.True(hostCase.JudgesExposure, hostId);
        Assert.False(HasPreWiredParent(hostCase), hostId);
        Assert.Equal(new[] { "P" }, hostCase.WatchedProperties);

        Assert.Equal(2, specCase.Probes.Count);
        var source = probeIndex < 0 ? specCase.Source : specCase.Probes[probeIndex].Probe;
        Assert.Equal(HostParentDifferentialCorpus.OptionKWorksheet(rows), source);
        Assert.StartsWith(HostParentDifferentialCorpus.OptionKWorksheetPrefix, source, StringComparison.Ordinal);
        Assert.Equal(neutral, probeIndex < 0 ? specCase.CanonicalNeutral : specCase.Probes[probeIndex].ExpectedNeutral);

        Assert.Equal(LeanAstEncoder.EncodeExpr(hostCase.Program),
            LeanAstEncoder.EncodeExpr(new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root)));
        if (probeIndex < 0)
        {
            var hostRoot = Assert.IsType<Expr.AlgorithmExpr>(hostCase.Program).Algorithm;
            Assert.Equal(LeanAstEncoder.EncodeProgram(hostRoot), specCase.LeanProgram);
            Assert.Equal(LeanAstEncoder.EncodeRootRowInputs(hostRoot), specCase.LeanRootRows);
            Assert.Equal(kind is null ? null : new SharedErrorPayload(kind, names, []), specCase.ExpectedErrorPayload);
            var portable = Assert.IsType<CachePublicationExpectation>(specCase.ExpectedCachePublications);
            Assert.Equal(CachePublicationExpectation.Parse($"P={publishedP}").Entries, portable.Entries);
        }

        var observation = HostParentDifferentialHarness.Observe(hostCase);
        Assert.Equal(neutral, observation.Neutral);
        Assert.Equal(kind is null ? null : new SharedErrorPayload(kind, names, []), observation.ErrorPayload);
        Assert.Equal(publishedP, observation.Published("P"));
        Assert.Equal(publishedP, observation.PublishedTotal);
    }

    /// <summary>
    /// THE DUPLICATE NAME RULE OVER THE STRUCTURAL PARENT SEARCH'S PROGRAMS HP-33, C# half (owner decision 2026-12-10, option
    /// A-1): the reviewed C# observation of each, written by hand, not from a run; the generated guards then require Lean's to
    /// be the same. Each program holds a level that declares a name twice, and a child looks a name up through that level's
    /// structure. Every one is refused at admission naming the repeated name, with nothing published, whatever the lookup
    /// is: the value read (HP-33a, HP-33d), an <c>open</c> target's head (HP-33b, HP-33e, and HP-33f's dotted <c>M.N</c>), a
    /// static reference's head in an open target's structure (HP-33c, and through a pre-wired host level HP-33l's name run,
    /// HP-33m's member path and HP-33o's dotted target's receiver), a read that a nearer declaration of the name answers
    /// (HP-33g, HP-33i, HP-33j, HP-33n) and a read of another name the level declares once (HP-33h, HP-33k). Every case is
    /// comparable; none judges exposure.
    /// </summary>
    [Theory]
    [InlineData("HP-33a", "D")]
    [InlineData("HP-33b", "Lib")]
    [InlineData("HP-33c", "Lib")]
    [InlineData("HP-33d", "V")]
    [InlineData("HP-33e", "M")]
    [InlineData("HP-33f", "M")]
    [InlineData("HP-33g", "V")]
    [InlineData("HP-33h", "W")]
    [InlineData("HP-33i", "M")]
    [InlineData("HP-33j", "D")]
    [InlineData("HP-33k", "E")]
    [InlineData("HP-33l", "M")]
    [InlineData("HP-33m", "M")]
    [InlineData("HP-33n", "M")]
    [InlineData("HP-33o", "M")]
    public void ParentSearchDuplicateWitnesses_CSharpObservesTheReviewedOutcome(string id, string duplicate)
    {
        var hostCase = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == id);
        Assert.Null(hostCase.Divergence);
        Assert.False(hostCase.JudgesExposure, id);
        var observation = HostParentDifferentialHarness.Observe(hostCase);
        Assert.Equal("err duplicateProperty", observation.Neutral);
        Assert.Equal(new SharedErrorPayload("duplicateProperty", [duplicate], []), observation.ErrorPayload);
        Assert.Equal(0, observation.PublishedTotal);
    }

    /// <summary>
    /// THE DUPLICATE NAME RULE OVER THE DIRECT MEMBER SELECTION'S PROGRAMS HP-40, C# half (owner decision 2026-12-10, option
    /// A-1): the reviewed C# observation of each, written by hand, not from a run; the generated guards then require Lean's to
    /// be the same. <c>Mid</c> declares a name twice, in either order, and the program is refused at admission naming it,
    /// with nothing published, whatever it does with <c>Mid</c>: a value read of the name (HP-40a, HP-40b), a member call
    /// (HP-40c), a callee (HP-40d), a receiver navigated on (HP-40e), under an alias receiver (HP-40f), as an alias's target
    /// (HP-40g), under a parameter receiver (HP-40h), spelled like an intrinsic (HP-40i, HP-40j), with declarations that
    /// would each fail (HP-40k), beside a lexical extension (HP-40l), a read of another member (HP-40n, HP-40o), a miss that
    /// the extension would answer (HP-40p) and a selection that is never demanded (HP-40q). The control declares the name
    /// once and selects it (HP-40m: 1). Every case is comparable; none judges exposure.
    /// </summary>
    [Theory]
    [InlineData("HP-40a", "err duplicateProperty", "D")]
    [InlineData("HP-40b", "err duplicateProperty", "D")]
    [InlineData("HP-40c", "err duplicateProperty", "D")]
    [InlineData("HP-40d", "err duplicateProperty", "D")]
    [InlineData("HP-40e", "err duplicateProperty", "D")]
    [InlineData("HP-40f", "err duplicateProperty", "D")]
    [InlineData("HP-40g", "err duplicateProperty", "D")]
    [InlineData("HP-40h", "err duplicateProperty", "D")]
    [InlineData("HP-40i", "err duplicateProperty", "string")]
    [InlineData("HP-40j", "err duplicateProperty", "Algorithm")]
    [InlineData("HP-40k", "err duplicateProperty", "D")]
    [InlineData("HP-40l", "err duplicateProperty", "D")]
    [InlineData("HP-40m", "ok raw=1 n=1", null)]
    [InlineData("HP-40n", "err duplicateProperty", "D")]
    [InlineData("HP-40o", "err duplicateProperty", "E")]
    [InlineData("HP-40p", "err duplicateProperty", "E")]
    [InlineData("HP-40q", "err duplicateProperty", "D")]
    public void MemberDuplicateWitnesses_CSharpObservesTheReviewedOutcome(string id, string neutral, string? duplicate)
    {
        var hostCase = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == id);
        Assert.Null(hostCase.Divergence);
        Assert.False(hostCase.JudgesExposure, id);
        var observation = HostParentDifferentialHarness.Observe(hostCase);
        Assert.Equal(neutral, observation.Neutral);
        Assert.Equal(duplicate is null ? null : new SharedErrorPayload("duplicateProperty", [duplicate], []), observation.ErrorPayload);
        if (duplicate is not null)
            Assert.Equal(0, observation.PublishedTotal);
    }

    /// <summary>
    /// THE DUPLICATE NAME RULE OVER THE <c>open</c> TARGET'S PROGRAMS HP-43, C# half (owner decision 2026-12-10, option A-1):
    /// the reviewed C# observation of each, written by hand, not from a run; the generated guards then require Lean's to be
    /// the same. <c>Mid</c> declares a name twice, in either order, and the program is refused at admission naming it, with
    /// nothing published, whatever its <c>open</c> target does: step through the name, written (HP-43a…f) or crossed through
    /// a reference (HP-43g…m), beside a sibling target or a farther level that provides the name read (HP-43n, HP-43o), with
    /// declarations whose members would each fail (HP-43p), step through another member (HP-43u, HP-43v), miss (HP-43w,
    /// HP-43aa, and HP-43x's crossed <c>.Algorithm</c>), go unconsulted (HP-43y) or stand behind an own declaration of the
    /// name read (HP-43z). A pre-wired level that declares the head twice is named first, before the head's own duplicate
    /// (HP-43q, HP-43r). The controls open one declaration (HP-43s, HP-43t: 1). Every case is comparable; none judges
    /// exposure.
    /// </summary>
    [Theory]
    [InlineData("HP-43a", "err duplicateProperty", "D")]
    [InlineData("HP-43b", "err duplicateProperty", "D")]
    [InlineData("HP-43c", "err duplicateProperty", "D")]
    [InlineData("HP-43d", "err duplicateProperty", "D")]
    [InlineData("HP-43e", "err duplicateProperty", "Algorithm")]
    [InlineData("HP-43f", "err duplicateProperty", "D")]
    [InlineData("HP-43g", "err duplicateProperty", "D")]
    [InlineData("HP-43h", "err duplicateProperty", "D")]
    [InlineData("HP-43i", "err duplicateProperty", "D")]
    [InlineData("HP-43j", "err duplicateProperty", "D")]
    [InlineData("HP-43k", "err duplicateProperty", "D")]
    [InlineData("HP-43l", "err duplicateProperty", "Algorithm")]
    [InlineData("HP-43m", "err duplicateProperty", "D")]
    [InlineData("HP-43n", "err duplicateProperty", "D")]
    [InlineData("HP-43o", "err duplicateProperty", "D")]
    [InlineData("HP-43p", "err duplicateProperty", "D")]
    [InlineData("HP-43q", "err duplicateProperty", "Mid")]
    [InlineData("HP-43r", "err duplicateProperty", "Mid")]
    [InlineData("HP-43s", "ok raw=1 n=1", null)]
    [InlineData("HP-43t", "ok raw=1 n=1", null)]
    [InlineData("HP-43u", "err duplicateProperty", "D")]
    [InlineData("HP-43v", "err duplicateProperty", "E")]
    [InlineData("HP-43w", "err duplicateProperty", "E")]
    [InlineData("HP-43x", "err duplicateProperty", "E")]
    [InlineData("HP-43y", "err duplicateProperty", "D")]
    [InlineData("HP-43z", "err duplicateProperty", "D")]
    [InlineData("HP-43aa", "err duplicateProperty", "E")]
    public void OpenTargetDuplicateWitnesses_CSharpObservesTheReviewedOutcome(string id, string neutral, string? duplicate)
    {
        var hostCase = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == id);
        Assert.Null(hostCase.Divergence);
        Assert.False(hostCase.JudgesExposure, id);
        var observation = HostParentDifferentialHarness.Observe(hostCase);
        Assert.Equal(neutral, observation.Neutral);
        Assert.Equal(duplicate is null ? null : new SharedErrorPayload("duplicateProperty", [duplicate], []), observation.ErrorPayload);
        if (duplicate is not null)
            Assert.Equal(0, observation.PublishedTotal);
    }

    /// <summary>
    /// A DUPLICATE NAME BEFORE A MISSING OUTPUT HP-41, C# half (owner decision 2026-12-10, option A-1): the reviewed C#
    /// observation of each, written by hand, not from a run; the generated guards then require Lean's to be the same. The
    /// body <c>{ D = 1 / D = 2 }</c> with no written output breaks two rules, and the duplicate name is admission's, checked
    /// before any reader enters the body: the program is refused naming <c>D</c> when the body is read as the property
    /// <c>Mid</c> (HP-41a), evaluated as the program's anonymous row (HP-41b) and called as <c>Mid()</c> (HP-41c), where the
    /// missing output is a reader's or the call's own, later, error. Each observation is the structured error with its
    /// payload, the same on every C# route (the harness requires it), and nothing is published. Every case is comparable;
    /// none judges exposure.
    /// </summary>
    [Theory]
    [InlineData("HP-41a")]
    [InlineData("HP-41b")]
    [InlineData("HP-41c")]
    public void DuplicateBeforeMissingOutputWitnesses_CSharpObservesTheReviewedOutcome(string id)
    {
        var hostCase = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == id);
        Assert.Null(hostCase.Divergence);
        Assert.False(hostCase.JudgesExposure, id);
        var observation = HostParentDifferentialHarness.Observe(hostCase);
        Assert.Equal("err duplicateProperty", observation.Neutral);
        Assert.Equal(new SharedErrorPayload("duplicateProperty", ["D"], []), observation.ErrorPayload);
        Assert.Equal(0, observation.PublishedTotal);
    }

    /// <summary>
    /// HP-41's three programs hold ONE body object, <c>{ D = 1 / D = 2 }</c> with no written output, parameter, open or
    /// wired parent, and reach it through exactly the three readers they name: the property read <c>Mid</c> (HP-41a), the
    /// program's anonymous row (HP-41b) and the explicit zero-argument call <c>Mid()</c> (HP-41c). None selects a member of
    /// the body or looks a name up through it.
    /// </summary>
    [Fact]
    public void DuplicateBeforeMissingOutputWitnesses_ReachOneMalformedBody_ThroughTheirThreeReaders()
    {
        static Algorithm.User Root(string id) => Assert.IsType<Algorithm.User>(Assert.IsType<Expr.AlgorithmExpr>(
            HostParentDifferentialCorpus.AllCases().Single(c => c.Id == id).Program).Algorithm);

        var read = Root("HP-41a");
        var row = Root("HP-41b");
        var call = Root("HP-41c");

        var body = Assert.IsType<Algorithm.User>(Assert.Single(read.Properties, static p => p.Name == "Mid").Value);
        Assert.Equal(["D", "D"], body.Properties.Select(static p => p.Name));
        Assert.All(body.Properties, static p => Assert.Single(Assert.IsType<Algorithm.User>(p.Value).Output));
        Assert.Empty(body.Output);
        Assert.Empty(body.ParameterPatterns);
        Assert.Empty(body.Opens);
        Assert.Null(body.Parent);

        Assert.Single(read.Properties);
        Assert.Equal("Mid", Assert.IsType<Expr.Resolve>(Assert.Single(read.Output)).Name);
        Assert.Empty(row.Properties);
        Assert.Same(body, Assert.IsType<Expr.AlgorithmExpr>(Assert.Single(row.Output)).Algorithm);
        Assert.Same(body, Assert.Single(call.Properties, static p => p.Name == "Mid").Value);
        Assert.Single(call.Properties);
        var invocation = Assert.IsType<Expr.Call>(Assert.Single(call.Output));
        Assert.Equal("Mid", Assert.IsType<Expr.Resolve>(invocation.Function).Name);
        Assert.Empty(invocation.Args);
    }

    /// <summary>
    /// THE EXPOSURE JUDGMENT ON THE MATCHED INPUTS (Q-59). Exactly the programs of HP-19 to HP-32, HP-35 and HP-39 whose trees
    /// are the front end's own classification of ordinary source claim <see cref="HostParentCase.JudgesExposure"/>, none of
    /// them has a host-wired parent, and the artifact guards <c>exposureAgrees</c> once for each and for no other case. Two
    /// oracles fix that cohort, and neither is the claim or the Lean comparison it requests (in the 392-case recount it also
    /// accepted 92 host-built trees whose carried metadata matched the derivation, HP-29c among them): the reviewed list below,
    /// in corpus order, and the corpus's classification provenance (<see cref="HostParentDifferentialCorpus.ClassifiedSourceOf"/>),
    /// each record of which is checked by parsing its source again. The other cases of those families are mis-exposed or
    /// renamed source trees, a host-wired tree (HP-22v) or a host-built tree (HP-29c), which the judgment does not concern.
    /// Each judged program whose tree carries a local-only member — the second reviewed list — also guards that the tree with
    /// every member exported fails the comparison, so the judgment is not vacuous on it. The corpus-wide Q-59 comparison skips
    /// host-parent trees, so these are the programs' only exposure checks.
    /// <see cref="ExposureJudgmentCohort_RefusesADroppedOrErasedControlAndAnAdmittedWrongTree"/> shows that the cohort check
    /// fails when a judged control is dropped, left unreviewed or erased, or a wrong tree is admitted.
    /// </summary>
    [Fact]
    public void ExposureJudgment_IsGuardedOnExactlyTheSourceWitnesses()
    {
        var cases = HostParentDifferentialCorpus.AllCases();
        Assert.Equal(99, ReviewedExposureJudged.Length);
        Assert.Equal(92, ReviewedExposureLocalOnly.Length);
        Assert.Empty(ExposureJudgmentCohortViolations(cases, ReviewedExposureJudged, ReviewedExposureLocalOnly));

        // Every provenance record is the front end's classification of its source: a fresh clean parse encodes alike.
        foreach (var hostCase in cases)
        {
            if (HostParentDifferentialCorpus.ClassifiedSourceOf(hostCase.Program) is not { } source)
                continue;
            Assert.Equal(LeanAstEncoder.EncodeExpr(new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root)),
                LeanAstEncoder.EncodeExpr(hostCase.Program));
        }

        var lines = GenerateArtifact(cases).Split('\n');
        Assert.Equal(ReviewedExposureJudged.Select(id => ExposureJudgmentGuard(cases.Single(c => c.Id == id).LeanName)),
            lines.Where(line => line.StartsWith("#guard exposureAgrees ", StringComparison.Ordinal)));
        Assert.Equal(ReviewedExposureLocalOnly.Select(id => ExposureJudgmentControlGuard(cases.Single(c => c.Id == id).LeanName)),
            lines.Where(line => line.StartsWith("#guard !exposureAgrees ", StringComparison.Ordinal)));
    }

    /// <summary>
    /// NEGATIVE CONTROLS OF THE JUDGED COHORT, in memory (the corpus is untouched). Each variant changes one case, or the
    /// reviewed lists, and must fail <see cref="ExposureJudgmentCohortViolations"/> with exactly the listed checks, each naming
    /// the case. <c>dropped</c>: HP-19g no longer claims the judgment, so its two guards would disappear. <c>unreviewed</c>:
    /// the same with HP-19g also left out of both reviewed lists, the state of HP-19's and HP-20's correctly classified
    /// controls until 2026-12-08, which only the provenance record catches. <c>erased</c>: HP-19g keeps its claim but runs
    /// HP-19a's tree, its source with <c>F.P</c>'s local-only exposure erased; the artifact would still print
    /// <c>#guard exposureAgrees hp_19g</c>, which Lean refuses on that tree, and the provenance record catches it in C#.
    /// <c>mis-exposed</c>: HP-19a, a mis-exposed sibling, claims the judgment. <c>host-built</c>: HP-29c claims it, a host-built
    /// tree that Lean's comparison accepts, so <c>exposureAgrees</c> could not have selected the cohort itself.
    /// </summary>
    [Theory]
    [InlineData("dropped", "HP-19g", "claim,local-only")]
    [InlineData("unreviewed", "HP-19g", "provenance")]
    [InlineData("erased", "HP-19g", "provenance")]
    [InlineData("mis-exposed", "HP-19a", "claim,local-only")]
    [InlineData("host-built", "HP-29c", "claim")]
    public void ExposureJudgmentCohort_RefusesADroppedOrErasedControlAndAnAdmittedWrongTree(string variant, string id, string checks)
    {
        var cases = HostParentDifferentialCorpus.AllCases();
        HostParentCase Named(string name) => cases.Single(c => c.Id == name);
        var erasedTree = Named("HP-19a").Program;
        // The premises: HP-19a is HP-19g's source with F.P exported, and neither it nor HP-29c has a provenance record.
        Assert.NotNull(HostParentDifferentialCorpus.ClassifiedSourceOf(Named("HP-19g").Program));
        Assert.Null(HostParentDifferentialCorpus.ClassifiedSourceOf(erasedTree));
        Assert.Null(HostParentDifferentialCorpus.ClassifiedSourceOf(Named("HP-29c").Program));
        Assert.True(CarriesLocalOnlyMember(erasedTree));
        Assert.False(CarriesLocalOnlyMember(Named("HP-29c").Program));
        Assert.NotEqual(LeanAstEncoder.EncodeExpr(Named("HP-19g").Program), LeanAstEncoder.EncodeExpr(erasedTree));

        var variantCases = cases.Select(c => c.Id != id ? c : variant switch
        {
            "dropped" or "unreviewed" => c with { JudgesExposure = false },
            "erased" => c with { Program = erasedTree },
            "mis-exposed" or "host-built" => c with { JudgesExposure = true },
            _ => throw new ArgumentOutOfRangeException(nameof(variant), variant, "Unknown variant."),
        }).ToList();
        var judged = variant == "unreviewed" ? ReviewedExposureJudged.Where(c => c != id).ToArray() : ReviewedExposureJudged;
        var localOnly = variant == "unreviewed" ? ReviewedExposureLocalOnly.Where(c => c != id).ToArray() : ReviewedExposureLocalOnly;

        var violations = ExposureJudgmentCohortViolations(variantCases, judged, localOnly);
        Assert.Equal(checks.Split(','), violations.Select(v => v.Check));
        Assert.All(violations, v => Assert.Contains(id, v.Message, StringComparison.Ordinal));
    }

    /// <summary>
    /// The reviewed programs of HP-19 to HP-32, HP-35 and HP-39 that are the front end's own classification of ordinary source,
    /// in corpus order: the cohort that claims <see cref="HostParentCase.JudgesExposure"/>.
    /// </summary>
    private static readonly string[] ReviewedExposureJudged = ReviewedExposureCohort(localOnly: false);

    /// <summary>The reviewed judged programs whose trees carry a local-only member, in corpus order.</summary>
    private static readonly string[] ReviewedExposureLocalOnly = ReviewedExposureCohort(localOnly: true);

    private static string[] ReviewedExposureCohort(bool localOnly)
    {
        // HP-19's and HP-20's correctly classified controls (judged since 2026-12-08): the witness, the lazy witness, the
        // forwarded list in three row orders and the member witness; the open witness and the exported member of a local-only
        // provider.
        string[] retainedCellControls = ["HP-19g", "HP-19n", "HP-19r", "HP-19s", "HP-19t", "HP-19w"];
        string[] openRouteControls = ["HP-20c", "HP-20g"];
        // HP-22l left the cohort with the owner decision of 2026-12-09 (Option B): its source is refused before it runs, and
        // its tree is a host tree.
        string[] openTargetControls = ["HP-22m", "HP-22p", "HP-22q", "HP-22r", "HP-22s", "HP-22t", "HP-22u", "HP-22w", "HP-22x", "HP-22y"];
        string[] returnedCallables = ["HP-23a", "HP-23b", "HP-23c", "HP-23d", "HP-23e", "HP-23f", "HP-23g", "HP-23h", "HP-23l", "HP-23n", "HP-23m"];
        string[] receivers =
        [
            "HP-24a", "HP-24b", "HP-24d", "HP-24e", "HP-24f", "HP-24g", "HP-24h", "HP-24i", "HP-24k", "HP-24l", "HP-24m", "HP-24n",
            "HP-24o", "HP-24q", "HP-24r",
        ];
        string[] earlyRouteControls = ["HP-25i", "HP-25n"];
        string[] heldMemberCall = ["HP-25o", "HP-25p", "HP-25q", "HP-25r", "HP-25s", "HP-25t", "HP-25u", "HP-25v", "HP-25w", "HP-25x"];
        string[] furtherReceivers = ["HP-26a", "HP-26c", "HP-26d", "HP-26e", "HP-26g", "HP-26h", "HP-26i", "HP-26k", "HP-26l"];
        string[] plainSites = ["HP-27a", "HP-27c", "HP-27d"];
        string[] invokeSites = ["HP-28a", "HP-28b", "HP-28c", "HP-28d", "HP-28e", "HP-28g", "HP-28h"];
        string[] algorithmRoute = ["HP-32a", "HP-32b", "HP-32c", "HP-32d", "HP-32e", "HP-32f", "HP-32g", "HP-32h", "HP-32i"];
        // The ordinary-source controls of the host-built `.Algorithm` member routes (no local-only member).
        string[] algorithmMemberRoute = ["HP-35k", "HP-35l", "HP-35n"];
        // Option K's worksheet and its two successful controls (G reads F's y in each).
        string[] optionK = ["HP-39a", "HP-39b", "HP-39c"];
        // Every judged program of HP-19 to HP-28 declares a member that reads an enclosing parameter (A, Mk, Z, G, H, Sub,
        // Inner, L, C or Sel), and so does every source witness of HP-29 to HP-32 but HP-30a…c and HP-31a, and every HP-39
        // program (G).
        string[] r1Families =
        [
            .. retainedCellControls, .. openRouteControls, .. openTargetControls, .. returnedCallables, .. receivers,
            .. earlyRouteControls, .. heldMemberCall, .. furtherReceivers, .. plainSites, .. invokeSites,
        ];
        return localOnly
            ? [.. r1Families, "HP-29a", "HP-29b", "HP-31b", "HP-31c", "HP-31d", .. algorithmRoute, .. optionK]
            : [.. r1Families, "HP-29a", "HP-29b", "HP-30a", "HP-30b", "HP-30c", "HP-31a", "HP-31b", "HP-31c", "HP-31d", .. algorithmRoute, .. algorithmMemberRoute, .. optionK];
    }

    /// <summary>
    /// How <paramref name="cases"/> departs from the judged cohort <paramref name="judged"/>, each departure named by its check:
    /// <c>claim</c>, the cases claiming <see cref="HostParentCase.JudgesExposure"/> are not <paramref name="judged"/>;
    /// <c>provenance</c>, the cases with a classification provenance record are not; <c>host-wired</c>, a claiming case has a
    /// pre-wired parent; <c>local-only</c>, the claiming cases that carry a local-only member are not <paramref name="localOnly"/>.
    /// </summary>
    private static List<(string Check, string Message)> ExposureJudgmentCohortViolations(
        IReadOnlyList<HostParentCase> cases, IReadOnlyList<string> judged, IReadOnlyList<string> localOnly)
    {
        var violations = new List<(string Check, string Message)>();
        void Compare(string check, IReadOnlyList<string> expected, IEnumerable<string> actual)
        {
            var observed = actual.ToList();
            if (observed.SequenceEqual(expected, StringComparer.Ordinal))
                return;
            var missing = expected.Except(observed, StringComparer.Ordinal);
            var extra = observed.Except(expected, StringComparer.Ordinal);
            violations.Add((check, $"{check}: missing [{string.Join(", ", missing)}], extra [{string.Join(", ", extra)}]"));
        }

        Compare("claim", judged, cases.Where(c => c.JudgesExposure).Select(c => c.Id));
        Compare("provenance", judged, cases.Where(c => HostParentDifferentialCorpus.ClassifiedSourceOf(c.Program) is not null).Select(c => c.Id));
        foreach (var wired in cases.Where(c => c.JudgesExposure && HasPreWiredParent(c)))
            violations.Add(("host-wired", $"host-wired: {wired.Id} claims the judgment"));
        Compare("local-only", localOnly, cases.Where(c => c.JudgesExposure && CarriesLocalOnlyMember(c.Program)).Select(c => c.Id));
        return violations;
    }

    /// <summary>
    /// C# only. THE FORMER PARKED-CHASE WITNESSES HP-31a…c ON THE FORCED ASYNC TWIN. Each fixture's asynchronous
    /// resolutions retry 5/3/4 times (<c>ResolutionRetries</c>). Until owner decision C2-1 (2026-12-10) an <c>.Algorithm</c>
    /// link's route decision projected its alias receiver inside the asking chase, so one chase made the chain's projections
    /// and those retries resumed 3/1/2 parked chases (<c>ParkedChaseResumes</c>, the test-only count of successful
    /// <c>TryResume</c> calls; 54/21/32 counted chase work, 69/22/36 when <c>TryResume</c> declined every parked chase,
    /// measured 2026-12-04). Since C2-1 a route decision reads its receiver's STATIC structure and projects nothing: a link
    /// over a runtime alias is RUNTIME at once, and each alias's projection runs in the resolution that reads that alias,
    /// whose FIRST attempt reports the pending cell — before the attempt record exists, so nothing parks — and whose retry
    /// succeeds. So no chase is parked or resumed, and the counted chase work (alias visits, route decisions and resumes) is
    /// 43/22/36, never above the old fresh-chase measurement (measured by an instrumented scratch copy on 2026-12-11, which
    /// also found the same payloads, steps, ticks and retry counts before and after). Since the removal of the bookkeeping
    /// of detached evaluation (2026-12-13) it is 43/19/27: a retained alias cell's computation no longer bypasses the pure
    /// alias memos to repeat its input record (the former <c>AliasMemoDetached</c>), and every other observation of the
    /// three cases is unchanged. The generic route neither retries nor resumes.
    /// <c>CallableAliasBindingIndirectionTests.ParkedChaseCases</c> pins programs whose chases do park.
    /// </summary>
    [Theory]
    [InlineData("HP-31a", 5, 0, 69)]
    [InlineData("HP-31b", 3, 0, 22)]
    [InlineData("HP-31c", 4, 0, 36)]
    public async Task ParkedChaseWitnesses_RetryWithoutParking_SinceRouteDecisionsProjectNothing(
        string id, long retries, int resumes, long freshChaseWork)
    {
        var hostCase = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == id);
        var (generic, genericBudget) = Evaluator.RunCountedObserved(hostCase.Program, enableOptimizations: false);
        var (twin, twinBudget) = await Evaluator.RunCountedObservedAsync(hostCase.Program,
            zeroArgPropertyResultCache: new Evaluation.Caching.RunScopedAsyncZeroArgPropertyResultCache());
        Assert.False(genericBudget.IsAsynchronousRun);
        Assert.True(twinBudget.IsAsynchronousRun);
        Assert.True(generic.IsError && twin.IsError, id);
        DifferentialErrors.RequireAgreement(id, generic.Error, twin.Error);
        Assert.Equal((0L, 0), (genericBudget.ResolutionRetries, genericBudget.ParkedChaseResumes));
        Assert.Equal((retries, resumes), (twinBudget.ResolutionRetries, twinBudget.ParkedChaseResumes));
        Assert.InRange(twinBudget.AliasChaseVisits, 1, freshChaseWork);
    }

    /// <summary>
    /// The cases with a reviewed <c>tick()</c> count (<see cref="HostParentCase.ExpectedTickCount"/>), in corpus order. Each
    /// has a <see cref="TickGuard"/> compared with C#. The list is pinned so that a count cannot be added or removed
    /// unnoticed; removing one from a case that names a tick builtin also stops the generation (<see cref="ReviewedTicks"/>).
    /// </summary>
    private static readonly string[] ReviewedTickCases =
    [
        "HP-01c", "HP-05a", "HP-05b", "HP-06a", "HP-06b", "HP-06c", "HP-06d", "HP-08a", "HP-08b", "HP-08c", "HP-08d",
        "HP-08e", "HP-08k", "HP-09a", "HP-09b", "HP-09c", "HP-10g", "HP-14c", "HP-14d", "HP-14e", "HP-14f", "HP-18k",
        "HP-19z", "HP-20f", "HP-21a", "HP-23m", "HP-24e", "HP-24m", "HP-28a", "HP-28b", "HP-28c", "HP-28d", "HP-28e",
        "HP-28f", "HP-28g", "HP-28h", "HP-34m", "HP-34n", "HP-34v", "HP-35c", "HP-35d", "HP-35l", "HP-35m", "HP-35n",
        "HP-36t", "HP-37q",
    ];

    /// <summary>
    /// EVERY TICK GUARD IS COMPARED WITH C# (2026-12-09). Each case with a reviewed <see cref="HostParentCase.ExpectedTickCount"/>
    /// counts exactly that many <c>tick()</c> executions on C#'s generic and optimized observed counted runs and on the
    /// suspending async twin (<see cref="HostParentObservation.Ticks"/>), and the committed module guards the final
    /// <c>tickCounter</c> of Lean's counted run at that count: one <see cref="TickGuard"/> per such case, in corpus order, and
    /// none for any other case. The generator makes the same requirement (<see cref="RequireReviewedTicks"/>), so a tick
    /// guard never holds Lean alone to a hand-written number; this test reports every disagreeing case at once. Since
    /// 2026-12-11 the generator also refuses a case that names a tick builtin or executes <c>tick()</c> on any route
    /// without a reviewed count (<see cref="ReviewedTicks"/>), so the list holds every such case; HP-19z and HP-36t name
    /// one and count <c>0</c>. The harness compares the three C# routes' counts with each other on every case, listed
    /// here or not (<see cref="HostParentDifferentialHarness.RequireTickAgreement"/>).
    /// </summary>
    [Fact]
    public void TickGuards_CSharpCountsEveryReviewedTickCount_OnTheSyncAndAsyncRoutes()
    {
        var reviewed = HostParentDifferentialCorpus.AllCases().Where(c => c.ExpectedTickCount is not null).ToList();
        Assert.Equal(ReviewedTickCases, reviewed.Select(c => c.Id));
        var disagreements = new List<string>();
        foreach (var hostCase in reviewed)
        {
            var expected = hostCase.ExpectedTickCount!.Value;
            var observed = HostParentDifferentialHarness.Observe(hostCase).Ticks;
            if (!observed.AllAre(expected))
                disagreements.Add($"{hostCase.Id} ({hostCase.Description}): C# counts {observed}; the reviewed count is {expected}");
        }

        Assert.True(disagreements.Count == 0,
            "C# does not count the reviewed tick() count that the module's tickCounter guard requires of Lean:\n" +
            string.Join("\n", disagreements));
        Assert.Equal(reviewed.Select(c => TickGuard(c.LeanName, c.ExpectedTickCount!.Value)),
            ReadCommittedArtifactLines().Where(line => GuardedObservation(line) == "tickCounter"));
    }

    /// <summary>
    /// THE THREE ROUTES END WITH ONE <c>tick()</c> COUNT ON EVERY CASE (2026-12-09). The harness requires the generic and the
    /// optimized observed counted runs and the suspending async twin to count the same number of <c>tick()</c> executions,
    /// as it requires one value, emitted count and payload of them, whether or not the case has a reviewed count
    /// (<see cref="HostParentDifferentialHarness.RequireTickAgreement"/>, called by <see cref="HostParentDifferentialHarness.Observe"/>
    /// for every case the generator and these tests observe). A count that differs on any one route is a route disagreement
    /// naming the case and the three counts, a case that executes no <c>tick()</c> on two routes included; equal counts pass,
    /// zero included.
    /// </summary>
    [Theory]
    [InlineData(1, 2, 2)]
    [InlineData(2, 1, 2)]
    [InlineData(2, 2, 1)]
    [InlineData(0, 0, 1)]
    [InlineData(0, 1, 0)]
    [InlineData(1, 0, 0)]
    public void RouteTickCounts_ThatDifferOnOneRoute_AreARouteDisagreement(long generic, long optimized, long asynchronous)
    {
        var counts = new HostParentTickCounts(generic, optimized, asynchronous);
        Assert.False(counts.Agree);
        var refused = Assert.Throws<InvalidOperationException>(() => HostParentDifferentialHarness.RequireTickAgreement("HP-00x", counts));
        Assert.Equal(
            "Host-parent differential route disagreement for 'HP-00x': the routes ended with different tick() counts: " +
            $"generic {generic}, optimized {optimized}, suspending async {asynchronous}.",
            refused.Message);

        foreach (var agreed in new[] { generic, optimized, asynchronous })
        {
            var equal = new HostParentTickCounts(agreed, agreed, agreed);
            Assert.True(equal.Agree);
            HostParentDifferentialHarness.RequireTickAgreement("HP-00x", equal);
        }
    }

    /// <summary>
    /// THE TICK RULE IS ENFORCED WHEN THE MODULE IS GENERATED (2026-12-11; <see cref="ReviewedTicks"/>). Each row is a
    /// corpus case with its reviewed count removed. Generation refuses it and names it, whether the case executes
    /// <c>tick()</c> or only names a tick builtin. The forms covered are the inline builtin declared by a pre-wired host
    /// scope (HP-01c, one tick); the host-built name <c>tick</c> (HP-34m) and the parsed <c>tick()</c> of members that
    /// nothing calls (HP-28g), neither executed; the parsed <c>tick()</c> of HP-19z's cold value channel, executed once (since
    /// the owner decision of 2026-12-12, option B; until then the run was refused before it ran); the inline builtin as a
    /// list item that nothing invokes, in a program refused at admission (HP-36t); and a parsed <c>tick()</c> executed
    /// twice (HP-28a). With its reviewed count, <c>0</c> included, the same case generates its tick guard.
    /// </summary>
    [Theory]
    [InlineData("HP-01c", true)]
    [InlineData("HP-34m", false)]
    [InlineData("HP-28g", false)]
    [InlineData("HP-19z", true)]
    [InlineData("HP-36t", false)]
    [InlineData("HP-28a", true)]
    public void TickRule_GenerationRefusesACaseThatCanTickWithoutAReviewedCount_NamingTheCase(string id, bool executes)
    {
        var hostCase = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == id);
        Assert.NotNull(hostCase.ExpectedTickCount);
        var reviewed = hostCase.ExpectedTickCount.Value;
        Assert.Equal(executes, reviewed > 0);
        Assert.True(NamesTickBuiltin(hostCase.Program), id);

        var refused = Assert.Throws<InvalidOperationException>(() => GenerateArtifact([hostCase with { ExpectedTickCount = null }]));
        Assert.StartsWith($"{id} ({hostCase.Description}) ", refused.Message, StringComparison.Ordinal);
        Assert.Contains(executes ? "executes tick() (C# counts generic" : "names a tick builtin", refused.Message, StringComparison.Ordinal);
        Assert.Contains("has no reviewed ExpectedTickCount", refused.Message, StringComparison.Ordinal);

        Assert.Single(GenerateArtifact([hostCase]).Split('\n'), line => line == TickGuard(hostCase.LeanName, reviewed));
    }

    [Fact]
    public void ReviewedTicks_RequiresACountForAnObservedEffectWithoutAWrittenTick()
    {
        var hostCase = new HostParentCase("HP-control", "route-count control", new Expr.Num(1), []);
        Assert.Null(ReviewedTicks(hostCase, new(0, 0, 0)));
        var error = Assert.Throws<InvalidOperationException>(() => ReviewedTicks(hostCase, new(1, 1, 1)));
        Assert.Contains(hostCase.Id, error.Message, StringComparison.Ordinal);
        Assert.Contains("has no reviewed ExpectedTickCount", error.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void AReviewedValueDivergence_StillEmitsTheLeanTickGuard()
    {
        var hostCase = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == "HP-19z");
        var divergent = hostCase with { Divergence = new("Generator control", "ok raw=S[0, 1] n=1", "err localOnlyProperty") };
        Assert.Single(GenerateArtifact([divergent]).Split('\n'), line => line == TickGuard(divergent.LeanName, 1));
    }

    /// <summary>
    /// <see cref="NamesTickBuiltin"/> finds every written form of the tick builtin anywhere in a program graph: an
    /// invocation of the name, the inline builtin declared only by a pre-wired parent scope, an alias target, the member
    /// form <c>5.tick</c>, parsed source and the bottom of a spine far deeper than a recursive walk could follow. It does
    /// not match other names, a string holding the word or another inline builtin.
    /// </summary>
    [Fact]
    public void NamesTickBuiltin_FindsEveryWrittenFormOfTheBuiltin_AnywhereInTheGraph()
    {
        static Expr Root(IReadOnlyList<Property> properties, params Expr[] rows)
            => new Expr.AlgorithmExpr(new Algorithm.User(null, [], [], properties, new OutputBundle(rows)));
        static Expr Invoke(Expr callee) => new Expr.Call(callee, OutputBundle.Empty);

        var inline = Invoke(new Expr.AlgorithmExpr(new Algorithm.Builtin(BuiltinId.tick)));
        var hostScope = new ScopeCtx(null, [], [new Property("P", new Algorithm.User(null, [], [], [], new OutputBundle([inline])), false)]);
        Expr deep = Invoke(new Expr.Resolve("tick"));
        for (var depth = 0; depth < 100_000; depth++)
            deep = new Expr.SequenceSpread(deep);

        Expr[] naming =
        [
            Root([], Invoke(new Expr.Resolve("tick"))),
            new Expr.AlgorithmExpr(new Algorithm.User(hostScope, [], [], [], new OutputBundle([new Expr.Num(1)]))),
            Root([new Property("T", new Algorithm.Alias(null, [], [], new Expr.Resolve("tick")), false)], new Expr.Num(1)),
            Root([], new Expr.DotCall(new Expr.Num(5), "tick", null)),
            new Expr.AlgorithmExpr(SourceProvenance.ParseValid("T = tick()\nT + 1").Root),
            Root([], deep),
        ];
        // By index: a failure message never prints the deep spine.
        for (var index = 0; index < naming.Length; index++)
            Assert.True(NamesTickBuiltin(naming[index]), $"naming program {index.ToString(CultureInfo.InvariantCulture)}");

        Expr[] silent =
        [
            Root([new Property("ticks", new Algorithm.User(null, [], [], [], new OutputBundle([new Expr.Num(1)])), false)],
                new Expr.Resolve("ticks"), new Expr.Resolve("Tick"), new Expr.StringLiteral("tick()"),
                Invoke(new Expr.AlgorithmExpr(new Algorithm.Builtin(BuiltinId.count)))),
            new Expr.AlgorithmExpr(SourceProvenance.ParseValid("Tock(x) = x + 1\nTock(2)").Root),
        ];
        for (var index = 0; index < silent.Length; index++)
            Assert.False(NamesTickBuiltin(silent[index]), $"silent program {index.ToString(CultureInfo.InvariantCulture)}");
    }

    /// <summary>Lean only. Guard the full-run runtime-declaration counts for the three HP-30 programs.</summary>
    [Fact]
    public void DotResultValueRead_RuntimeDeclarationCountsAreLeanOnly()
    {
        var cases = HostParentDifferentialCorpus.AllCases();
        var lines = GenerateArtifact(cases).Split('\n');
        Assert.Equal(RuntimeDeclarationWitnesses.Select(w => RuntimeDeclarationGuard(cases.Single(c => c.Id == w.Id).LeanName, w.RuntimeDeclarations)),
            lines.Where(line => line.Contains(".nextRuntimeDeclaration", StringComparison.Ordinal)));
        Assert.All(RuntimeDeclarationWitnesses, w =>
        {
            var guard = Array.IndexOf(lines, RuntimeDeclarationGuard(cases.Single(c => c.Id == w.Id).LeanName, w.RuntimeDeclarations));
            Assert.Contains("LEAN ONLY", lines[guard - 1], StringComparison.Ordinal);
        });
        Assert.Equal(["HP-30a", "HP-30b", "HP-30c"], RuntimeDeclarationWitnesses.Select(w => w.Id));
    }

    private const string SpecGuideRelativePath = "docs/design/executable-language-spec.md";

    /// <summary>
    /// The clauses § 0 of the executable-specification guide must not restore. Until <c>7f96b79a</c> two of its clauses still
    /// described the held member call's witnesses HP-25a…h as the reviewed divergences they were before the owner decision of
    /// 2026-12-05 (ledger R-1): their OUTCOME pinned per engine by exact id, with only the remaining cases compared, and their
    /// PUBLICATIONS checked against each engine's own expectations, with only every other host-parent case compared. Each row
    /// holds the shape of one clause and the clause's former text, which the shape must match. The third row catches
    /// the late refusal that the owner decision of 2026-12-12 removed.
    /// </summary>
    public static TheoryData<string, string, string> StaleRulesInBriefClauses() => new()
    {
        {
            "outcome",
            @"\beach\s+engine['’]s\s+(?:own|reviewed)\s+observations?\b|\bremaining\s+cases\s+compare\s+the\s+two\s+engines\b",
            "HP-25a…h pin each engine's reviewed observation by exact id and the remaining cases compare the two engines"
        },
        {
            "late refusal",
            @"\bmust\s+refuse\s+the\s+late\s+execution\s+with\s+`localOnlyProperty`",
            "In each of those eight cases, both engines must refuse the late execution with `localOnlyProperty`"
        },
        {
            "publications",
            @"\bagainst\s+each\s+engine['’]s\s+own\s+expectations?\b|\bcompared\s+on\s+every\s+other\s+host-parent\s+case\b",
            "ZERO-ARGUMENT CACHE PUBLICATIONS (KL-06) are checked against each engine's own expectations on HP-25a…h and compared on every other host-parent case"
        },
    };

    /// <summary>
    /// THE GUIDE'S RULES IN BRIEF (<c>docs/design/executable-language-spec.md</c> § 0) never again describe HP-25a…h as
    /// divergences (<see cref="StaleRulesInBriefClauses"/>). The check reads the live § 0 only: § 4's dated account of the
    /// divergence, and its instructions for a future reviewed one, describe per-engine pins on purpose. That is why these
    /// shapes are not rows of <c>MaintainedDocumentationConsistencyTests.StaleShapes</c>, which scans whole documents.
    /// </summary>
    [Theory]
    [MemberData(nameof(StaleRulesInBriefClauses))]
    public void SpecGuideRulesInBrief_NeverRestoreAStaleHeldMemberCallClause(string clause, string shape, string formerText)
    {
        var stale = new Regex(shape, RegexOptions.IgnoreCase | RegexOptions.CultureInvariant);
        Assert.True(stale.IsMatch(formerText), $"The {clause} shape no longer matches the former clause it guards against.");
        var section = SpecGuideSection("## 0. The rules in brief");
        Assert.Contains("`HostParentDifferentialCorpus`", section, StringComparison.Ordinal);
        var match = stale.Match(section);
        Assert.False(match.Success,
            $"{SpecGuideRelativePath} § 0 restores the superseded {clause} clause on HP-25a…h (\"{match.Value}\"). Since the owner " +
            "decision of 2026-12-05 every host-parent case is compared, HP-25a…h included.");
    }

    /// <summary>
    /// What § 0 of the guide states instead holds in the committed module, which
    /// <see cref="GeneratedLeanArtifact_MatchesCurrentCSharpObservations"/> pins to the generator: every current host-parent
    /// case is comparable, so its divergent partition is empty, and HP-25a…h are among the comparable cases, each admitted by
    /// both engines with the one value of
    /// <see cref="HeldMemberCallWitnesses_BothEnginesAdmitTheExecution_WithLeansValueAndPublications"/> (until owner decision
    /// 2026-12-12, option B, each was refused with <c>localOnlyProperty</c>). A future reviewed divergence fails here until
    /// § 0 is revised with it.
    /// </summary>
    [Fact]
    public void SpecGuideRulesInBrief_ComparisonClaimsHoldInTheCommittedModule()
    {
        Assert.Contains("HP-25a…h", SpecGuideSection("## 0. The rules in brief"), StringComparison.Ordinal);
        var lines = ReadCommittedArtifactLines();
        var corpus = ArtifactHeaderCount(lines, "- corpus cases: ");
        var revise = $"; revise the comparison rule of {SpecGuideRelativePath} § 0 together with the partition.";
        Assert.True(corpus == ArtifactHeaderCount(lines, "- comparable cases: "), "Not every host-parent case is comparable" + revise);
        Assert.True(ArtifactHeaderCount(lines, "- known divergences, pinned on both sides and excluded from comparison: ") == 0,
            "The host-parent module reports a known divergence" + revise);
        Assert.Contains($"#guard comparableCaseIds.length == {corpus.ToString(CultureInfo.InvariantCulture)}", lines);
        Assert.Contains("#guard divergentCaseIds.length == 0", lines);
        var caseIds = HostParentDifferentialCorpus.AllCases().Select(hostCase => LeanAstEncoder.QuoteString(hostCase.Id)).ToArray();
        Assert.Equal(corpus, caseIds.Length);
        Assert.Equal(caseIds, ArtifactPartition(lines, "comparableCaseIds"));
        Assert.Empty(ArtifactPartition(lines, "divergentCaseIds"));
        Assert.Equal(8, HeldMemberCallWitnesses.Count);
        foreach (var (id, neutral) in HeldMemberCallWitnesses)
        {
            var lean = id.Replace("-", "_", StringComparison.Ordinal).ToLowerInvariant();
            Assert.Contains($"#guard obs {lean} == {LeanAstEncoder.QuoteString(neutral)}", lines);
            Assert.DoesNotContain(lines, line => line.StartsWith($"#guard errorObs {lean} ", StringComparison.Ordinal));
        }
    }

    /// <summary>
    /// THE GUIDE'S INVENTORY OF LEAN-ONLY OBSERVATIONS (§ 4, the entry of <c>lean/CoreTests/HostParentDifferential.lean</c>):
    /// the sentence identifying the <c>LEAN ONLY</c> comments lists exactly the observations the committed module guards
    /// under those comments — HP-30's <c>nextRuntimeDeclaration</c> since 2026-12-13 (until then also
    /// <c>openPlanRouteStates</c>, <c>openPlainCallOrder</c> and <c>openPlainRouteOrder</c>, now checked in
    /// <c>CoreTests/HostParentRoutes.lean</c>). An observation is Lean-only in every guard or in none.
    /// </summary>
    [Fact]
    public void SpecGuideLeanOnlyInventory_NamesExactlyTheModulesLeanOnlyObservations()
    {
        var lines = ReadCommittedArtifactLines();
        var leanOnly = new SortedSet<string>(StringComparer.Ordinal);
        var leanOnlyGuards = new HashSet<int>();
        for (var i = 0; i < lines.Length; i++)
        {
            if (!lines[i].StartsWith("-- ", StringComparison.Ordinal) || !lines[i].Contains("LEAN ONLY", StringComparison.Ordinal))
                continue;

            // A LEAN ONLY comment (possibly continued on further comment lines) heads the guards that follow it.
            var next = i + 1;
            while (next < lines.Length && lines[next].StartsWith("--", StringComparison.Ordinal))
                next++;
            var first = next;
            for (; next < lines.Length && GuardedObservation(lines[next]) is { } leanOnlyObservation; next++)
            {
                leanOnly.Add(leanOnlyObservation);
                leanOnlyGuards.Add(next);
            }

            Assert.True(next > first, $"{ArtifactRelativePath}:{i + 1}: a LEAN ONLY comment heads no guard.");
        }

        Assert.NotEmpty(leanOnly);
        for (var i = 0; i < lines.Length; i++)
        {
            if (GuardedObservation(lines[i]) is { } observation && leanOnly.Contains(observation))
            {
                Assert.True(leanOnlyGuards.Contains(i),
                    $"{ArtifactRelativePath}:{i + 1}: a guard of the Lean-only observation {observation} is under no LEAN ONLY comment.");
            }
        }

        var section = SpecGuideSection("## 4. What is generated (never edit by hand)");
        var entryStart = section.IndexOf("\n- `" + ArtifactRelativePath + "`", StringComparison.Ordinal);
        Assert.True(entryStart >= 0, $"{SpecGuideRelativePath} § 4 has no entry for {ArtifactRelativePath}.");
        var entryEnd = section.IndexOf("\n- ", entryStart + 1, StringComparison.Ordinal);
        var entry = entryEnd < 0 ? section[entryStart..] : section[entryStart..entryEnd];
        var at = entry.IndexOf("LEAN ONLY", StringComparison.Ordinal);
        Assert.True(at >= 0 && at == entry.LastIndexOf("LEAN ONLY", StringComparison.Ordinal),
            $"{SpecGuideRelativePath} § 4 must name the module's LEAN ONLY comments in exactly one place, its inventory of Lean-only observations.");
        var start = SentenceEnd.Matches(entry[..at]) is { Count: > 0 } before ? before[^1].Index + before[^1].Length : 0;
        var end = SentenceEnd.Match(entry, at) is { Success: true } after ? after.Index + 1 : entry.Length;
        var named = BacktickedSpan.Matches(entry[start..end])
            .Select(span => span.Groups[1].Value)
            .Where(name => name != "LEAN ONLY")
            .ToArray();
        Assert.True(named.Length == leanOnly.Count && leanOnly.SetEquals(named),
            $"{SpecGuideRelativePath} § 4 names the Lean-only observations [{string.Join(", ", named.Order(StringComparer.Ordinal))}], " +
            $"but {ArtifactRelativePath} guards [{string.Join(", ", leanOnly)}] under LEAN ONLY comments.");
    }

    private static readonly Regex SentenceEnd = new(@"\.(?=\s)", RegexOptions.CultureInvariant);
    private static readonly Regex BacktickedSpan = new("`([^`]+)`", RegexOptions.CultureInvariant);
    private static readonly Regex StateFieldGuard = new(
        @"^#guard finalCounter \w+ \(·\.(?<name>\w+)\) ", RegexOptions.CultureInvariant);
    private static readonly Regex FunctionGuard = new(@"^#guard !?(?<name>[A-Za-z][\w.]*) ", RegexOptions.CultureInvariant);

    /// <summary>The observation a module guard line reads: the final-state counter of a completed counted run, or its applied function.</summary>
    private static string? GuardedObservation(string line)
        => StateFieldGuard.Match(line) is { Success: true } field ? field.Groups["name"].Value
            : FunctionGuard.Match(line) is { Success: true } function ? function.Groups["name"].Value
            : null;

    private static string[] ReadCommittedArtifactLines()
        => File.ReadAllLines(Path.Combine(RepoRoot.Find(), ArtifactRelativePath));

    private static int ArtifactHeaderCount(string[] lines, string prefix)
        => int.Parse(Assert.Single(lines, line => line.StartsWith(prefix, StringComparison.Ordinal))[prefix.Length..], CultureInfo.InvariantCulture);

    private static IEnumerable<string> ArtifactPartition(string[] lines, string name)
    {
        var start = Array.IndexOf(lines, $"def {name} : List String := [");
        Assert.True(start >= 0, $"{ArtifactRelativePath} has no {name} list.");
        var end = Array.IndexOf(lines, "]", start + 1);
        Assert.True(end >= 0, $"{ArtifactRelativePath}'s {name} list has no closing bracket.");
        return lines[(start + 1)..end].Where(line => line.Length > 0).Select(line => line.Trim().TrimEnd(','));
    }

    /// <summary>The section of the executable-specification guide under <paramref name="heading"/>, up to the next <c>##</c> heading.</summary>
    private static string SpecGuideSection(string heading)
    {
        var text = File.ReadAllText(Path.Combine(RepoRoot.Find(), SpecGuideRelativePath)).ReplaceLineEndings("\n");
        var start = text.IndexOf("\n" + heading + "\n", StringComparison.Ordinal);
        Assert.True(start >= 0, $"{SpecGuideRelativePath} has no section '{heading}'.");
        var end = text.IndexOf("\n## ", start + 1, StringComparison.Ordinal);
        return end < 0 ? text[(start + 1)..] : text[(start + 1)..end];
    }

    /// <summary>
    /// The cache guards a generated artifact emits per Lean case name, read back from its TEXT so the
    /// ratchets pin what was generated. A <c>#guard cache…</c> line of any other shape fails loudly.
    /// </summary>
    private sealed class EmittedCacheGuards
    {
        private static readonly Regex EntriesLine = new(
            @"^#guard cacheEntries (?<case>hp_[0-9]{2}[a-z]+) ""(?<name>[^""]+)"" == some (?<count>[0-9]+)$", RegexOptions.CultureInvariant);
        private static readonly Regex TotalLine = new(
            @"^#guard cacheTotal (?<case>hp_[0-9]{2}[a-z]+) == some (?<count>[0-9]+)$", RegexOptions.CultureInvariant);

        private readonly Dictionary<string, List<(string Name, int Count)>> _names = new(StringComparer.Ordinal);
        private readonly Dictionary<string, List<int>> _totals = new(StringComparer.Ordinal);

        public static EmittedCacheGuards Parse(string artifact)
        {
            var guards = new EmittedCacheGuards();
            foreach (var line in artifact.Split('\n').Where(line => line.StartsWith("#guard cache", StringComparison.Ordinal)))
            {
                if (EntriesLine.Match(line) is { Success: true } entries)
                {
                    Add(guards._names, entries.Groups["case"].Value,
                        (entries.Groups["name"].Value, int.Parse(entries.Groups["count"].Value, CultureInfo.InvariantCulture)));
                }
                else if (TotalLine.Match(line) is { Success: true } total)
                    Add(guards._totals, total.Groups["case"].Value, int.Parse(total.Groups["count"].Value, CultureInfo.InvariantCulture));
                else
                    throw new InvalidOperationException($"Unrecognized cache guard line in the generated artifact: {line}");
            }

            return guards;
        }

        public IReadOnlyList<(string Name, int Count)> Names(string leanName) => _names.GetValueOrDefault(leanName) ?? [];
        public IReadOnlyList<int> Totals(string leanName) => _totals.GetValueOrDefault(leanName) ?? [];

        private static void Add<T>(Dictionary<string, List<T>> map, string key, T value)
        {
            if (!map.TryGetValue(key, out var list))
                map[key] = list = [];
            list.Add(value);
        }
    }

    /// <summary>
    /// An encoder refusal while generating names the case and keeps the encoder's precise reason:
    /// a case can never silently drop out, encode an empty parent, or be skipped as "not
    /// Lean-representable" (there is no catch-and-skip anywhere in generation).
    /// </summary>
    [Fact]
    public void Generation_NamesTheCaseAndTheShape_WhenTheEncoderRefuses()
    {
        var owned = new ScopeCtx(null, [], []) { Owner = new Algorithm.User(null, [], [], [], []) };
        var program = new Expr.AlgorithmExpr(new Algorithm.User(null, [], [new Expr.AlgorithmExpr(new Algorithm.User(owned, [], [], [], []))], [], [new Expr.Num(1)]));
        var ex = Assert.Throws<InvalidOperationException>(() => GenerateArtifact([new HostParentCase("HP-99z", "evaluator-owned parent", program, [])]));
        Assert.Contains("HP-99z", ex.Message, StringComparison.Ordinal);
        Assert.Contains("evaluator-created ScopeCtx", ex.Message, StringComparison.Ordinal);
    }

    internal static string GenerateArtifact() => GenerateArtifact(HostParentDifferentialCorpus.AllCases());

    private static string EncodeCase(HostParentCase hostCase)
    {
        try
        {
            return LeanAstEncoder.EncodeExpr(hostCase.Program);
        }
        catch (NotSupportedException ex)
        {
            throw new InvalidOperationException(
                $"Host-parent case '{hostCase.Id}' ({hostCase.Description}) is not Lean-encodable: {ex.Message}", ex);
        }
    }

    internal static string GenerateArtifact(IReadOnlyList<HostParentCase> cases)
    {
        var comparableExpected = cases.Count(c => c.Divergence is null);
        var divergentExpected = cases.Count - comparableExpected;

        var builder = new StringBuilder();
        builder.Append($"""
            import KatLang
            import CoreTests.StructuralIdentity
            import KatLangArityLaws.BreakpointReplay

            /-!
            GENERATED FILE - DO NOT EDIT BY HAND.

            HOST-DIFF-1: Lean/C# differential corpus of HOST-BUILT ASTs with pre-wired `ScopeCtx`
            parent chains (dotnet/tests/KatLang.Tests/HostParentDifferential/HostParentDifferentialCorpus.cs).
            Each program below is `LeanAstEncoder`'s encoding of the SAME constructed C# AST the C#
            evaluator ran on every route (plain, counted, generic, optimized, suspending async); each
            `#guard` pins the C# neutral observation and the C# published zero-argument cache entries
            (per property name, and in total), on success and on failure alike (KL-06). A successful
            case's `structural` guard also pins the C# `kl-struct-v1` identity of its value against the
            Lean exporter's text (KL-07 pilot; `CoreTests/StructuralIdentity.lean`). A case with a reviewed
            `tick()` count (`ExpectedTickCount`) guards the final `tickCounter` of its counted run at that
            count, which the generator first requires of C#'s generic, optimized and suspending async routes.
            Every case that names a tick builtin or executes `tick()` on a C# route has such a count, `0`
            included: the generator refuses a case without one.
            Every case of HP-19 to HP-32, HP-35 and HP-39 whose tree is the front end's own classification of
            ordinary source also guards Lean's exposure judgment on that matched input (`exposureAgrees`, Q-59,
            with its `eraseExposure` control
            when the tree carries a local-only member).
            A reviewed divergence would be excluded from the comparable partition, its guards pinning
            Lean's own observation and that it is not C#'s; there is none (the head-repeat witnesses
            HP-25a…h were divergent until the owner decision of 2026-12-05 and are comparable since). Every comparable case
            also guards its `heldPlanEvents` (the held member call): each held plan's route
            classification, member-route executions and callee projection, in order, with the plan's identity
            (`<path>#<n>`, attributed by the cell the enclosing evaluator calls name, `heldBreakAt`), the
            verdict and the publications at each, observed by breakpoint replays against the C#
            observation (`HeldPlanEventTrace`); the replays are the maintained
            `KatLangArityLaws/BreakpointReplay.lean`, whose kernel theorems state when a replay stops
            (`openBreakAt_prefix`, `openRunStops_spec`). An equality guard requires a definite observation from Lean. The
            two witnesses whose plans share their path text in one context (HP-25v/w) also guard that the
            attribution by context and path text alone is undetermined (`heldPlanEventsWith false`); `!=` guards
            below pin one-step mutations of the witnesses' events.
            The LEAN ONLY guard records HP-30's final runtime-declaration counter (`nextRuntimeDeclaration`).
            The `open`-consumption traces of the retained cells' computations (ledger R-1's evidence) and the
            held plan events' admission evidence were retired on 2026-12-13 with the bookkeeping they observed.

            Partition (machine-checked by the `*CaseIds.length` guards below):
            - corpus cases: {cases.Count}
            - comparable cases: {comparableExpected}
            - known divergences, pinned on both sides and excluded from comparison: {divergentExpected}

            Regenerate from the repo root with:
              $env:KATLANG_REGENERATE_HOST_PARENT_DIFFERENTIAL = "1"
              dotnet test .\dotnet\KatLang.slnx --filter HostParentDifferential
            -/

            namespace HostParentDifferential
            open KatLang
            open KatLang.BreakpointReplay

            -- Compact graph terms contain sequential lets; this bounds elaboration of the
            -- accepted spread-chain fixture without changing any evaluator limit or observation.
            set_option maxRecDepth 4096

            """.ReplaceLineEndings("\n"));
        builder.Append('\n');
        builder.Append(LeanObsTemplate.SharedDefinitions.ReplaceLineEndings("\n"));
        builder.Append("\n\n");
        LeanObsTemplate.AppendRunOutcomeContracts(builder);
        builder.Append(LeanObsTemplate.CacheObservationDefinitions.ReplaceLineEndings("\n"));
        builder.Append("\n\n");
        LeanObsTemplate.AppendCacheObservationContracts(builder);
        builder.Append("""
            /-- KL-07 pilot: the `kl-struct-v1` identity (`StructuralIdentity.encode`,
                `CoreTests/StructuralIdentity.lean`) of the value ONE plain run returns; `none` on
                failure. Each successful case's guard compares it with the C# encoder's text of the C#
                value (`MetamorphicStructuralIdentity.Encode`): unlike the neutral text, which writes
                strings between unescaped quotes, it never writes two different values alike. Every
                `#guard` is its own evaluation, so each structural guard runs its program once more. -/
            def structural (e : Expr) : Option String :=
              match runResult e with
              | .ok value => StructuralIdentity.encode value
              | .error _ | .incomplete => none

            /-- A counter of the final state of ONE counted run: `none` when the run is incomplete (RUN-03).
                An incomplete run ends in the empty state, whose zero counters are no evidence, so a guard
                at `some 0` holds only of a run that completed. -/
            def finalCounterOf (outcome : EvalOutcome CountedResult) (state : EvalState) (counter : EvalState → Nat) : Option Nat :=
              if outcome.isIncomplete then none else some (counter state)

            def finalCounter (e : Expr) (counter : EvalState → Nat) : Option Nat :=
              match (runCountedM e).runState EvalState.empty with
              | (outcome, state) => finalCounterOf outcome state counter

            #guard finalCounterOf .incomplete EvalState.empty (·.tickCounter) == none
            #guard finalCounterOf (.error .divByZero) EvalState.empty (·.tickCounter) == some 0


            """.ReplaceLineEndings("\n"));
        builder.Append(HeldPlanEventTrace.LeanDefinitions.ReplaceLineEndings("\n"));
        builder.Append("""


            -- Exporter cross-check (KL-07; StructuralIdentityExamples): every Lean-comparable example
            -- value was built by C# and is written here as a Lean literal; the expected text is the C#
            -- encoder's text of the C# value.

            """.ReplaceLineEndings("\n"));
        foreach (var example in StructuralIdentityExamples.LeanComparable)
        {
            builder.Append($"-- {example.Name}\n");
            builder.Append($"#guard StructuralIdentity.encode {StructuralIdentityExamples.LeanLiteral(example.Value)} == " +
                $"some {LeanAstEncoder.QuoteString(MetamorphicStructuralIdentity.Encode(example.Value))}\n");
        }

        builder.Append("\n\n");

        var comparableIds = new List<string>();
        var divergentIds = new List<string>();
        var comparableObservations = new Dictionary<string, (HostParentCase Case, HostParentObservation Observation)>(StringComparer.Ordinal);
        var heldPlanEvents = new Dictionary<string, (string LeanName, HeldPlanEventTrace.Trace Trace)>(StringComparer.Ordinal);
        foreach (var hostCase in cases)
        {
            var program = EncodeCase(hostCase);
            var observation = HostParentDifferentialHarness.Observe(hostCase);
            // THE TICK RULE: a case that names a tick builtin or ticks on any route has a reviewed count, which every
            // route must meet; generation stops at a case without one.
            var tickGuard = ReviewedTicks(hostCase, observation.Ticks) is { } ticks
                ? TickGuard(hostCase.LeanName, ticks) + "\n"
                : string.Empty;
            if (hostCase.Divergence is { } divergence)
            {
                if (observation.Neutral != divergence.CSharpNeutral)
                {
                    throw new InvalidOperationException(
                        $"{hostCase.Id}: C# observes '{observation.Neutral}', not the reviewed divergence '{divergence.CSharpNeutral}'.");
                }

                builder.Append($"-- {hostCase.Id} [KNOWN DIVERGENCE - excluded from the comparable partition]: {hostCase.Description}\n");
                builder.Append($"-- Reason: {divergence.Reason}\n");
                builder.Append($"-- C# observes {divergence.CSharpNeutral} (pinned by HostParentDifferentialTests).\n");
                builder.Append($"def {hostCase.LeanName} : Expr :=\n  {program}\n");
                builder.Append($"#guard obs {hostCase.LeanName} == {LeanAstEncoder.QuoteString(divergence.LeanNeutral)}\n");
                builder.Append($"#guard obs {hostCase.LeanName} != {LeanAstEncoder.QuoteString(divergence.CSharpNeutral)}\n");
                builder.Append(tickGuard);
                AppendExposureJudgmentGuards(builder, hostCase, program);
                AppendRuntimeDeclarationGuard(builder, hostCase);
                builder.Append('\n');
                divergentIds.Add(hostCase.Id);
                continue;
            }

            builder.Append($"-- {hostCase.Id}: {hostCase.Description}\n");
            builder.Append($"def {hostCase.LeanName} : Expr :=\n  {program}\n");
            builder.Append($"#guard obs {hostCase.LeanName} == {LeanAstEncoder.QuoteString(observation.Neutral)}\n");
            if (observation.IsSuccess)
            {
                // KL-07 pilot: the C# identity of the typed C# value against the Lean exporter's text.
                var identity = observation.StructuralIdentity
                    ?? throw new InvalidOperationException($"{hostCase.Id}: a successful observation has no structural identity.");
                builder.Append($"#guard structural {hostCase.LeanName} == some {LeanAstEncoder.QuoteString(identity)}\n");
            }

            LeanObsTemplate.AppendErrorGuard(builder, hostCase.LeanName, observation.Neutral, observation.ErrorPayload);
            builder.Append(tickGuard);
            AppendExposureJudgmentGuards(builder, hostCase, program);
            // KL-06: publications are compared on success AND failure; a failed run keeps what its
            // successful owners published, and a watched name with no entry is guarded at zero.
            ZeroArgPublicationObserver.AppendCacheGuards(builder, hostCase.LeanName, hostCase.WatchedProperties, observation.Publications);
            // The held member call: each held plan's route, executions and callee projection in order, with the plan's
            // identity, the verdict and the publications at each (HeldPlanEventTrace); the witnesses whose plans share their
            // path text in one context also guard that the attribution by context and path text alone is undetermined.
            var held = HeldPlanEventTrace.ObserveTrace(hostCase);
            heldPlanEvents.Add(hostCase.Id, (hostCase.LeanName, held));
            builder.Append(HeldPlanEventTrace.Guard(hostCase.LeanName, held.Events)).Append('\n');
            if (HeldPlanEventTrace.SharedTextWitnesses.Contains(hostCase.Id, StringComparer.Ordinal))
                builder.Append(HeldPlanEventTrace.TextAttributionGuard(hostCase.LeanName)).Append('\n');
            AppendRuntimeDeclarationGuard(builder, hostCase);

            builder.Append('\n');
            comparableIds.Add(hostCase.Id);
            comparableObservations.Add(hostCase.Id, (hostCase, observation));
        }

        AppendNeutralCollisionGuards(builder, comparableObservations);
        AppendHeldPlanEventMutationGuards(builder, heldPlanEvents);

        SemanticExplorerLeanArtifactTests.AppendCountGuard(builder, "comparableCaseIds", comparableIds, comparableExpected,
            "Machine-checked comparable partition count: the id list is built by the loop that emits the guards\n" +
            "above, while the expected total is computed independently from the corpus partition.");
        SemanticExplorerLeanArtifactTests.AppendCountGuard(builder, "divergentCaseIds", divergentIds, divergentExpected,
            "Machine-checked known-divergence partition count (each reviewed case pinned on both sides).");
        builder.Append($"-- {comparableIds.Count} comparable cases, {divergentIds.Count} known divergences.\n");
        builder.Append("end HostParentDifferential\n");
        return builder.ToString();
    }

    /// <summary>
    /// Final <c>EvalState.nextRuntimeDeclaration</c> in the counted Lean run. The two chases of A alone
    /// advance the counter from 0 to 1 to 2 on HP-30a. The full value read includes the cell's computation
    /// and finishes at 3. HP-30c reads A a second time and finishes at 5. On HP-30b the call receiver
    /// selects the intrinsic route with the counter at 0 throughout.
    /// </summary>
    internal static IReadOnlyList<(string Id, int RuntimeDeclarations)> RuntimeDeclarationWitnesses { get; } =
    [
        ("HP-30a", 3),
        ("HP-30b", 0),
        ("HP-30c", 5),
    ];

    /// <summary>The Lean-only <c>nextRuntimeDeclaration</c> guard of <paramref name="hostCase"/>, when it is a reviewed witness.</summary>
    private static void AppendRuntimeDeclarationGuard(StringBuilder builder, HostParentCase hostCase)
    {
        foreach (var (id, count) in RuntimeDeclarationWitnesses)
        {
            if (id != hostCase.Id)
                continue;
            builder.Append("-- Lean 18 SRC_STATE, LEAN ONLY (nextRuntimeDeclaration, not compared with C#): runtime algorithms Lean identified in the run.\n");
            builder.Append(RuntimeDeclarationGuard(hostCase.LeanName, count)).Append('\n');
        }
    }

    /// <summary>The <c>#guard</c> that the counted run of <paramref name="leanName"/> completes with <paramref name="count"/> runtime declarations.</summary>
    internal static string RuntimeDeclarationGuard(string leanName, int count)
        => $"#guard finalCounter {leanName} (·.nextRuntimeDeclaration) == some {count.ToString(CultureInfo.InvariantCulture)}";

    /// <summary>
    /// THE TICK GUARD COMPARES THE TWO ENGINES (2026-12-09): a case's reviewed <see cref="HostParentCase.ExpectedTickCount"/>
    /// is required of C#'s <c>tick()</c> count on every route whose budget the harness reads
    /// (<see cref="HostParentObservation.Ticks"/>: the generic and the optimized observed counted runs and the suspending
    /// async twin) before the generator writes it into the case's Lean <see cref="TickGuard"/>. A route that counts otherwise
    /// stops the generation, naming the case and every route's count: a tick guard never holds Lean alone to a hand-written
    /// number.
    /// </summary>
    internal static int RequireReviewedTicks(HostParentCase hostCase, HostParentTickCounts observed, int reviewed)
        => observed.AllAre(reviewed)
            ? reviewed
            : throw new InvalidOperationException(
                $"{hostCase.Id} ({hostCase.Description}): C# counts {observed} tick(s), not the reviewed ExpectedTickCount " +
                $"{reviewed.ToString(CultureInfo.InvariantCulture)}. No tickCounter guard is emitted from a count C# does not meet.");

    /// <summary>
    /// THE TICK RULE (2026-12-11): a case that names a tick builtin (<see cref="NamesTickBuiltin"/>) or executes
    /// <c>tick()</c> on any route (<see cref="HostParentTickCounts.AnyRouteTicked"/>) must have a reviewed
    /// <see cref="HostParentCase.ExpectedTickCount"/>, and <c>0</c> is a valid count. The generator applies the rule to every
    /// case it observes: a case that breaks it stops the generation, and the error names the case. A reviewed count is
    /// then required of every route (<see cref="RequireReviewedTicks"/>). The result is the count the case's Lean
    /// <see cref="TickGuard"/> compares, or null for a case that can do neither.
    /// </summary>
    internal static int? ReviewedTicks(HostParentCase hostCase, HostParentTickCounts observed)
    {
        if (hostCase.ExpectedTickCount is { } reviewed)
            return RequireReviewedTicks(hostCase, observed, reviewed);
        if (!NamesTickBuiltin(hostCase.Program) && !observed.AnyRouteTicked)
            return null;

        var reason = observed.AnyRouteTicked ? $"executes tick() (C# counts {observed})" : "names a tick builtin";
        throw new InvalidOperationException(
            $"{hostCase.Id} ({hostCase.Description}) {reason} but has no reviewed ExpectedTickCount. Every case that names " +
            "a tick builtin or executes tick() on any route needs one, and 0 is a valid count. Derive it from the case's " +
            "program and the rules, write the derivation as a comment at the case, and add the case to ReviewedTickCases. " +
            "No module is generated without it.");
    }

    /// <summary>
    /// Whether <paramref name="program"/> names a tick builtin anywhere in its graph, its pre-wired parent scopes included:
    /// the inline builtin (<see cref="Algorithm.Builtin"/> with <see cref="BuiltinId.tick"/>), the name <c>tick</c>, or a
    /// member <c>tick</c> (<c>5.tick</c> is <c>tick(5)</c>). It reads the tree as built and resolves no name, so it is
    /// conservative: it also matches the name <c>tick</c> where a user binding shadows the builtin. The walk is iterative over
    /// <see cref="AstStructuralPreflight.TryGetChild"/>, so a spine deeper than the recursive limit (HP-10h) is walked
    /// like any other tree, and it visits each shared node once.
    /// </summary>
    internal static bool NamesTickBuiltin(Expr program)
    {
        var seen = new HashSet<object>(ReferenceEqualityComparer.Instance) { program };
        var pending = new Stack<object>([program]);
        while (pending.TryPop(out var node))
        {
            if (node is Algorithm.Builtin { Id: BuiltinId.tick } or Expr.Resolve { Name: "tick" } or Expr.DotCall { Name: "tick" })
                return true;
            for (var index = 0; AstStructuralPreflight.TryGetChild(node, index, out var child); index++)
            {
                if (seen.Add(child))
                    pending.Push(child);
            }
        }

        return false;
    }

    /// <summary>The <c>#guard</c> that the counted run of <paramref name="leanName"/> completes with <paramref name="ticks"/> as its <c>tick()</c> counter.</summary>
    internal static string TickGuard(string leanName, int ticks)
        => $"#guard finalCounter {leanName} (·.tickCounter) == some {ticks.ToString(CultureInfo.InvariantCulture)}";

    /// <summary>
    /// Q-59 on a source witness (<see cref="HostParentCase.JudgesExposure"/>): the classification its tree carries — the one
    /// the C# front end published — is the one Lean's exposure judgment derives (<c>exposureAgrees</c>), so both engines run
    /// the input Lean's own judgment produces. When the tree carries a local-only member, the same tree with every member
    /// exported (<c>eraseExposure</c>) must fail that comparison, so the guard can fail. Generation refuses a host-wired tree,
    /// which the judgment does not concern.
    /// </summary>
    private static void AppendExposureJudgmentGuards(StringBuilder builder, HostParentCase hostCase, string program)
    {
        if (!hostCase.JudgesExposure)
            return;
        if (program.Contains("Algorithm.withParent (some ", StringComparison.Ordinal))
            throw new InvalidOperationException($"{hostCase.Id}: a host-wired tree is outside the exposure judgment, which JudgesExposure claims.");
        builder.Append(ExposureJudgmentGuard(hostCase.LeanName)).Append('\n');
        if (CarriesLocalOnlyMember(hostCase.Program))
            builder.Append(ExposureJudgmentControlGuard(hostCase.LeanName)).Append('\n');
    }

    /// <summary>The <c>#guard</c> that the tree of <paramref name="leanName"/> carries Lean's derived classification.</summary>
    internal static string ExposureJudgmentGuard(string leanName) => $"#guard exposureAgrees {leanName}";

    /// <summary>The <c>#guard</c> that the tree of <paramref name="leanName"/> with every member exported does not.</summary>
    internal static string ExposureJudgmentControlGuard(string leanName) => $"#guard !exposureAgrees (eraseExposure {leanName})";

    /// <summary>Whether <paramref name="program"/> publishes a local-only member (the walk of <c>MayCaptureCallsLeanArtifactTests</c>).</summary>
    internal static bool CarriesLocalOnlyMember(Expr program)
    {
        var members = new MayCaptureCallsLeanArtifactTests.LocalOnlyMemberFinder();
        members.VisitExpr(program);
        return members.Found;
    }

    /// <summary>
    /// THE HELD PLAN EVENTS HAVE TEETH (the held member call): for each witness of <see cref="HeldPlanEventTrace.Mutations"/>
    /// present, one <c>!=</c> guard per mutation of its C# trace — the execution's publications changed, an execution dropped,
    /// the projection and the execution swapped, two plans of one path text merged or their executions attributed to each
    /// other's plans — so a Lean trace equal to the mutated list fails beside the case's own equality guard. Generation fails
    /// loudly when a mutation leaves its list unchanged; <c>HeldPlanEventTraceTests</c> requires every witness to be a
    /// comparable case.
    /// </summary>
    private static void AppendHeldPlanEventMutationGuards(
        StringBuilder builder, IReadOnlyDictionary<string, (string LeanName, HeldPlanEventTrace.Trace Trace)> held)
    {
        var mutations = HeldPlanEventTrace.Mutations.Where(m => held.ContainsKey(m.Id)).ToList();
        if (mutations.Count == 0)
            return;
        builder.Append("-- Held plan events: each list below differs from a witness's heldPlanEvents trace by one mutation, and\n");
        builder.Append("-- Lean's list is none of them.\n");
        foreach (var (id, mutation, apply) in mutations)
        {
            var (leanName, trace) = held[id];
            var mutated = apply(trace.Events);
            if (mutated.SequenceEqual(trace.Events, StringComparer.Ordinal))
                throw new InvalidOperationException($"Held plan event mutation '{mutation}' of {id} leaves its list unchanged.");
            builder.Append($"-- {id}: {mutation}\n");
            builder.Append(HeldPlanEventTrace.Guard(leanName, mutated, equal: false)).Append('\n');
        }

        builder.Append('\n');
    }

    /// <summary>
    /// KL-07 acceptance, for every declared pair (<see cref="HostParentDifferentialCorpus.NeutralCollisionPairs"/>)
    /// whose two cases are generated: both succeed with ONE neutral text but different identities
    /// (generation fails loudly otherwise), and each case's Lean value is guarded NOT to have the
    /// other case's C# identity. The per-case guards already pin the shared neutral text, so
    /// substituting one list for the other passes the neutral guard and fails the structural guard.
    /// </summary>
    private static void AppendNeutralCollisionGuards(
        StringBuilder builder, IReadOnlyDictionary<string, (HostParentCase Case, HostParentObservation Observation)> comparable)
    {
        foreach (var (leftId, rightId) in HostParentDifferentialCorpus.NeutralCollisionPairs)
        {
            if (!comparable.TryGetValue(leftId, out var left) || !comparable.TryGetValue(rightId, out var right))
                continue;
            if (!left.Observation.IsSuccess || !right.Observation.IsSuccess
                || left.Observation.Neutral != right.Observation.Neutral
                || left.Observation.StructuralIdentity == right.Observation.StructuralIdentity)
            {
                throw new InvalidOperationException(
                    $"KL-07 pair {leftId}/{rightId} must succeed with one neutral text and different identities: " +
                    $"'{left.Observation.Neutral}' {left.Observation.StructuralIdentity} vs " +
                    $"'{right.Observation.Neutral}' {right.Observation.StructuralIdentity}.");
            }

            builder.Append($"-- KL-07 acceptance ({leftId} / {rightId}): both values have the neutral text {left.Observation.Neutral},\n");
            builder.Append("-- pinned above, but different kl-struct-v1 identities: neither Lean value has the other's.\n");
            builder.Append($"#guard structural {left.Case.LeanName} != some {LeanAstEncoder.QuoteString(right.Observation.StructuralIdentity!)}\n");
            builder.Append($"#guard structural {right.Case.LeanName} != some {LeanAstEncoder.QuoteString(left.Observation.StructuralIdentity!)}\n\n");
        }
    }
}
