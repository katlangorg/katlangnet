using System.Diagnostics;

namespace KatLang.Tests.LanguageSpec;

/// <summary>
/// Keeps the KatLang Semantic Constitution (<c>docs/constitution/constitution.md</c>) and its one law index
/// (<c>constitution-summary.md</c>) consistent with each other and with their own conventions. The checks are
/// <see cref="ConstitutionConsistency"/>: functions over text that read nothing else and change nothing.
/// <see cref="ConstitutionConsistency.Analyze"/> is the one structural analysis, and both halves of this class go
/// through it. The first half asserts it on the live documents, which <see cref="LiveDocuments"/> reads once
/// for the whole class; the second half proves on in-memory fixtures that each check reports a realistic mistake,
/// one mistake at a time. This class lists no structural check of its own: the list is in
/// <see cref="ConstitutionConsistency"/>.
/// <list type="bullet">
///   <item>The laws and the index, both ways: families, identifiers, order, exact Markdown titles, anchors and
///   link targets, a retired law's own stub included.</item>
///   <item>The index suffixes, derived from the law-level notes as two independent facts: an optional scope note
///   gives <c>*(C#-only)*</c>, and an optional Open note gives <c>*(Open)*</c> with the identifier the note leads
///   with (<c>*Open: Q-54 — …*</c>, <c>*Open: FD-F2 — …*</c>). The scope exceptions are documented in
///   <see cref="ConstitutionMarkerExceptions.Live"/>.</item>
///   <item>Law structure: a rule for an active law, a single stub for a retired one, mergers that name a law and
///   end, and the order of <c>**Qualifications**</c>, <c>**Examples**</c> and <c>**Related laws**</c>.</item>
///   <item>Every fenced <c>katlang</c> program paired with its outcome line. No program is run and no outcome is
///   inferred, rewritten or regenerated: a wrong outcome that looks right is for the reviewer and for the
///   executable specification.</item>
///   <item>Relative links, with the limits the links check of <see cref="ConstitutionConsistency"/> states.</item>
///   <item>Known regressions: dated change notes back in an introduction and a second index in the main
///   document.</item>
/// </list>
/// Beside the structural analysis stands one wording guard,
/// <see cref="ConstitutionConsistency.CheckRepeatedNameArityWording"/>: the superseded cardinality-only reading of
/// <c>ArityMismatch</c> in VAL-08. It looks for two identifiers and one superseded formulation and cannot tell
/// whether a sentence is true, so a small structural fixture needs neither VAL-08 nor NEED-04.
/// <para>
/// The reading guide shares the relative link checks. Other Markdown, including historical records, is checked
/// only for links to Constitution fragments. Nothing here counts laws, words or examples or checks program outcomes.
/// </para>
/// </summary>
public class ConstitutionConsistencyTests(ConstitutionConsistencyTests.LiveDocuments live)
    : IClassFixture<ConstitutionConsistencyTests.LiveDocuments>
{
    private const string ConstitutionDirectory = ConstitutionConsistency.ConstitutionDirectory;

    // ------------------------------------------------------------------------------------------------------------
    // The real documents
    // ------------------------------------------------------------------------------------------------------------

    /// <summary>
    /// The live adapter, and the only code of this class that touches the file system. It reads the three documents
    /// once, when a fact first asks, and analyzes that one snapshot for every fact of the class: a fixture-only run
    /// reads nothing. A link between reading documents is answered from the snapshot, never from a
    /// second read; any other path is resolved against <c>docs/constitution</c> and kept inside the repository.
    /// </summary>
    public sealed class LiveDocuments
    {
        private readonly Lazy<ConstitutionAnalysis> _analysis = new(ReadAndAnalyze);

        // The readers populate mutable law objects. Keep the shared pair private and expose only findings.
        internal IReadOnlyList<ConstitutionCategoryFindings> Categories => _analysis.Value.Categories;

        internal IReadOnlyList<ConstitutionFinding> CheckWording()
            => ConstitutionConsistency.InStableOrder(ConstitutionConsistency.CheckRepeatedNameArityWording(_analysis.Value.Constitution));

        private static ConstitutionAnalysis ReadAndAnalyze()
        {
            var root = Path.TrimEndingDirectorySeparator(Path.GetFullPath(RepoRoot.Find()));
            var directory = Path.Combine(root, ConstitutionDirectory);
            var constitutionPath = Path.GetFullPath(Path.Combine(directory, ConstitutionConsistency.ConstitutionFile));
            var indexPath = Path.GetFullPath(Path.Combine(directory, ConstitutionConsistency.IndexFile));
            var guidePath = Path.GetFullPath(Path.Combine(directory, ConstitutionConsistency.GuideFile));
            var constitution = File.ReadAllText(constitutionPath);
            var index = File.ReadAllText(indexPath);
            var guide = File.ReadAllText(guidePath);

            ConstitutionLinkTarget? Resolve(string relativePath)
            {
                if (Path.IsPathRooted(relativePath) || relativePath.Contains('\0'))
                    return null;

                var full = Path.GetFullPath(Path.Combine(directory, relativePath));
                if (!full.StartsWith(root + Path.DirectorySeparatorChar, StringComparison.Ordinal))
                    return null;

                // Exact paths need no further I/O. For case variants, also check existence so a missing
                // target on a case-sensitive volume stays missing.
                bool MatchesSnapshot(string path)
                    => full == path || ((OperatingSystem.IsWindows() || OperatingSystem.IsMacOS())
                        && full.Equals(path, StringComparison.OrdinalIgnoreCase) && File.Exists(full));

                if (MatchesSnapshot(constitutionPath))
                    return new ConstitutionLinkTarget(constitution);
                if (MatchesSnapshot(indexPath))
                    return new ConstitutionLinkTarget(index);
                if (MatchesSnapshot(guidePath))
                    return new ConstitutionLinkTarget(guide);

                if (Directory.Exists(full))
                    return new ConstitutionLinkTarget(null);

                if (!File.Exists(full))
                    return null;

                return new ConstitutionLinkTarget(full.EndsWith(".md", StringComparison.OrdinalIgnoreCase) ? File.ReadAllText(full) : null);
            }

            return ConstitutionConsistency.Analyze(constitution, index, ConstitutionMarkerExceptions.Live, Resolve, guide, OtherDocuments(root));
        }

        private static IEnumerable<MarkdownLines> OtherDocuments(string root)
        {
            // Include new documents while editing, but never scan ignored build output or backup checkouts.
            var start = new ProcessStartInfo("git")
            {
                WorkingDirectory = root,
                UseShellExecute = false,
                CreateNoWindow = true,
                RedirectStandardOutput = true,
                StandardOutputEncoding = System.Text.Encoding.UTF8,
                ArgumentList = { "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", "*.md" },
            };
            using var git = Process.Start(start) ?? throw new InvalidOperationException("Could not start git ls-files.");
            var output = git.StandardOutput.ReadToEnd();
            git.WaitForExit();
            Assert.Equal(0, git.ExitCode);

            var paths = output.Split('\0', StringSplitOptions.RemoveEmptyEntries);
            Assert.Contains("AGENTS.md", paths);
            foreach (var path in paths)
            {
                if (path is ConstitutionDirectory + "/" + ConstitutionConsistency.ConstitutionFile
                    or ConstitutionDirectory + "/" + ConstitutionConsistency.IndexFile
                    or ConstitutionDirectory + "/" + ConstitutionConsistency.GuideFile)
                    continue;

                // --cached still lists a tracked file deleted from the working tree. It has no links to check.
                var full = Path.Combine(root, path);
                if (!File.Exists(full))
                    continue;

                var text = File.ReadAllText(full);
                if (text.Contains(ConstitutionConsistency.ConstitutionFile + "#", StringComparison.Ordinal))
                    yield return MarkdownLines.Read(path, text);
            }
        }
    }

    /// <summary>
    /// One row for each registered category of structural checks, taken from the checker's own list: a category
    /// registered later is asserted on the live documents without an edit here.
    /// </summary>
    public static TheoryData<string> StructuralCategories()
    {
        var categories = new TheoryData<string>();
        foreach (var category in ConstitutionConsistency.StructuralCategories)
            categories.Add(category);

        return categories;
    }

    [Theory]
    [MemberData(nameof(StructuralCategories))]
    public void LiveDocuments_HaveNoFinding_InAnyStructuralCategory(string category)
    {
        var found = Assert.Single(live.Categories, candidate => candidate.Category == category);

        AssertNoFindings(found.Findings, found.Summary);
    }

    [Fact]
    public void LiveVal08_RefersToNeed04_AndKeepsNoSupersededArityWording()
        => AssertNoFindings(
            live.CheckWording(),
            "VAL-08 keeps a superseded cardinality-only reading of ArityMismatch, lost its reference to NEED-04, or NEED-04 no longer names ArityMismatch");

    // ------------------------------------------------------------------------------------------------------------
    // Fixtures: the same analysis on small in-memory documents
    // ------------------------------------------------------------------------------------------------------------

    /// <summary>
    /// A small Constitution in the live format. It holds what the checks must accept: a short law that only
    /// delegates, a table, an ordered clause, a named subpart, a program that contains headings, links, an anchor
    /// and an arrow line, inline KatLang that looks like a link, a fence that is no program, a merger chain, a
    /// removal that is no merger, prose that merely mentions a question, a dated fragment in a link, and each
    /// kind of marker exception.
    /// <para>
    /// Scope and Open status in all four combinations: neither (VAL-01), a scope note alone (CALL-01, SUP-04), an
    /// Open note alone (CR-1, CR-2) and both (FWD-02, OP-05). The Open notes cover both identifier families
    /// (<c>Q-82</c>, <c>Q-71</c>, <c>FD-F2</c>), a numbered note that cites another identifier later (CR-1), an
    /// unnumbered note that mentions a closed question (CR-2) and a partial scope beside an Open note (OP-05). Two
    /// titles hold code that looks like a marker (SUP-04, SYN-01).
    /// </para>
    /// </summary>
    private static readonly string ValidConstitution = """
        # Fixture Constitution

        It states the fixture's laws. The [law index](constitution-summary.md) lists them, and the [review log](review-log.md#history-moved-2026-12-15) dates its changes.

        ## How to read

        - **Examples.** A fenced program is followed by `⇒` and its outcome. `A[0](1)` is KatLang, not a link.

        ## Law index

        See the [complete law index](constitution-summary.md).

        ## VAL — Values

        Family prose.

        <a id="law-val-01"></a>

        ### VAL-01 — Every value has `one` kind

        - The rule, decided earlier (Q-42). See [CR-1](#law-cr-1).

        **Qualifications**
        - A qualification.

        **Examples**

        ```katlang
        # a heading inside a program
        ## NOT — a family
        ### VAL-99 — not a law
        [VAL-01](#law-val-77) and [gone](gone.md) are text here
        <a id="law-val-55"></a>
        ⇒ not an outcome
        1, 2
        ```
        ⇒ `S[1, 2]`

        `A[0](1)` is `2`, and `x` ⇒ `y` stays inline.

        **Related laws**
        - [CR-1](#law-cr-1) uses it.

        <a id="law-val-02"></a>

        ### VAL-02 — (retired: merged into VAL-01)

        <a id="law-val-03"></a>

        ### VAL-03 — (retired: text was removed, STR-03)

        <a id="law-val-04"></a>

        ### VAL-04 — (retired: merged into VAL-02)

        <a id="law-val-11"></a>

        ### VAL-11 — Representation

        *C#-only in its representation clauses: Lean has one representation.*

        - A rule.

        ## SUP — Supply and forwarding

        <a id="law-sup-04"></a>

        ### SUP-04 — Stacked spread is composition: `E**` means `(E*)*`

        *C#-only by design: placement is parser territory.*

        - A rule.

        <a id="law-fwd-02"></a>

        ### FWD-02 — Bare forwarding is by name

        *C#-only by design.*

        *Open: FD-F2 — which source wins when both rules have one.*

        - The rule states the current behavior.

        <a id="law-op-05"></a>

        ### OP-05 — Arithmetic is exact

        *C#-only for the Decimal128 value model; the integer instance is shared with Lean.*

        *Open: Q-71 — whether the rounding of the fixture is intended.*

        - A rule.

        <a id="law-syn-01"></a>

        ### SYN-01 — An index suffix follows the title, as in `*(Open Q-7)*`

        - A rule. In code, `*Open: Q-9 — not a note*` and `*(C#-only)*` are text.

        ## REF — Call references: `meta`

        <a id="law-cr-1"></a>

        ### CR-1 — META is a binder capability

        *Open: Q-82 — whether the fixture is settled. Q-50 is only cited.*

        - The rule.

        **The route**
        - A named part of the rule.

        *Evidence for Q-50.* Prose that mentions Q-50 confers no status.

        <a id="law-cr-2"></a>

        ### CR-2 — Inert capture

        *Open: whether descending ties are intended. Q-28 settled numeric equality and stays closed.*

        A delegation to [CR-1](#law-cr-1).

        ## CALL — Calls and parameters

        <a id="law-call-01"></a>

        ### CALL-01 — A call selects one callee

        *C#-only by design.*

        1. Step one.

        <a id="law-par-01"></a>

        ### PAR-01 — A parameter binds

        | Column | Law |
        | --- | --- |
        | x | VAL-01 |

        ## LOOP — Loops

        <a id="law-loop-03"></a>

        ### LOOP-03 — The step's rows become the next state

        - Rule.

        ```text
        not a program
        ```

        <a id="law-loop-04"></a>

        ### LOOP-04 — (retired: merged into LOOP-03)

        <a id="law-loop-05"></a>

        ### LOOP-05 — `repeat` invokes the step `count` times

        *C#-only by design: the rejection of a non-integral count (Decimal128 tier).*

        - Rule.
        """.ReplaceLineEndings("\n");

    /// <summary>The index of <see cref="ValidConstitution"/>, in the live entry format.</summary>
    private static readonly string ValidIndex = """
        # Fixture Constitution: law index

        This index lists every law of the [Fixture Constitution](constitution.md). The markers are explained under [How to read](constitution.md#how-to-read).

        - **Markers.** An entry with no marker is Current.

        ## VAL — Values

        - **[VAL-01](constitution.md#law-val-01)** Every value has `one` kind
        - **[VAL-02](constitution.md#law-val-02)** (retired: merged into VAL-01)
        - **[VAL-03](constitution.md#law-val-03)** (retired: text was removed, STR-03)
        - **[VAL-04](constitution.md#law-val-04)** (retired: merged into VAL-02)
        - **[VAL-11](constitution.md#law-val-11)** Representation *(C#-only)*

        ## SUP — Supply and forwarding

        - **[SUP-04](constitution.md#law-sup-04)** Stacked spread is composition: `E**` means `(E*)*` *(C#-only)*
        - **[FWD-02](constitution.md#law-fwd-02)** Bare forwarding is by name *(C#-only)* *(Open FD-F2)*
        - **[OP-05](constitution.md#law-op-05)** Arithmetic is exact *(C#-only: Decimal128)* *(Open Q-71)*
        - **[SYN-01](constitution.md#law-syn-01)** An index suffix follows the title, as in `*(Open Q-7)*`

        ## REF — Call references: `meta`

        - **[CR-1](constitution.md#law-cr-1)** META is a binder capability *(Open Q-82)*
        - **[CR-2](constitution.md#law-cr-2)** Inert capture *(Open)*

        ## CALL — Calls and parameters

        - **[CALL-01](constitution.md#law-call-01)** A call selects one callee *(C#-only)*
        - **[PAR-01](constitution.md#law-par-01)** A parameter binds

        ## LOOP — Loops

        - **[LOOP-03](constitution.md#law-loop-03)** The step's rows become the next state
        - **[LOOP-04](constitution.md#law-loop-04)** (retired: merged into LOOP-03) *(C#-only)*
        - **[LOOP-05](constitution.md#law-loop-05)** `repeat` invokes the step `count` times *(C#-only: non-integral count rejection)*
        """.ReplaceLineEndings("\n");

    // The notes of the fixture that the marker tests edit, exactly as ValidConstitution writes them.
    private const string ScopeNote = "*C#-only by design.*";
    private const string IdentifiedNote = "*Open: FD-F2 — which source wins when both rules have one.*";
    private const string NumberedNote = "*Open: Q-82 — whether the fixture is settled. Q-50 is only cited.*";
    private const string UnnumberedNote = "*Open: whether descending ties are intended. Q-28 settled numeric equality and stays closed.*";
    private const string PartialScopeNote = "*C#-only for the Decimal128 value model; the integer instance is shared with Lean.*";

    /// <summary>A companion record the fixture links to, with the explicit anchor its link names.</summary>
    private const string ReviewLog = "# Review log\n\n<a id=\"history-moved-2026-12-15\"></a>\n\n## Former opening notes\n";

    /// <summary>
    /// LOOP-04 keeps a retired label. VAL-11 and OP-05 have partial notes with a plain and a qualified index
    /// marker respectively. LOOP-05 also requires a specific phrase in its note.
    /// </summary>
    private static readonly ConstitutionMarkerExceptions FixtureExceptions = new(
        new Dictionary<string, string>(StringComparer.Ordinal) { ["LOOP-04"] = "C#-only" },
        new Dictionary<string, ConstitutionPartialScope>(StringComparer.Ordinal)
        {
            ["VAL-11"] = new ConstitutionPartialScope("C#-only", null),
            ["OP-05"] = new ConstitutionPartialScope("C#-only: Decimal128", null),
            ["LOOP-05"] = new ConstitutionPartialScope("C#-only: non-integral count rejection", "non-integral count"),
        });

    [Fact]
    public void ValidFixture_WithItsExceptions_HasNoFindings()
    {
        var analysis = AnalyzeFixture(ValidConstitution, ValidIndex);

        AssertNoFindings(analysis.Findings, "The valid fixture is reported");

        // Every registered category is part of every analysis, with or without findings, so the live theory finds
        // each of its rows and a fixture is held to the same list as the live documents.
        Assert.Equal(ConstitutionConsistency.StructuralCategories, analysis.Categories.Select(static category => category.Category));
        Assert.All(analysis.Categories, static category => Assert.Empty(category.Findings));
    }

    /// <summary>
    /// One independent mistake in each of six categories, none with a consequence in another. Each is reported
    /// once, under its own category and in the aggregate, and the aggregate keeps its stable order whatever the
    /// order of the categories. The expected findings are written out here, not derived from either view.
    /// </summary>
    [Fact]
    public void IndependentMistakesInDifferentCategories_AreEachReportedOnce_UnderTheirCategoryAndInTheAggregate()
    {
        var constitution = Change(ValidConstitution, "(review-log.md#history-moved-2026-12-15)", "(reviews.md#history-moved-2026-12-15)");
        constitution = Change(constitution, "**Qualifications**\n- A qualification.\n", "**Qualifications**\n");
        constitution = Change(constitution, "⇒ `S[1, 2]`\n", string.Empty);
        var index = Change(ValidIndex, "- **Markers.**", "> **Q-50 — owner decision, recorded 2026-11-30.** A sequence with one item is that item.\n\n- **Markers.**");
        index = Change(index, "META is a binder capability", "META is a binder");
        index = Change(index, "A call selects one callee *(C#-only)*", "A call selects one callee");

        var analysis = AnalyzeFixture(constitution, index);

        var link = $"constitution.md:{LineNumber(constitution, static line => line.Contains("(reviews.md#", StringComparison.Ordinal))}: "
            + "link leads to no file; expected an existing file or directory, by a path relative to the document; actual reviews.md";
        var section = $"constitution.md:{LineNumber(constitution, static line => line == "**Qualifications**")}: VAL-01: "
            + "section is empty; expected content under **Qualifications**; actual nothing";
        var outcome = $"constitution.md:{LineNumber(constitution, static line => line == "```")}: VAL-01: "
            + "program has no outcome; expected ⇒ and the outcome on the line after the closing fence; actual a blank line";
        var dated = $"constitution-summary.md:{LineNumber(index, static line => line.StartsWith("> **Q-50", StringComparison.Ordinal))}: "
            + "dated change note in the introduction; expected dated change notes in constitution-review-log.md; "
            + "actual > **Q-50 — owner decision, recorded 2026-11-30.** A sequence with one item is that item.";
        var title = $"constitution-summary.md:{LineNumber(index, static line => line.StartsWith("- **[CR-1]", StringComparison.Ordinal))}: CR-1: "
            + "index title differs from the law heading; expected META is a binder capability; actual META is a binder";
        var marker = $"constitution-summary.md:{LineNumber(index, static line => line.StartsWith("- **[CALL-01]", StringComparison.Ordinal))}: CALL-01: "
            + "index entry lost its marker; expected *(C#-only)*; actual no scope marker";

        // By category: each finding under the category that owns its check, and nowhere else.
        Assert.Equal(
            [
                ("Constitution structure", section),
                ("examples", outcome),
                ("history and single index", dated),
                ("laws and index", title),
                ("links", link),
                ("markers", marker),
            ],
            analysis.Categories
                .SelectMany(static category => category.Findings.Select(finding => (category.Category, finding.ToString())))
                .OrderBy(static found => found.Category, StringComparer.Ordinal));

        // In the aggregate: the same six, once each, the Constitution first and each document by line.
        Assert.Equal([link, section, outcome, dated, title, marker], analysis.Findings.Select(static finding => finding.ToString()));
    }

    /// <summary>
    /// An analysis follows its own two texts, its own exception set and its own resolver. A valid pair, a changed
    /// pair and the valid pair again give the results they give alone, and so does unchanged Markdown with another
    /// link target or another exception set: nothing is kept from one analysis for the next.
    /// </summary>
    [Fact]
    public void EachAnalysis_FollowsItsOwnTextsExceptionsAndResolver_NeverAnEarlierAnalysis()
    {
        var valid = AnalyzeFixture(ValidConstitution, ValidIndex);
        var changed = AnalyzeFixture(ValidConstitution, Change(ValidIndex, "META is a binder capability", "META is a binder"));
        var again = AnalyzeFixture(ValidConstitution, ValidIndex);

        AssertNoFindings(valid.Findings, "The valid pair is reported");
        Assert.Equal(ConstitutionProblem.TitleDrift, Assert.Single(changed.Findings).Problem);
        AssertNoFindings(again.Findings, "The valid pair is reported after a changed pair");
        Assert.NotSame(valid.Constitution, again.Constitution);
        Assert.NotSame(valid.Index, again.Index);

        // The same Markdown, another link target: the review log without the anchor, then no review log at all.
        var files = FixtureFiles(ValidConstitution, ValidIndex);
        var withoutAnchor = Assert.Single(ConstitutionConsistency.Analyze(
            ValidConstitution,
            ValidIndex,
            FixtureExceptions,
            path => path == "review-log.md" ? new ConstitutionLinkTarget("# Review log\n") : files(path)).Findings);
        Assert.Equal(
            (ConstitutionProblem.BrokenFragment, "an anchor or heading of review-log.md", "#history-moved-2026-12-15"),
            (withoutAnchor.Problem, withoutAnchor.Expected, withoutAnchor.Actual));

        var withoutFile = Assert.Single(ConstitutionConsistency.Analyze(
            ValidConstitution,
            ValidIndex,
            FixtureExceptions,
            path => path == "review-log.md" ? null : files(path)).Findings);
        Assert.Equal((ConstitutionProblem.MissingLinkTarget, "review-log.md"), (withoutFile.Problem, withoutFile.Actual));

        // The same Markdown, another exception set: the index-only label of LOOP-04 is no longer excepted.
        var withoutRetiredLabel = new ConstitutionMarkerExceptions(
            new Dictionary<string, string>(StringComparer.Ordinal),
            FixtureExceptions.PartialScopes);
        var unexcepted = Assert.Single(ConstitutionConsistency.Analyze(ValidConstitution, ValidIndex, withoutRetiredLabel, files).Findings);
        Assert.Equal(
            (ConstitutionProblem.UnexpectedMarker, "LOOP-04", "no scope marker", "*(C#-only)*"),
            (unexcepted.Problem, unexcepted.LawId ?? string.Empty, unexcepted.Expected, unexcepted.Actual));

        // Every analysis asks its own resolver, once for each path its pair links to.
        var asked = new List<string>();
        ConstitutionLinkTarget? Recording(string path)
        {
            asked.Add(path);
            return files(path);
        }

        AssertNoFindings(ConstitutionConsistency.Analyze(ValidConstitution, ValidIndex, FixtureExceptions, Recording).Findings, "The valid pair is reported after other targets and exceptions");
        Assert.Equal(["constitution-summary.md", "constitution.md", "review-log.md"], asked.Order(StringComparer.Ordinal));
        AssertNoFindings(ConstitutionConsistency.Analyze(ValidConstitution, ValidIndex, FixtureExceptions, Recording).Findings, "The valid pair is reported when it is analyzed again");
        Assert.Equal(6, asked.Count);

        // The earlier results are as they were.
        Assert.Empty(valid.Findings);
        Assert.Equal(ConstitutionProblem.TitleDrift, Assert.Single(changed.Findings).Problem);
    }

    [Fact]
    public void HeadingsAnchorsLinksAndArrowsInsideCode_AreNotRead()
    {
        var constitution = ConstitutionDocument.Read(ConstitutionConsistency.ConstitutionFile, ValidConstitution);

        // The program of VAL-01 holds `## NOT — a family`, `### VAL-99 — not a law`, an anchor, two links and an
        // arrow line. None of them is a family, a law, an anchor, a link or an outcome.
        Assert.Equal(["VAL", "SUP", "REF", "CALL", "LOOP"], constitution.Families.Select(static family => family.Code));
        Assert.Equal(
            [
                "VAL-01", "VAL-02", "VAL-03", "VAL-04", "VAL-11", "SUP-04", "FWD-02", "OP-05", "SYN-01", "CR-1", "CR-2",
                "CALL-01", "PAR-01", "LOOP-03", "LOOP-04", "LOOP-05",
            ],
            constitution.Laws.Select(static law => law.Id));
        Assert.Equal(constitution.Laws.Select(static law => law.AnchorId), constitution.Anchors.Select(static anchor => anchor.Id));
        Assert.DoesNotContain("law-val-55", ConstitutionConsistency.Fragments(constitution.Text));

        // Inline code is KatLang: `A[0](1)` is masked before links are looked for, and the mask keeps positions.
        const string line = "`A[0](1)` is `2`, see [CR-1](#law-cr-1).";
        var masked = ConstitutionConsistency.MaskCodeSpans(line);
        Assert.Equal(line.Length, masked.Length);
        Assert.DoesNotContain("A[0](1)", masked);
        Assert.EndsWith(" is \u0001\u0001\u0001, see [CR-1](#law-cr-1).", masked);

        // A title keeps its markup: the index is compared with `one` in backticks.
        Assert.Equal("Every value has `one` kind", constitution.LawsById["VAL-01"].Title);
    }

    [Fact]
    public void ATitleChangedInBothDocuments_KeepsItsAnchor_AndHasNoFindings()
    {
        var constitution = Change(ValidConstitution, "### VAL-01 — Every value has `one` kind", "### VAL-01 — Each value has exactly `one` kind");
        var index = Change(ValidIndex, "** Every value has `one` kind", "** Each value has exactly `one` kind");

        AssertNoFindings(CheckFixture(constitution, index), "A synchronized title change is reported");
    }

    [Fact]
    public void NavigationAndDatedReferences_AreNeitherAnIndexNorChangeNotes()
    {
        var constitution = Change(ValidConstitution, "## How to read",
            "> **[Earlier review](review-log.md#history-moved-2026-12-15)** See also `2026-12-15`.\n\n"
            + "- [CR-1](#law-cr-1)\n\n[External](//example.org/page)\n\n## How to read");

        AssertNoFindings(CheckFixture(constitution.ReplaceLineEndings("\r\n"), ValidIndex), "A navigation or history link is reported");
    }

    /// <summary>
    /// Only the identifier that leads an Open note, before a spaced em dash, is the note's question. An identifier
    /// in code, in parentheses, in a link, in a later citation or after a later dash leaves the note unnumbered, so
    /// the entry keeps the plain <c>*(Open)*</c>.
    /// </summary>
    [Theory]
    [InlineData("*Open: whether the literal `'Q-42'` is accepted.*")]
    [InlineData("*Open: whether the reverse is intended (Q-28 is closed).*")]
    [InlineData("*Open: whether [Q-28](review-log.md) already covers descending ties.*")]
    [InlineData("*Open: whether FD-F2 or Q-54 decides this — neither is its question.*")]
    [InlineData("*Open: whether `Q-9 — text` in code is read.*")]
    [InlineData("*Open: `Q-9 — text` is printed. Should the dash be escaped?*")]
    [InlineData("*Open: `Q-28` is a literal. Should the order change?*")]
    [InlineData("*Open: [Q-28](review-log.md) settled equality. Should the order change?*")]
    [InlineData("*Open: (Q-28 is closed.) Should the order change?*")]
    [InlineData("*Open: the design area is deferred, see audit finding A-1.*")]
    public void AnIdentifierOutsideTheLeadingPosition_ConfersNoStatus(string note)
    {
        var analysis = AnalyzeFixture(Change(ValidConstitution, UnnumberedNote, note), ValidIndex);

        AssertNoFindings(analysis.Findings, "A mention supplied a question identifier");
        Assert.Null(analysis.Constitution.LawsById["CR-2"].OpenNote!.QuestionId);
    }

    /// <summary>
    /// Scope and Open status are read as two facts of a law and of its entry: absent, unnumbered and identified Open
    /// notes are three states, a partial scope stays partial beside an Open note, and each note keeps its line.
    /// </summary>
    [Fact]
    public void ScopeAndOpenStatus_AreReadIndependently_FromTheLawAndFromItsEntry()
    {
        // The pair an analysis keeps is the pair its checks read.
        var analysis = AnalyzeFixture(ValidConstitution, ValidIndex);
        var constitution = analysis.Constitution;
        var index = analysis.Index;

        Assert.Equal(
            [
                ("VAL-01", "none", "none", "none", "none"),
                ("VAL-11", "PartialCSharpOnly", "none", "C#-only", "none"),
                ("SUP-04", "WholeLawCSharpOnly", "none", "C#-only", "none"),
                ("FWD-02", "WholeLawCSharpOnly", "FD-F2", "C#-only", "Open FD-F2"),
                ("OP-05", "PartialCSharpOnly", "Q-71", "C#-only: Decimal128", "Open Q-71"),
                ("SYN-01", "none", "none", "none", "none"),
                ("CR-1", "none", "Q-82", "none", "Open Q-82"),
                ("CR-2", "none", "unnumbered", "none", "Open"),
                ("CALL-01", "WholeLawCSharpOnly", "none", "C#-only", "none"),
                ("LOOP-04", "none", "none", "C#-only", "none"),
                ("LOOP-05", "WholeLawCSharpOnly", "none", "C#-only: non-integral count rejection", "none"),
            ],
            new[] { "VAL-01", "VAL-11", "SUP-04", "FWD-02", "OP-05", "SYN-01", "CR-1", "CR-2", "CALL-01", "LOOP-04", "LOOP-05" }
                .Select(id =>
                {
                    var law = constitution.LawsById[id];
                    var entry = index.EntriesById[id];
                    return (
                        id,
                        law.ScopeNote?.Kind.ToString() ?? "none",
                        law.OpenNote is null ? "none" : law.OpenNote.QuestionId ?? "unnumbered",
                        entry.Scope ?? "none",
                        entry.Open ?? "none");
                }));

        // The rule starts after both notes, and each note keeps the line it was read from.
        var forwarding = constitution.LawsById["FWD-02"];
        Assert.Equal(LineNumber(ValidConstitution, static line => line == ScopeNote), forwarding.ScopeNote!.Index + 1);
        Assert.Equal(LineNumber(ValidConstitution, static line => line == IdentifiedNote), forwarding.OpenNote!.Index + 1);
        Assert.Equal("- The rule states the current behavior.", constitution.Text[forwarding.RuleStart]);

        // Marker-like code in a title is title text: it is kept exactly and is never a suffix.
        Assert.Equal("Stacked spread is composition: `E**` means `(E*)*`", index.EntriesById["SUP-04"].Title);
        Assert.Equal("An index suffix follows the title, as in `*(Open Q-7)*`", index.EntriesById["SYN-01"].Title);
        Assert.Equal(constitution.LawsById["SYN-01"].Title, index.EntriesById["SYN-01"].Title);
    }

    /// <summary>
    /// Every combination of the two notes is valid, with ordinary blank lines around them, and each maps to its
    /// suffixes in the same order. <paramref name="notes"/> replaces the two notes of FWD-02 and
    /// <paramref name="suffixes"/> the two suffixes of its entry.
    /// </summary>
    [Theory]
    [InlineData("", "")]
    [InlineData("*C#-only by design.*\n\n", " *(C#-only)*")]
    [InlineData("*C#-only by design: a reason.*\n\n", " *(C#-only)*")]
    [InlineData("*Open: whether both rules apply.*\n\n", " *(Open)*")]
    [InlineData("*Open: Q-9 — whether both rules apply.*\n\n", " *(Open Q-9)*")]
    [InlineData("*Open: FD-F12 — whether both rules apply.*\n\n", " *(Open FD-F12)*")]
    [InlineData("*C#-only by design.*\n\n*Open: whether both rules apply.*\n\n", " *(C#-only)* *(Open)*")]
    [InlineData("*C#-only by design.*\n\n*Open: Q-9 — whether both rules apply.*\n\n", " *(C#-only)* *(Open Q-9)*")]
    [InlineData("\n*C#-only by design: a reason.*\n\n\n*Open: FD-F2 — whether both rules apply.*\n\n\n", " *(C#-only)* *(Open FD-F2)*")]
    public void EveryCombinationOfAScopeNoteAndAnOpenNote_IsAccepted_WithItsSuffixes(string notes, string suffixes)
    {
        var constitution = Change(ValidConstitution, ScopeNote + "\n\n" + IdentifiedNote + "\n\n", notes);
        var index = Change(ValidIndex, "Bare forwarding is by name *(C#-only)* *(Open FD-F2)*", "Bare forwarding is by name" + suffixes);

        var analysis = AnalyzeFixture(constitution, index);

        AssertNoFindings(analysis.Findings, "A valid combination of notes is reported");
        Assert.Equal("- The rule states the current behavior.", constitution.Split('\n')[analysis.Constitution.LawsById["FWD-02"].RuleStart]);
    }

    /// <summary>
    /// LOOP-05 must keep its index qualification and the required phrase in its note even beside an Open note.
    /// </summary>
    [Fact]
    public void AQualifiedScope_IsCheckedTheSameWay_BesideAnOpenNote()
    {
        const string note = "*C#-only by design: the rejection of a non-integral count (Decimal128 tier).*";
        const string suffix = "*(C#-only: non-integral count rejection)*";
        var constitution = Change(ValidConstitution, note, note + "\n\n*Open: Q-9 — whether a fractional count should round.*");
        var index = Change(ValidIndex, suffix, suffix + " *(Open Q-9)*");
        AssertNoFindings(CheckFixture(constitution, index), "A qualified scope beside an Open note is reported");

        var drifted = Assert.Single(CheckFixture(constitution, Change(index, suffix, "*(C#-only)*")));
        Assert.Equal(
            (ConstitutionProblem.MarkerMismatch, "LOOP-05", suffix, "*(C#-only)*"),
            (drifted.Problem, drifted.LawId ?? string.Empty, drifted.Expected, drifted.Actual));

        var unpinned = Assert.Single(CheckFixture(Change(constitution, "the rejection of a non-integral count (Decimal128 tier)", "host policy"), index));
        Assert.Equal(
            (ConstitutionProblem.PartialScopeLost, "LOOP-05", "a note that keeps 'non-integral count'"),
            (unpinned.Problem, unpinned.LawId ?? string.Empty, unpinned.Expected));
    }

    [Fact]
    public void ATableComparingLawsInARule_IsNotAnIndex()
    {
        var constitution = Change(ValidConstitution, "| Column | Law |\n| --- | --- |\n| x | VAL-01 |",
            "| Law | Applies when |\n| --- | --- |\n| CR-1 | first |\n| CR-2 | second |");

        AssertNoFindings(CheckFixture(constitution, ValidIndex), "A rule table was read as an index");
    }

    /// <summary>
    /// The limit of these checks, pinned so that nobody relies on them for it: a law removed from BOTH documents
    /// leaves two documents that agree. Only a reviewer who compares the patch with the documents as they were
    /// catches it, as the Constitution's How to read says.
    /// </summary>
    [Fact]
    public void ALawRemovedFromBothDocuments_PassesEveryCheck()
    {
        var constitution = Change(
            ValidConstitution,
            "<a id=\"law-par-01\"></a>\n\n### PAR-01 — A parameter binds\n\n| Column | Law |\n| --- | --- |\n| x | VAL-01 |\n\n",
            string.Empty);
        var index = Change(ValidIndex, "- **[PAR-01](constitution.md#law-par-01)** A parameter binds\n", string.Empty);

        AssertNoFindings(CheckFixture(constitution, index), "A law removed from both documents is reported");
    }

    /// <summary>
    /// One mistake at a time: <paramref name="document"/> (<c>constitution</c> or <c>index</c>) has
    /// <paramref name="before"/> replaced by <paramref name="after"/>, and the checks must report the finding the
    /// remaining columns describe. A mistake can have further consequences (a renamed anchor also breaks the links
    /// to it); the row names the diagnostic that identifies the mistake.
    /// </summary>
    [Theory]
    [MemberData(nameof(Mistakes))]
    public void OneMistake_IsReportedWithItsDiagnostic(
        string mistake,
        string document,
        string before,
        string after,
        string file,
        string? lawId,
        string problem,
        string expected,
        string actual)
    {
        Assert.Contains(document, new[] { "constitution", "index" });
        var constitution = document == "constitution" ? Change(ValidConstitution, before, after) : ValidConstitution;
        var index = document == "index" ? Change(ValidIndex, before, after) : ValidIndex;

        var findings = CheckFixture(constitution, index);

        Assert.True(
            findings.Any(finding => finding.File == file
                && finding.LawId == lawId
                && finding.Problem == problem
                && finding.Expected == expected
                && finding.Actual == actual),
            $"{mistake}: no finding in {file} for {lawId ?? "no law"} says '{problem}; expected {expected}; actual {actual}'. Reported:\n"
            + string.Join("\n", findings));
    }

    public static TheoryData<string, string, string, string, string, string?, string, string, string> Mistakes() => new()
    {
        // ---- laws and index, both ways
        {
            "a law without an index entry", "index",
            "- **[PAR-01](constitution.md#law-par-01)** A parameter binds\n", "",
            "constitution.md", "PAR-01", ConstitutionProblem.LawMissingFromIndex,
            "- **[PAR-01](constitution.md#law-par-01)** A parameter binds", "no entry"
        },
        {
            "an index entry whose law is gone", "constitution",
            "<a id=\"law-par-01\"></a>\n\n### PAR-01 — A parameter binds\n\n| Column | Law |\n| --- | --- |\n| x | VAL-01 |\n\n", "",
            "constitution-summary.md", "PAR-01", ConstitutionProblem.EntryWithoutLaw,
            "a ### PAR-01 — … heading in the Constitution", "none"
        },
        {
            "an identifier used by two laws", "constitution",
            "### CR-2 — Inert capture", "### CR-1 — Inert capture",
            "constitution.md", "CR-1", ConstitutionProblem.DuplicateLaw,
            "one heading per identifier", "a second heading"
        },
        {
            "an identifier listed twice in the index", "index",
            "- **[CR-2](constitution.md#law-cr-2)** Inert capture *(Open)*", "- **[CR-1](constitution.md#law-cr-1)** META is a binder capability *(Open Q-82)*",
            "constitution-summary.md", "CR-1", ConstitutionProblem.DuplicateEntry,
            "one entry per identifier", "a second entry"
        },
        {
            "a family moved in the index", "index",
            "## CALL — Calls and parameters\n\n- **[CALL-01](constitution.md#law-call-01)** A call selects one callee *(C#-only)*\n- **[PAR-01](constitution.md#law-par-01)** A parameter binds\n\n## LOOP — Loops\n\n- **[LOOP-03](constitution.md#law-loop-03)** The step's rows become the next state\n- **[LOOP-04](constitution.md#law-loop-04)** (retired: merged into LOOP-03) *(C#-only)*\n- **[LOOP-05](constitution.md#law-loop-05)** `repeat` invokes the step `count` times *(C#-only: non-integral count rejection)*",
            "## LOOP — Loops\n\n- **[LOOP-03](constitution.md#law-loop-03)** The step's rows become the next state\n- **[LOOP-04](constitution.md#law-loop-04)** (retired: merged into LOOP-03) *(C#-only)*\n- **[LOOP-05](constitution.md#law-loop-05)** `repeat` invokes the step `count` times *(C#-only: non-integral count rejection)*\n\n## CALL — Calls and parameters\n\n- **[CALL-01](constitution.md#law-call-01)** A call selects one callee *(C#-only)*\n- **[PAR-01](constitution.md#law-par-01)** A parameter binds",
            "constitution-summary.md", null, ConstitutionProblem.FamilyOrder,
            "CALL", "LOOP"
        },
        {
            "two laws exchanged inside a family", "index",
            "- **[CALL-01](constitution.md#law-call-01)** A call selects one callee *(C#-only)*\n- **[PAR-01](constitution.md#law-par-01)** A parameter binds",
            "- **[PAR-01](constitution.md#law-par-01)** A parameter binds\n- **[CALL-01](constitution.md#law-call-01)** A call selects one callee *(C#-only)*",
            "constitution-summary.md", "PAR-01", ConstitutionProblem.LawOrder,
            "CALL-01", "PAR-01"
        },
        {
            "a law listed under the family above its own", "index",
            "## CALL — Calls and parameters\n\n- **[CALL-01](constitution.md#law-call-01)** A call selects one callee *(C#-only)*\n",
            "- **[CALL-01](constitution.md#law-call-01)** A call selects one callee *(C#-only)*\n\n## CALL — Calls and parameters\n\n",
            "constitution-summary.md", "CALL-01", ConstitutionProblem.FamilyPlacement,
            "CALL", "REF"
        },
        {
            "a family heading reworded in the index only", "index",
            "## LOOP — Loops", "## LOOP — Loop steps",
            "constitution-summary.md", null, ConstitutionProblem.FamilyHeadingDrift,
            "LOOP — Loops", "LOOP — Loop steps"
        },
        {
            "a family missing from the index", "index",
            "\n\n## LOOP — Loops\n\n- **[LOOP-03](constitution.md#law-loop-03)** The step's rows become the next state\n- **[LOOP-04](constitution.md#law-loop-04)** (retired: merged into LOOP-03) *(C#-only)*\n- **[LOOP-05](constitution.md#law-loop-05)** `repeat` invokes the step `count` times *(C#-only: non-integral count rejection)*", "",
            "constitution.md", null, ConstitutionProblem.FamilyMissingFromIndex,
            "## LOOP — Loops in constitution-summary.md", "no such heading"
        },
        {
            "an index title that drifts", "index",
            "META is a binder capability", "META is a binder",
            "constitution-summary.md", "CR-1", ConstitutionProblem.TitleDrift,
            "META is a binder capability", "META is a binder"
        },
        {
            "an index title that loses its markup", "index",
            "Every value has `one` kind", "Every value has one kind",
            "constitution-summary.md", "VAL-01", ConstitutionProblem.TitleDrift,
            "Every value has `one` kind", "Every value has one kind"
        },
        {
            "a law heading without the dash", "constitution",
            "### CR-2 — Inert capture", "### CR-2 - Inert capture",
            "constitution.md", "CR-2", ConstitutionProblem.MalformedLawHeading,
            "### ID — Title", "### CR-2 - Inert capture"
        },
        {
            "an index entry without its link", "index",
            "- **[PAR-01](constitution.md#law-par-01)** A parameter binds", "- **PAR-01** A parameter binds",
            "constitution-summary.md", "PAR-01", ConstitutionProblem.MalformedIndexEntry,
            "- **[ID](constitution.md#law-id)** Title", "- **PAR-01** A parameter binds"
        },
        {
            "a family code used by two families", "constitution",
            "## CALL — Calls and parameters", "## REF — Calls and parameters",
            "constitution.md", null, ConstitutionProblem.DuplicateFamily,
            "one heading per family", "REF — Calls and parameters"
        },
        {
            "a family left without a law", "constitution",
            "## LOOP — Loops", "## TXT — Text\n\n## LOOP — Loops",
            "constitution.md", null, ConstitutionProblem.EmptyFamily,
            "at least one law under the family", "TXT — Text"
        },
        {
            "a family heading without its code", "constitution",
            "## LOOP — Loops", "## Loops",
            "constitution.md", null, ConstitutionProblem.MalformedFamilyHeading,
            "## CODE — Title", "## Loops"
        },
        {
            "laws above the first family heading", "constitution",
            "## VAL — Values\n\nFamily prose.\n\n", "",
            "constitution.md", "VAL-01", ConstitutionProblem.LawOutsideFamily,
            "a family heading above the law", "no family heading yet"
        },
        {
            "an index family the Constitution does not have", "index",
            "## LOOP — Loops", "## LOOPS — Loops",
            "constitution-summary.md", null, ConstitutionProblem.FamilyNotInConstitution,
            "a family heading of the Constitution", "LOOPS — Loops"
        },
        {
            "index entries above the first family heading", "index",
            "## VAL — Values\n\n", "",
            "constitution-summary.md", "VAL-01", ConstitutionProblem.EntryOutsideFamily,
            "index entries under a family heading", "- **[VAL-01](constitution.md#law-val-01)** Every value has `one` kind"
        },

        // ---- anchors and index targets
        {
            "a wrong anchor", "constitution",
            "<a id=\"law-cr-1\"></a>", "<a id=\"law-cr1\"></a>",
            "constitution.md", "CR-1", ConstitutionProblem.WrongAnchor,
            "law-cr-1", "law-cr1"
        },
        {
            "an anchor separated from its heading", "constitution",
            "<a id=\"law-cr-2\"></a>\n\n### CR-2", "<a id=\"law-cr-2\"></a>\n\nA stray paragraph.\n\n### CR-2",
            "constitution.md", null, ConstitutionProblem.OrphanAnchor,
            "a law heading directly below the anchor", "law-cr-2"
        },
        {
            "a law without its anchor", "constitution",
            "<a id=\"law-call-01\"></a>\n\n", "",
            "constitution.md", "CALL-01", ConstitutionProblem.MissingAnchor,
            "<a id=\"law-call-01\"></a> above the heading", "no anchor line"
        },
        {
            "an anchor identifier used twice", "constitution",
            "<a id=\"law-cr-2\"></a>", "<a id=\"law-cr-1\"></a>",
            "constitution.md", null, ConstitutionProblem.DuplicateAnchor,
            "one anchor per identifier", "law-cr-1"
        },
        {
            "an anchor in another form", "constitution",
            "<a id=\"law-cr-2\"></a>", "<a name=\"law-cr-2\"></a>",
            "constitution.md", null, ConstitutionProblem.MalformedAnchor,
            "<a id=\"law-…\"></a> alone on its line", "<a name=\"law-cr-2\"></a>"
        },
        {
            "an index link swapped to another law", "index",
            "[CR-1](constitution.md#law-cr-1)", "[CR-1](constitution.md#law-cr-2)",
            "constitution-summary.md", "CR-1", ConstitutionProblem.WrongIndexTarget,
            "constitution.md#law-cr-1", "constitution.md#law-cr-2"
        },
        {
            "an index link with another path", "index",
            "[VAL-01](constitution.md#law-val-01)", "[VAL-01](./constitution.md#law-val-01)",
            "constitution-summary.md", "VAL-01", ConstitutionProblem.WrongIndexTarget,
            "constitution.md#law-val-01", "./constitution.md#law-val-01"
        },
        {
            "a retired entry linked to its successor", "index",
            "[VAL-02](constitution.md#law-val-02)", "[VAL-02](constitution.md#law-val-01)",
            "constitution-summary.md", "VAL-02", ConstitutionProblem.WrongIndexTarget,
            "constitution.md#law-val-02", "constitution.md#law-val-01"
        },

        // ---- retired laws and mergers
        {
            "a missing retired stub", "constitution",
            "<a id=\"law-val-03\"></a>\n\n### VAL-03 — (retired: text was removed, STR-03)\n\n", "",
            "constitution-summary.md", "VAL-03", ConstitutionProblem.EntryWithoutLaw,
            "a ### VAL-03 — … heading in the Constitution", "none"
        },
        {
            "a retired law that keeps its former rule", "constitution",
            "### VAL-03 — (retired: text was removed, STR-03)\n", "### VAL-03 — (retired: text was removed, STR-03)\n\n- The former rule.\n",
            "constitution.md", "VAL-03", ConstitutionProblem.RetiredLawHasBody,
            "the one-line stub alone", "- The former rule."
        },
        {
            "a merger cycle", "constitution",
            "(retired: merged into VAL-01)", "(retired: merged into VAL-04)",
            "constitution.md", "VAL-02", ConstitutionProblem.MergerCycle,
            "a merger chain that ends", "VAL-02 → VAL-04 → VAL-02"
        },
        {
            "a merger into a law that does not exist", "constitution",
            "(retired: merged into VAL-01)", "(retired: merged into VAL-77)",
            "constitution.md", "VAL-02", ConstitutionProblem.MergerSuccessorMissing,
            "a law VAL-77 in the Constitution", "none"
        },
        {
            "a merger that names no successor", "constitution",
            "(retired: merged into VAL-01)", "(retired: merged into the first law)",
            "constitution.md", "VAL-02", ConstitutionProblem.MergerWithoutSuccessor,
            "merged into ID", "(retired: merged into the first law)"
        },
        {
            "a merger whose successor merely starts with a valid ID", "constitution",
            "(retired: merged into VAL-01)", "(retired: merged into VAL-01x)",
            "constitution.md", "VAL-02", ConstitutionProblem.MergerWithoutSuccessor,
            "merged into ID", "(retired: merged into VAL-01x)"
        },
        {
            "a retired stub without its reason", "constitution",
            "### VAL-03 — (retired: text was removed, STR-03)", "### VAL-03 — (retired)",
            "constitution.md", "VAL-03", ConstitutionProblem.MalformedRetiredStub,
            "(retired: reason)", "(retired)"
        },

        // ---- markers: the Open dimension
        {
            "a later citation taken as the note's identifier", "index",
            "*(Open Q-82)*", "*(Open Q-50)*",
            "constitution-summary.md", "CR-1", ConstitutionProblem.MarkerMismatch,
            "*(Open Q-82)*", "*(Open Q-50)*"
        },
        {
            "an Open identifier dropped from the index", "index",
            "*(Open Q-82)*", "*(Open)*",
            "constitution-summary.md", "CR-1", ConstitutionProblem.MarkerMismatch,
            "*(Open Q-82)*", "*(Open)*"
        },
        {
            "a closed question the unnumbered note mentions, taken as its identifier", "index",
            "Inert capture *(Open)*", "Inert capture *(Open Q-28)*",
            "constitution-summary.md", "CR-2", ConstitutionProblem.MarkerMismatch,
            "*(Open)*", "*(Open Q-28)*"
        },
        {
            "a question renumbered in the law's note only", "constitution",
            "*Open: Q-82 — whether", "*Open: Q-83 — whether",
            "constitution-summary.md", "CR-1", ConstitutionProblem.MarkerMismatch,
            "*(Open Q-83)*", "*(Open Q-82)*"
        },
        {
            "an Open identifier of the other family", "index",
            "*(Open FD-F2)*", "*(Open Q-2)*",
            "constitution-summary.md", "FWD-02", ConstitutionProblem.MarkerMismatch,
            "*(Open FD-F2)*", "*(Open Q-2)*"
        },
        {
            "an Open identifier dropped beside a scope marker", "index",
            "*(C#-only)* *(Open FD-F2)*", "*(C#-only)* *(Open)*",
            "constitution-summary.md", "FWD-02", ConstitutionProblem.MarkerMismatch,
            "*(Open FD-F2)*", "*(Open)*"
        },
        {
            "the Open marker lost beside a kept scope marker", "index",
            "Bare forwarding is by name *(C#-only)* *(Open FD-F2)*", "Bare forwarding is by name *(C#-only)*",
            "constitution-summary.md", "FWD-02", ConstitutionProblem.MissingMarker,
            "*(Open FD-F2)*", "no Open marker"
        },
        {
            "the Open note lost beside a kept scope note", "constitution",
            ScopeNote + "\n\n" + IdentifiedNote + "\n\n", ScopeNote + "\n\n",
            "constitution-summary.md", "FWD-02", ConstitutionProblem.UnexpectedMarker,
            "no Open marker", "*(Open FD-F2)*"
        },
        {
            "an Open marker for a question that prose only mentions", "index",
            "Every value has `one` kind", "Every value has `one` kind *(Open Q-42)*",
            "constitution-summary.md", "VAL-01", ConstitutionProblem.UnexpectedMarker,
            "no Open marker", "*(Open Q-42)*"
        },
        {
            "an Open marker on a law that states only its scope", "index",
            "A call selects one callee *(C#-only)*", "A call selects one callee *(C#-only)* *(Open)*",
            "constitution-summary.md", "CALL-01", ConstitutionProblem.UnexpectedMarker,
            "no Open marker", "*(Open)*"
        },

        // ---- markers: the scope dimension
        {
            "a scope marker lost from the index", "index",
            "A call selects one callee *(C#-only)*", "A call selects one callee",
            "constitution-summary.md", "CALL-01", ConstitutionProblem.MissingMarker,
            "*(C#-only)*", "no scope marker"
        },
        {
            "a scope note lost from the law", "constitution",
            "*C#-only by design.*\n\n1. Step one.", "1. Step one.",
            "constitution-summary.md", "CALL-01", ConstitutionProblem.UnexpectedMarker,
            "no scope marker", "*(C#-only)*"
        },
        {
            "the scope marker lost beside a kept Open marker", "index",
            "Bare forwarding is by name *(C#-only)* *(Open FD-F2)*", "Bare forwarding is by name *(Open FD-F2)*",
            "constitution-summary.md", "FWD-02", ConstitutionProblem.MissingMarker,
            "*(C#-only)*", "no scope marker"
        },
        {
            "the scope note lost beside a kept Open note", "constitution",
            ScopeNote + "\n\n" + IdentifiedNote, IdentifiedNote,
            "constitution-summary.md", "FWD-02", ConstitutionProblem.UnexpectedMarker,
            "no scope marker", "*(C#-only)*"
        },
        {
            "a scope marker on a law that states only an open question", "index",
            "Inert capture *(Open)*", "Inert capture *(C#-only)* *(Open)*",
            "constitution-summary.md", "CR-2", ConstitutionProblem.UnexpectedMarker,
            "no scope marker", "*(C#-only)*"
        },
        {
            "the qualification of a partial scope dropped from the index", "index",
            "*(C#-only: non-integral count rejection)*", "*(C#-only)*",
            "constitution-summary.md", "LOOP-05", ConstitutionProblem.MarkerMismatch,
            "*(C#-only: non-integral count rejection)*", "*(C#-only)*"
        },
        {
            "the qualification of a partial scope dropped from the note", "constitution",
            "*C#-only by design: the rejection of a non-integral count (Decimal128 tier).*", "*C#-only by design: host policy.*",
            "constitution.md", "LOOP-05", ConstitutionProblem.PartialScopeLost,
            "a note that keeps 'non-integral count'", "*C#-only by design: host policy.*"
        },
        {
            "a partial scope widened to the whole law", "constitution",
            "*C#-only in its representation clauses: Lean has one representation.*", "*C#-only by design.*",
            "constitution.md", "VAL-11", ConstitutionProblem.PartialScopeLost,
            "a note that names the C#-only part of the law", "*C#-only by design.*"
        },
        {
            "a whole-law reason in place of a partial scope", "constitution",
            "*C#-only in its representation clauses: Lean has one representation.*", "*C#-only by design: Lean has one representation.*",
            "constitution.md", "VAL-11", ConstitutionProblem.PartialScopeLost,
            "a note that names the C#-only part of the law", "*C#-only by design: Lean has one representation.*"
        },
        {
            "a partial scope on a law that is not registered for one", "constitution",
            "*C#-only by design.*\n\n1. Step one.", "*C#-only for its first step.*\n\n1. Step one.",
            "constitution.md", "CALL-01", ConstitutionProblem.UnregisteredPartialScope,
            "*C#-only by design…*, or the law registered as a partial scope", "*C#-only for its first step.*"
        },
        {
            "a partial scope widened beside a matching Open identifier", "constitution",
            PartialScopeNote, "*C#-only by design: the Decimal128 value model.*",
            "constitution.md", "OP-05", ConstitutionProblem.PartialScopeLost,
            "a note that names the C#-only part of the law", "*C#-only by design: the Decimal128 value model.*"
        },
        {
            "a partial scope note lost beside a kept Open note", "constitution",
            PartialScopeNote + "\n\n", "",
            "constitution.md", "OP-05", ConstitutionProblem.PartialScopeLost,
            "a C#-only note that names the part of the law", "no C#-only note"
        },
        {
            "a qualification added to a plain partial scope marker", "index",
            "Representation *(C#-only)*", "Representation *(C#-only: Decimal128)*",
            "constitution-summary.md", "VAL-11", ConstitutionProblem.MarkerMismatch,
            "*(C#-only)*", "*(C#-only: Decimal128)*"
        },
        {
            "a scope qualification lost beside a matching Open identifier", "index",
            "Arithmetic is exact *(C#-only: Decimal128)* *(Open Q-71)*", "Arithmetic is exact *(C#-only)* *(Open Q-71)*",
            "constitution-summary.md", "OP-05", ConstitutionProblem.MarkerMismatch,
            "*(C#-only: Decimal128)*", "*(C#-only)*"
        },
        {
            "the index-only label dropped from a retired entry", "index",
            "(retired: merged into LOOP-03) *(C#-only)*", "(retired: merged into LOOP-03)",
            "constitution-summary.md", "LOOP-04", ConstitutionProblem.MissingMarker,
            "*(C#-only)*", "no scope marker"
        },
        {
            "a label added to a retired entry that has none", "index",
            "(retired: merged into VAL-01)", "(retired: merged into VAL-01) *(C#-only)*",
            "constitution-summary.md", "VAL-02", ConstitutionProblem.UnexpectedMarker,
            "no scope marker", "*(C#-only)*"
        },

        // ---- markers: the form and order of index suffixes
        {
            "a misspelled marker", "index",
            "*(Open Q-82)*", "*(Opne Q-82)*",
            "constitution-summary.md", "CR-1", ConstitutionProblem.MalformedMarker,
            "*(C#-only)*, *(C#-only: scope)*, *(Open)*, *(Open Q-n)* or *(Open FD-Fn)*", "*(Opne Q-82)*"
        },
        {
            "an Open marker with an identifier of no supported family", "index",
            "*(Open FD-F2)*", "*(Open FD-2)*",
            "constitution-summary.md", "FWD-02", ConstitutionProblem.MalformedMarker,
            "*(C#-only)*, *(C#-only: scope)*, *(Open)*, *(Open Q-n)* or *(Open FD-Fn)*", "*(Open FD-2)*"
        },
        {
            "an Open marker that names two questions", "index",
            "*(Open Q-82)*", "*(Open Q-82, Q-83)*",
            "constitution-summary.md", "CR-1", ConstitutionProblem.MalformedMarker,
            "*(C#-only)*, *(C#-only: scope)*, *(Open)*, *(Open Q-n)* or *(Open FD-Fn)*", "*(Open Q-82, Q-83)*"
        },
        {
            "a marker without its asterisks", "index",
            "Inert capture *(Open)*", "Inert capture (Open)",
            "constitution-summary.md", "CR-2", ConstitutionProblem.MalformedMarker,
            "a marker written *(…)* after the title", "Inert capture (Open)"
        },
        {
            "the Open marker before the scope marker", "index",
            "*(C#-only)* *(Open FD-F2)*", "*(Open FD-F2)* *(C#-only)*",
            "constitution-summary.md", "FWD-02", ConstitutionProblem.MarkerOrder,
            "the scope marker, then the Open marker", "*(Open FD-F2)* *(C#-only)*"
        },
        {
            "a scope marker written twice", "index",
            "*(C#-only)* *(Open FD-F2)*", "*(C#-only)* *(C#-only)* *(Open FD-F2)*",
            "constitution-summary.md", "FWD-02", ConstitutionProblem.RepeatedMarker,
            "one scope marker", "*(C#-only)* *(C#-only)* *(Open FD-F2)*"
        },
        {
            "an Open marker written twice", "index",
            "*(C#-only)* *(Open FD-F2)*", "*(C#-only)* *(Open FD-F2)* *(Open)*",
            "constitution-summary.md", "FWD-02", ConstitutionProblem.RepeatedMarker,
            "one Open marker", "*(C#-only)* *(Open FD-F2)* *(Open)*"
        },
        {
            "a marker written before the title", "index",
            "Bare forwarding is by name *(C#-only)* *(Open FD-F2)*", "*(Open FD-F2)* Bare forwarding is by name *(C#-only)*",
            "constitution-summary.md", "FWD-02", ConstitutionProblem.MisplacedMarker,
            "every marker after the title", "*(Open FD-F2)* Bare forwarding is by name"
        },

        // ---- markers: the form, order and place of law-level notes
        {
            "a note in a form the markers cannot be derived from", "constitution",
            UnnumberedNote, "*Open (unnumbered).*",
            "constitution.md", "CR-2", ConstitutionProblem.MalformedNote,
            "*C#-only by design.*, *C#-only by design: reason.*, *C#-only in|for part.*, *Open: question.* or *Open: ID — question.*", "*Open (unnumbered).*"
        },
        {
            "a note moved below the rule", "constitution",
            UnnumberedNote + "\n\nA delegation to [CR-1](#law-cr-1).", "A delegation to [CR-1](#law-cr-1).\n\n" + UnnumberedNote,
            "constitution.md", "CR-2", ConstitutionProblem.MisplacedNote,
            "the note directly under the heading", UnnumberedNote
        },
        {
            "an extra note appended to a rule", "constitution",
            "1. Step one.", "1. Step one. *Open: which source wins?*",
            "constitution.md", "CALL-01", ConstitutionProblem.MisplacedNote,
            "the note directly under the heading", "1. Step one. *Open: which source wins?*"
        },
        {
            "a note inside the heading", "constitution",
            "### CALL-01 — A call selects one callee", "### CALL-01 — A call selects one callee *Open: which source wins?*",
            "constitution.md", "CALL-01", ConstitutionProblem.MisplacedNote,
            "the note directly under the heading", "A call selects one callee *Open: which source wins?*"
        },
        {
            "an index suffix in the law body", "constitution",
            "1. Step one.", "1. Step one.\n\n*(Open)*",
            "constitution.md", "CALL-01", ConstitutionProblem.MisplacedNote,
            "the note directly under the heading", "*(Open)*"
        },
        {
            "the Open note above the scope note", "constitution",
            ScopeNote + "\n\n" + IdentifiedNote, IdentifiedNote + "\n\n" + ScopeNote,
            "constitution.md", "FWD-02", ConstitutionProblem.NoteOrder,
            "the C#-only note, then the Open note", "the Open note first"
        },
        {
            "a second scope note", "constitution",
            ScopeNote + "\n\n" + IdentifiedNote, ScopeNote + "\n\n*C#-only by design: stated again.*\n\n" + IdentifiedNote,
            "constitution.md", "FWD-02", ConstitutionProblem.RepeatedNote,
            "one C#-only note", "a second C#-only note"
        },
        {
            "a second Open note", "constitution",
            IdentifiedNote, IdentifiedNote + "\n\n*Open: whether a second question fits here.*",
            "constitution.md", "FWD-02", ConstitutionProblem.RepeatedNote,
            "one Open note", "a second Open note"
        },
        {
            "two notes written as one paragraph", "constitution",
            ScopeNote + "\n\n" + IdentifiedNote, ScopeNote + "\n" + IdentifiedNote,
            "constitution.md", "FWD-02", ConstitutionProblem.NoteSharesParagraph,
            "a blank line after the note", IdentifiedNote
        },
        {
            "a note run into the rule", "constitution",
            IdentifiedNote + "\n\n- The rule states", IdentifiedNote + "\n- The rule states",
            "constitution.md", "FWD-02", ConstitutionProblem.NoteSharesParagraph,
            "a blank line after the note", "- The rule states the current behavior."
        },
        {
            "both notes present but no rule", "constitution",
            "- The rule states the current behavior.\n\n", "",
            "constitution.md", "FWD-02", ConstitutionProblem.ActiveLawWithoutRule,
            "a rule or a delegation under the heading", "an empty law"
        },

        // ---- markers: the question an Open note leads with
        {
            "an identifier followed by a comma, not by the dash", "constitution",
            "*Open: Q-82 — whether", "*Open: Q-82, whether",
            "constitution.md", "CR-1", ConstitutionProblem.MalformedOpenId,
            "*Open: Q-n — question* or *Open: FD-Fn — question*", "Q-82, whether the fixture is settled. Q-50 is only cited."
        },
        {
            "a hyphen in place of the em dash", "constitution",
            "*Open: Q-82 — whether", "*Open: Q-82 - whether",
            "constitution.md", "CR-1", ConstitutionProblem.MalformedOpenId,
            "*Open: Q-n — question* or *Open: FD-Fn — question*", "Q-82 - whether the fixture is settled. Q-50 is only cited."
        },
        {
            "an identifier in parentheses", "constitution",
            "*Open: Q-82 — whether", "*Open: (Q-82) — whether",
            "constitution.md", "CR-1", ConstitutionProblem.MalformedOpenId,
            "*Open: Q-n — question* or *Open: FD-Fn — question*", "(Q-82)"
        },
        {
            "an identifier written as a link", "constitution",
            "*Open: Q-82 — whether", "*Open: [Q-82](review-log.md) — whether",
            "constitution.md", "CR-1", ConstitutionProblem.MalformedOpenId,
            "*Open: Q-n — question* or *Open: FD-Fn — question*", "[Q-82](review-log.md)"
        },
        {
            "an identifier written as code", "constitution",
            "*Open: Q-82 — whether", "*Open: `Q-82` — whether",
            "constitution.md", "CR-1", ConstitutionProblem.MalformedOpenId,
            "*Open: Q-n — question* or *Open: FD-Fn — question*", "`Q-82`"
        },
        {
            "an identifier without its hyphen", "constitution",
            "*Open: Q-82 — whether", "*Open: Q82 — whether",
            "constitution.md", "CR-1", ConstitutionProblem.MalformedOpenId,
            "*Open: Q-n — question* or *Open: FD-Fn — question*", "Q82"
        },
        {
            "a ledger identifier of no open-question family", "constitution",
            "*Open: FD-F2 — which", "*Open: FD-2 — which",
            "constitution.md", "FWD-02", ConstitutionProblem.MalformedOpenId,
            "*Open: Q-n — question* or *Open: FD-Fn — question*", "FD-2"
        },
        {
            "a nonnumeric question identifier with a plain Open suffix", "constitution",
            UnnumberedNote, "*Open: Q-X — whether the order is intended.*",
            "constitution.md", "CR-2", ConstitutionProblem.MalformedOpenId,
            "*Open: Q-n — question* or *Open: FD-Fn — question*", "Q-X"
        },
        {
            "a ledger prefix without digits with a plain Open suffix", "constitution",
            UnnumberedNote, "*Open: FD-F — which source wins?*",
            "constitution.md", "CR-2", ConstitutionProblem.MalformedOpenId,
            "*Open: Q-n — question* or *Open: FD-Fn — question*", "FD-F"
        },
        {
            "a separator without an identifier", "constitution",
            UnnumberedNote, "*Open: — which source wins?*",
            "constitution.md", "CR-2", ConstitutionProblem.MalformedOpenId,
            "*Open: Q-n — question* or *Open: FD-Fn — question*", "— which source wins?"
        },
        {
            "another record's identifier in the leading position", "constitution",
            "*Open: Q-82 — whether", "*Open: A-1 — whether",
            "constitution.md", "CR-1", ConstitutionProblem.MalformedOpenId,
            "*Open: Q-n — question* or *Open: FD-Fn — question*", "A-1"
        },
        {
            "two identifiers in the leading position", "constitution",
            "*Open: Q-82 — whether", "*Open: Q-82, Q-83 — whether",
            "constitution.md", "CR-1", ConstitutionProblem.ConflictingOpenIds,
            "one question identifier", "Q-82, Q-83"
        },
        {
            "a second identifier after the dash", "constitution",
            "*Open: Q-82 — whether", "*Open: Q-82 — FD-F2 — whether",
            "constitution.md", "CR-1", ConstitutionProblem.ConflictingOpenIds,
            "one question identifier", "Q-82, FD-F2"
        },
        {
            "an identifier with no question", "constitution",
            NumberedNote, "*Open: Q-82.*",
            "constitution.md", "CR-1", ConstitutionProblem.EmptyOpenQuestion,
            "a question after Q-82 — ", "Q-82."
        },
        {
            "an identifier and its dash with no question", "constitution",
            NumberedNote, "*Open: Q-82 — ?*",
            "constitution.md", "CR-1", ConstitutionProblem.EmptyOpenQuestion,
            "a question after Q-82 — ", "?"
        },
        {
            "a citation alone after an identifier", "constitution",
            NumberedNote, "*Open: Q-82 — [Q-28](review-log.md).*",
            "constitution.md", "CR-1", ConstitutionProblem.EmptyOpenQuestion,
            "a question after Q-82 — ", "[Q-28](review-log.md)."
        },
        {
            "a parenthesized citation alone", "constitution",
            UnnumberedNote, "*Open: (Q-28).*",
            "constitution.md", "CR-2", ConstitutionProblem.EmptyOpenQuestion,
            "a question after Open:", "(Q-28)."
        },
        {
            "an unnumbered note with no question", "constitution",
            UnnumberedNote, "*Open: ?*",
            "constitution.md", "CR-2", ConstitutionProblem.EmptyOpenQuestion,
            "a question after Open:", "?"
        },
        {
            "an Open note with nothing after its colon", "constitution",
            UnnumberedNote, "*Open:*",
            "constitution.md", "CR-2", ConstitutionProblem.EmptyOpenQuestion,
            "a question after Open:", "nothing"
        },

        // ---- law structure
        {
            "an active law without a rule", "constitution",
            "### PAR-01 — A parameter binds\n\n| Column | Law |\n| --- | --- |\n| x | VAL-01 |\n", "### PAR-01 — A parameter binds\n",
            "constitution.md", "PAR-01", ConstitutionProblem.ActiveLawWithoutRule,
            "a rule or a delegation under the heading", "an empty law"
        },
        {
            "a rule that starts at its qualifications", "constitution",
            "- The rule, decided earlier (Q-42). See [CR-1](#law-cr-1).\n\n", "",
            "constitution.md", "VAL-01", ConstitutionProblem.ActiveLawWithoutRule,
            "a rule or a delegation under the heading", "nothing before **Qualifications**"
        },
        {
            "a program and outcome left in place of the rule", "constitution",
            "A delegation to [CR-1](#law-cr-1).", "```katlang\n1\n```\n⇒ `1`",
            "constitution.md", "CR-2", ConstitutionProblem.ActiveLawWithoutRule,
            "a rule or a delegation under the heading", "only examples or evidence"
        },
        {
            "a misplaced section", "constitution",
            "**Qualifications**\n- A qualification.\n\n**Examples**\n", "**Examples**\n\n**Qualifications**\n- A qualification.\n",
            "constitution.md", "VAL-01", ConstitutionProblem.SectionOrder,
            "**Qualifications**, **Examples**, **Related laws** in that order", "**Qualifications** after **Examples**"
        },
        {
            "a section label used twice", "constitution",
            "- [CR-1](#law-cr-1) uses it.", "- [CR-1](#law-cr-1) uses it.\n\n**Related laws**\n- Again.",
            "constitution.md", "VAL-01", ConstitutionProblem.RepeatedSection,
            "one **Related laws** section", "a second label"
        },
        {
            "a section without content", "constitution",
            "**Qualifications**\n- A qualification.\n", "**Qualifications**\n",
            "constitution.md", "VAL-01", ConstitutionProblem.EmptySection,
            "content under **Qualifications**", "nothing"
        },
        {
            "a section label that is almost right", "constitution",
            "**Qualifications**\n- A qualification.", "**Qualifications.**\n- A qualification.",
            "constitution.md", "VAL-01", ConstitutionProblem.MalformedSectionLabel,
            "**Qualifications**, **Examples** or **Related laws**", "**Qualifications.**"
        },

        // ---- programs and outcomes
        {
            "a missing outcome", "constitution",
            "⇒ `S[1, 2]`\n", "",
            "constitution.md", "VAL-01", ConstitutionProblem.ProgramWithoutOutcome,
            "⇒ and the outcome on the line after the closing fence", "a blank line"
        },
        {
            "a program without an outcome in the index introduction", "index",
            "- **Markers.**", "```katlang\n1\n```\n\n- **Markers.**",
            "constitution-summary.md", null, ConstitutionProblem.ProgramWithoutOutcome,
            "⇒ and the outcome on the line after the closing fence", "a blank line"
        },
        {
            "an outcome separated from its program", "constitution",
            "```\n⇒ `S[1, 2]`", "```\n\n⇒ `S[1, 2]`",
            "constitution.md", "VAL-01", ConstitutionProblem.OrphanOutcome,
            "a fenced katlang program directly above", "⇒ `S[1, 2]`"
        },
        {
            "an empty outcome", "constitution",
            "⇒ `S[1, 2]`", "⇒",
            "constitution.md", "VAL-01", ConstitutionProblem.EmptyOutcome,
            "an outcome after ⇒", "⇒"
        },
        {
            "a second outcome", "constitution",
            "⇒ `S[1, 2]`\n", "⇒ `S[1, 2]`\n⇒ `S[2, 1]`\n",
            "constitution.md", "VAL-01", ConstitutionProblem.DuplicateOutcome,
            "one outcome per program", "⇒ `S[2, 1]`"
        },
        {
            "an outcome under a block that is no program", "constitution",
            "not a program\n```\n", "not a program\n```\n⇒ `7`\n",
            "constitution.md", "LOOP-03", ConstitutionProblem.OrphanOutcome,
            "a fenced katlang program directly above", "⇒ `7`"
        },
        {
            "a program fence that lost its language", "constitution",
            "```katlang\n", "```\n",
            "constitution.md", "VAL-01", ConstitutionProblem.FenceWithoutLanguage,
            "```katlang with an outcome, or the language of the block", "```"
        },
        {
            "a broken fence", "constitution",
            "1, 2\n```\n⇒", "1, 2\n⇒",
            "constitution.md", "VAL-01", ConstitutionProblem.FenceInsideFence,
            "a closing fence line before another fence opens", "```text"
        },
        {
            "a fence that never closes", "constitution",
            "not a program\n```\n", "not a program\n",
            "constitution.md", "LOOP-03", ConstitutionProblem.UnterminatedFence,
            "a closing fence line", "the fence runs to the end of the document"
        },
        {
            "a fence indented into an indented code block", "constitution",
            "```text\nnot a program\n```", "    ```text\n    not a program\n    ```",
            "constitution.md", "LOOP-03", ConstitutionProblem.IndentedFence,
            "a fence indented by at most three spaces", "    ```text"
        },

        // ---- history and the one index
        {
            "a dated change note back in the Constitution's introduction", "constitution",
            "## How to read", "> **VAL-01, owner decision of 2026-12-14, option (c).** One condition decides.\n\n## How to read",
            "constitution.md", null, ConstitutionProblem.DatedChangeNote,
            "dated change notes in constitution-review-log.md", "> **VAL-01, owner decision of 2026-12-14, option (c).** One condition decides."
        },
        {
            "a dated change note back in the index's introduction", "index",
            "- **Markers.**", "> **Q-50 — owner decision, recorded 2026-11-30.** A sequence with one item is that item.\n\n- **Markers.**",
            "constitution-summary.md", null, ConstitutionProblem.DatedChangeNote,
            "dated change notes in constitution-review-log.md", "> **Q-50 — owner decision, recorded 2026-11-30.** A sequence with one item is that item."
        },
        {
            "a second index in the Constitution", "constitution",
            "See the [complete law index](constitution-summary.md).", "| Law | Statement |\n| --- | --- |\n| VAL-01 | Every value has one kind |\n| CR-1 | META is a binder capability |",
            "constitution.md", null, ConstitutionProblem.SecondIndex,
            "the one linked index in constitution-summary.md and a short navigation link here", "2 index-shaped line(s), the first: | VAL-01 | Every value has one kind |"
        },
        {
            "a second index pasted at the end of the last law", "constitution",
            "(Decimal128 tier).*\n\n- Rule.", "(Decimal128 tier).*\n\n- Rule.\n\n| Law | Statement |\n| --- | --- |\n| CR-1 | META |\n| CR-2 | Capture |",
            "constitution.md", null, ConstitutionProblem.SecondIndex,
            "the one linked index in constitution-summary.md and a short navigation link here", "2 index-shaped line(s), the first: | CR-1 | META |"
        },

        // ---- links
        {
            "a link to a law anchor that does not exist", "constitution",
            "A delegation to [CR-1](#law-cr-1).", "A delegation to [the first law](#law-cr-9).",
            "constitution.md", "CR-2", ConstitutionProblem.BrokenFragment,
            "an anchor or heading of this document", "#law-cr-9"
        },
        {
            "a law link whose text names another law", "constitution",
            "See [CR-1](#law-cr-1).", "See [CR-1](#law-cr-2).",
            "constitution.md", "VAL-01", ConstitutionProblem.LinkTextNamesAnotherLaw,
            "law-cr-1", "law-cr-2"
        },
        {
            "a law link to a real heading outside the laws", "constitution",
            "See [CR-1](#law-cr-1).", "See [CR-1](#how-to-read).",
            "constitution.md", "VAL-01", ConstitutionProblem.LinkTextNamesAnotherLaw,
            "law-cr-1", "how-to-read"
        },
        {
            "a link to a file that does not exist", "constitution",
            "(review-log.md#history-moved-2026-12-15)", "(reviews.md#history-moved-2026-12-15)",
            "constitution.md", null, ConstitutionProblem.MissingLinkTarget,
            "an existing file or directory, by a path relative to the document", "reviews.md"
        },
        {
            "a fragment that no anchor or heading of its file answers", "constitution",
            "(review-log.md#history-moved-2026-12-15)", "(review-log.md#history-moved-2026-12-16)",
            "constitution.md", null, ConstitutionProblem.BrokenFragment,
            "an anchor or heading of review-log.md", "#history-moved-2026-12-16"
        },
        {
            "an index link to a heading that was renamed", "index",
            "(constitution.md#how-to-read)", "(constitution.md#how-to-reed)",
            "constitution-summary.md", null, ConstitutionProblem.BrokenFragment,
            "an anchor or heading of constitution.md", "#how-to-reed"
        },
        {
            "a link with nothing to lead to", "constitution",
            "A delegation to [CR-1](#law-cr-1).", "A delegation to [CR-1](#).",
            "constitution.md", "CR-2", ConstitutionProblem.EmptyLink,
            "a path or a fragment", "#"
        },
        {
            "a reference-style link definition", "constitution",
            "Family prose.", "Family prose.\n\n[log]: review-log.md",
            "constitution.md", null, ConstitutionProblem.ReferenceLinkDefinition,
            "an inline link", "[log]: review-log.md"
        },
    };

    [Fact]
    public void Findings_ComeInStableOrder_WithFileLineLawExpectedAndActual()
    {
        // Two independent mistakes, given in the opposite order to the one they are reported in.
        var index = Change(ValidIndex, "META is a binder capability", "META is a binder");
        var constitution = Change(ValidConstitution, "⇒ `S[1, 2]`\n", string.Empty);

        var findings = CheckFixture(constitution, index).Select(static finding => finding.ToString());

        var closingFence = LineNumber(constitution, static line => line == "```");
        var entry = LineNumber(index, static line => line.StartsWith("- **[CR-1]", StringComparison.Ordinal));
        Assert.Equal(
            [
                $"constitution.md:{closingFence}: VAL-01: program has no outcome; expected ⇒ and the outcome on the line after the closing fence; actual a blank line",
                $"constitution-summary.md:{entry}: CR-1: index title differs from the law heading; expected META is a binder capability; actual META is a binder",
            ],
            findings);
    }

    [Fact]
    public void AnExceptionThatNoLongerApplies_IsReported()
    {
        // LOOP-04 becomes an active law again, and nothing in the fixture is named OP-14.
        var constitution = Change(
            ValidConstitution,
            "### LOOP-04 — (retired: merged into LOOP-03)\n",
            "### LOOP-04 — The former law, restored\n\n- Rule.\n");
        var index = Change(ValidIndex, "(retired: merged into LOOP-03) *(C#-only)*", "The former law, restored");
        var exceptions = new ConstitutionMarkerExceptions(
            FixtureExceptions.RetiredIndexMarkers,
            new Dictionary<string, ConstitutionPartialScope>(FixtureExceptions.PartialScopes, StringComparer.Ordinal)
            {
                ["OP-14"] = new ConstitutionPartialScope("C#-only", null),
            });

        var findings = ConstitutionConsistency.Analyze(constitution, index, exceptions, FixtureFiles(constitution, index)).Findings;

        Assert.Equal(
            [
                (ConstitutionProblem.StaleMarkerException, "OP-14", "an active law for the partial scope", "no such law"),
                (ConstitutionProblem.StaleMarkerException, "LOOP-04", "a retired law for the index-only marker", "an active law"),
            ],
            findings.Select(static finding => (finding.Problem, finding.LawId ?? string.Empty, finding.Expected, finding.Actual)));
    }

    [Fact]
    public void DocumentsWithNothingToRead_AreReported_NotPassed()
    {
        // A fence that is never closed swallows every law after it. The inventories say so instead of passing, and
        // each reader reports its own document whatever the other one found.
        var findings = ConstitutionConsistency.Analyze("# Title\n\n```katlang\n## VAL — Values\n", "# Index\n", FixtureExceptions, static _ => null).Findings;

        var problems = findings.Select(static finding => (finding.File, finding.Problem, finding.Expected)).ToList();
        Assert.Contains(("constitution.md", ConstitutionProblem.UnterminatedFence, "a closing fence line"), problems);
        Assert.Contains(("constitution.md", ConstitutionProblem.EmptyInventory, "at least one family heading"), problems);
        Assert.Contains(("constitution.md", ConstitutionProblem.EmptyInventory, "at least one law"), problems);
        Assert.Contains(("constitution.md", ConstitutionProblem.EmptyInventory, "at least one fenced katlang program"), problems);
        Assert.Contains(("constitution.md", ConstitutionProblem.EmptyInventory, "at least one relative link"), problems);
        Assert.Contains(("constitution-summary.md", ConstitutionProblem.EmptyInventory, "at least one index entry"), problems);
    }

    /// <summary>
    /// The stated limits of fragment coverage. A fragment on a file that is not Markdown is not interpreted, so the
    /// link passes while the file exists; the file itself is still required.
    /// </summary>
    [Fact]
    public void AFragmentOnAFileThatIsNotMarkdown_IsNotInterpreted_ButTheFileMustExist()
    {
        var existing = Change(ValidConstitution, "Family prose.", "Family prose with [a probe](evidence/Probe.lean#L10) and [a folder](evidence/).");
        AssertNoFindings(CheckFixture(existing, ValidIndex), "A link to an existing file that is not Markdown is reported");

        var missing = Change(ValidConstitution, "Family prose.", "Family prose with [a probe](evidence/Missing.lean#L10).");
        var finding = Assert.Single(CheckFixture(missing, ValidIndex));
        Assert.Equal(ConstitutionProblem.MissingLinkTarget, finding.Problem);
        Assert.Equal("evidence/Missing.lean", finding.Actual);
    }

    [Theory]
    [InlineData("How to read", "how-to-read")]
    [InlineData("NEED-04 — Ordered pattern inspection and shared clause supply", "need-04--ordered-pattern-inspection-and-shared-clause-supply")]
    [InlineData("The `open` declaration", "the-open-declaration")]
    [InlineData("Plain/counted ownership", "plaincounted-ownership")]
    [InlineData("E-18.12 The static exposure model (F1)", "e-1812-the-static-exposure-model-f1")]
    [InlineData("Passive root-property observations (IV-1/IV-2, 2026-10-21)", "passive-root-property-observations-iv-1iv-2-2026-10-21")]
    [InlineData("See [the ledger](ledger.md) first", "see-the-ledger-first")]
    public void HeadingSlug_FollowsTheRendererOnTheHeadingFormsTheseDocumentsLinkTo(string heading, string slug)
        => Assert.Equal(slug, ConstitutionConsistency.HeadingSlug(heading));

    [Fact]
    public void GuideAndIncomingLinks_ResolveAnchorsAndHeadingsAndReportBrokenTargetsOutsideCode()
    {
        const string guide = """
            [Law](constitution.md#law-val-01) and [overview](constitution.md#how-to-read)
            [Missing](missing.md)
            """;
        var notes = MarkdownLines.Read("docs/design/notes.md", """
            [Law](../constitution/constitution.md#law-val-01) and [overview](../constitution/constitution.md#how-to-read)
            `[Inline](constitution.md#wrong)`
            ```
            [Fenced](constitution.md#wrong)
            ```
            [Broken](../constitution/constitution.md#law-val-99)
            [Wrong path](constitution.md#law-val-01)
            """);

        var analysis = ConstitutionConsistency.Analyze(ValidConstitution, ValidIndex, FixtureExceptions,
            FixtureFiles(ValidConstitution, ValidIndex), guide, [notes]);
        Assert.Equal(
            [
                (notes.File, 6, ConstitutionProblem.BrokenFragment, "../constitution/constitution.md#law-val-99"),
                (notes.File, 7, ConstitutionProblem.MissingLinkTarget, "constitution.md"),
                (ConstitutionConsistency.GuideFile, 2, ConstitutionProblem.MissingLinkTarget, "missing.md"),
            ],
            analysis.Findings.Select(static finding => (finding.File, finding.Line, finding.Problem, finding.Actual)));
    }

    [Fact]
    public void ARepeatedHeading_AnswersToNumberedFragments_AndAnExplicitAnchorToItsId()
    {
        var text = MarkdownLines.Read("notes.md", "## Notes\n\n<a name=\"pinned\"></a>\n\n## Notes\n\n```\n## Hidden\n```\n\n| <a id=\"kl-02\"></a>KL-02 | row |\n");

        Assert.Equal(["kl-02", "notes", "notes-1", "pinned"], ConstitutionConsistency.Fragments(text).Order(StringComparer.Ordinal));
    }

    // ---- the wording guard of VAL-08, beside the structural analysis

    /// <summary>The two laws the wording guard reads, in the qualified form the Constitution adopted.</summary>
    private const string ArityWording =
        "## VAL — Values\n\n"
        + "<a id=\"law-val-08\"></a>\n\n"
        + "### VAL-08 — Element count, supplied items and emitted count are distinct measures\n\n"
        + "- Argument arity is checked against supplied items. \"Arity\" is metalanguage only.\n\n"
        + "**Qualifications**\n"
        + "- `ArityMismatch` reports a cardinality failure or, in an ordinary binder, unequal counted values for a repeated name (NEED-04).\n\n"
        + "## NEED — Call by need\n\n"
        + "<a id=\"law-need-04\"></a>\n\n"
        + "### NEED-04 — Ordered pattern inspection and shared clause supply\n\n"
        + "- Counted-value inequality is ordinary binding `BadArity`, public `ArityMismatch`.\n";

    private const string QualifiedArityRule =
        "- `ArityMismatch` reports a cardinality failure or, in an ordinary binder, unequal counted values for a repeated name (NEED-04).";

    private const string SupersededArityRule =
        "- Public error kinds use \"arity\" for supply and emitted-slot cardinality only (RUN-07). An element of the wrong kind is `TypeMismatch`.";

    private const string Need04ReferenceExpected = "NEED-04, or a link to #law-need-04, in the rule or qualifications of VAL-08";

    [Fact]
    public void TheQualifiedArityRule_IsAccepted()
        => AssertNoFindings(CheckArityWording(ArityWording), "The qualified rule of VAL-08 is reported");

    /// <summary>
    /// The guard belongs to no structural category. The valid fixture holds neither VAL-08 nor NEED-04 and has no
    /// structural finding; the guard, asked on its own, reports both laws as missing instead of passing.
    /// </summary>
    [Fact]
    public void AStructurallyValidFixture_NeedsNeitherLawOfTheWordingGuard()
    {
        var analysis = AnalyzeFixture(ValidConstitution, ValidIndex);

        AssertNoFindings(analysis.Findings, "The structural analysis asked for a law of the wording guard");
        Assert.Equal(
            [
                (ConstitutionProblem.WordingCheckLawMissing, "VAL-08", "none"),
                (ConstitutionProblem.WordingCheckLawMissing, "NEED-04", "none"),
            ],
            ConstitutionConsistency.CheckRepeatedNameArityWording(analysis.Constitution)
                .Select(static finding => (finding.Problem, finding.LawId ?? string.Empty, finding.Actual)));
    }

    [Fact]
    public void TheSupersededArityRule_IsReportedInVal08()
    {
        var findings = CheckArityWording(Change(ArityWording, QualifiedArityRule, SupersededArityRule));

        // The superseded rule also took the reference to NEED-04 with it: two findings, the reference first.
        Assert.Equal(
            [
                (ConstitutionProblem.Val08WithoutNeed04Reference, "VAL-08", "none"),
                (ConstitutionProblem.ArityWithoutRepeatedNameCase, "VAL-08", SupersededArityRule),
            ],
            findings.Select(static finding => (finding.Problem, finding.LawId ?? string.Empty, finding.Actual)));
    }

    [Fact]
    public void ACardinalityReadingThatNamesRepeatedNamesInOtherWords_IsAccepted()
    {
        var reworded = Change(
            ArityWording,
            QualifiedArityRule,
            "- `ArityMismatch` is a cardinality failure, and also the verdict on a repeated name whose values differ.\n- NEED-04 owns that second case of `ArityMismatch`.");

        AssertNoFindings(CheckArityWording(reworded), "A reworded qualified rule is reported");
    }

    /// <summary>The word "disagreement" can replace "unequal" and "inequality" in the two laws.</summary>
    [Fact]
    public void TheSameStatementInOtherWords_IsAccepted()
    {
        var reworded = Change(
            ArityWording,
            QualifiedArityRule,
            "- `ArityMismatch` reports a cardinality failure or, in an ordinary binder, a disagreement between the counted values of a repeated name (NEED-04).");
        reworded = Change(
            reworded,
            "- Counted-value inequality is ordinary binding `BadArity`, public `ArityMismatch`.",
            "- A disagreement between counted values is ordinary binding `BadArity`, public `ArityMismatch`.");

        AssertNoFindings(CheckArityWording(reworded), "An equivalent sentence in other words is reported");
    }

    /// <summary>
    /// VAL-08 refers to NEED-04 explicitly: by the plain identifier, as the Constitution writes it, or by a link to
    /// the law's anchor, whatever the text of the link and however the clause is wrapped.
    /// </summary>
    [Theory]
    [InlineData(" (NEED-04)")]
    [InlineData(" ([NEED-04](#law-need-04))")]
    [InlineData(" ([ordered pattern inspection](#law-need-04))")]
    [InlineData(" ([ordered pattern\n  inspection](#law-need-04))")]
    [InlineData(" ([the repeated-name law](constitution.md#law-need-04))")]
    [InlineData(" ([the repeated-name law](./constitution.md#law-need-04))")]
    [InlineData(", as\n  NEED-04 defines it")]
    public void AReferenceToNeed04_ByIdentifierOrByLawLink_IsAccepted(string reference)
    {
        var referenced = Change(ArityWording, " (NEED-04).", reference + ".");

        AssertNoFindings(CheckArityWording(referenced), "A reference to NEED-04 was not read");
    }

    /// <summary>
    /// The focused failure for the lost reference: one finding, at the heading of VAL-08. Another law, a longer
    /// identifier, a link to another anchor and a mention inside code are no reference to NEED-04.
    /// </summary>
    [Theory]
    [InlineData("")]
    [InlineData(" (NEED-05)")]
    [InlineData(" (NEED-041)")]
    [InlineData(" ([NEED-05](#law-need-05))")]
    [InlineData(" ([NEED-04](#law-need-05))")]
    [InlineData(" ([archive](archive/NEED-04.md))")]
    [InlineData(" (`NEED-04`)")]
    [InlineData("\n⇒ NEED-04")]
    public void WhenVal08LosesItsReferenceToNeed04_ThatAloneIsReported(string inPlaceOfTheReference)
    {
        var lost = Change(ArityWording, " (NEED-04).", inPlaceOfTheReference + ".");

        var finding = Assert.Single(CheckArityWording(lost));
        Assert.Equal(
            (ConstitutionProblem.Val08WithoutNeed04Reference, "VAL-08", Need04ReferenceExpected, "none"),
            (finding.Problem, finding.LawId ?? string.Empty, finding.Expected, finding.Actual));
        Assert.Equal(LineNumber(lost, static line => line.StartsWith("### VAL-08", StringComparison.Ordinal)), finding.Line);
    }

    /// <summary>
    /// NEED-04 must go on naming the public error identifier. Another error kind in its place is reported, and so
    /// is a longer identifier that merely ends with it, in code or in prose.
    /// </summary>
    [Theory]
    [InlineData("public `TypeMismatch`")]
    [InlineData("public `BranchOutputArityMismatch`")]
    [InlineData("public BranchOutputArityMismatch")]
    [InlineData("public [TypeMismatch](errors/ArityMismatch.md)")]
    [InlineData("public `TypeMismatch`\n⇒ `ArityMismatch`")]
    public void WhenNeed04NoLongerNamesArityMismatch_ThatAloneIsReported(string inPlaceOfTheIdentifier)
    {
        var findings = CheckArityWording(Change(ArityWording, "public `ArityMismatch`", inPlaceOfTheIdentifier));

        var finding = Assert.Single(findings);
        Assert.Equal(
            (ConstitutionProblem.Need04WithoutArityMismatch, "NEED-04", "the public error identifier ArityMismatch in the rule or qualifications of NEED-04"),
            (finding.Problem, finding.LawId ?? string.Empty, finding.Expected));
        Assert.Equal(LineNumber(ArityWording, static line => line.StartsWith("### NEED-04", StringComparison.Ordinal)), finding.Line);
    }

    /// <summary>
    /// Both laws are read up to <c>**Examples**</c>. A reference and an identifier that survive only in an example
    /// are not what the guard looks for.
    /// </summary>
    [Fact]
    public void AReferenceOrAnIdentifierThatSurvivesOnlyInAnExample_IsNotRead()
    {
        var moved = Change(ArityWording, " (NEED-04).\n", ".\n\n**Examples**\n\nSee NEED-04 for `P(x, x) = x`.\n");
        moved = Change(
            moved,
            "ordinary binding `BadArity`, public `ArityMismatch`.\n",
            "ordinary binding `BadArity`.\n\n**Examples**\n\n`P(7, 8)` is `ArityMismatch`.\n");

        Assert.Equal(
            [
                (ConstitutionProblem.Val08WithoutNeed04Reference, "VAL-08"),
                (ConstitutionProblem.Need04WithoutArityMismatch, "NEED-04"),
            ],
            CheckArityWording(moved).Select(static finding => (finding.Problem, finding.LawId ?? string.Empty)));
    }

    [Fact]
    public void WhenALawOfTheWordingCheckIsRetired_TheCheckFails_InsteadOfSkipping()
    {
        var retired = Change(
            ArityWording,
            "### NEED-04 — Ordered pattern inspection and shared clause supply\n\n- Counted-value inequality is ordinary binding `BadArity`, public `ArityMismatch`.\n",
            "### NEED-04 — (retired: merged into VAL-08)\n");

        var finding = Assert.Single(CheckArityWording(retired));
        Assert.Equal(ConstitutionProblem.WordingCheckLawMissing, finding.Problem);
        Assert.Equal("NEED-04", finding.LawId);
    }

    [Theory]
    [InlineData("- Public error kinds use \"arity\" for supply and emitted-slot cardinality only (RUN-07).", true)]
    [InlineData("- Public error kinds use “arity” for supply and emitted-slot cardinality only.", true)]
    [InlineData("- `ArityMismatch` reports cardinality only.", true)]
    [InlineData("- `ArityMismatch` reports a cardinality failure (RUN-07 (f)) or, in an ordinary binder, unequal counted values for a repeated name (NEED-04).", false)]
    [InlineData("- Argument arity is checked against (b), never against (a) (CALL). \"Arity\" is metalanguage only: KatLang has no `arity` construct.", false)]
    [InlineData("- `count` needs the view's cardinality only: it reads no position of a list whose cardinality is known.", false)]
    [InlineData("- Public error kinds use \"arity\" for supply and\n  emitted-slot cardinality only.", true)]
    [InlineData("- `'Public error kinds use \"arity\" for supply and emitted-slot cardinality only.'`", false)]
    public void OnlyTheObsoleteArityClaimInVal08Prose_IsReported(string line, bool stale)
    {
        var changed = Change(ArityWording, QualifiedArityRule,
            QualifiedArityRule + "\n" + line + "\n\n```katlang\n" + line + "\n```\n");

        var findings = CheckArityWording(changed);
        if (!stale)
        {
            AssertNoFindings(findings, "Valid wording or an illustration was reported");
            return;
        }

        var finding = Assert.Single(findings);
        Assert.Equal(ConstitutionProblem.ArityWithoutRepeatedNameCase, finding.Problem);
        Assert.Equal("VAL-08", finding.LawId);
        Assert.Equal(LineNumber(changed, candidate => candidate == line.Split('\n')[0]), finding.Line);
    }

    /// <summary>
    /// The obsolete claim is looked for in the rule and qualifications of VAL-08 alone: not in the outcome of a
    /// program there, not below <c>**Examples**</c>, and not in another law.
    /// </summary>
    [Fact]
    public void TheObsoleteArityClaim_InAnOutcomeAnExampleOrAnotherLaw_IsNotReported()
    {
        const string claim = "`ArityMismatch` reports cardinality only.";
        var elsewhere = Change(
            ArityWording,
            QualifiedArityRule + "\n",
            QualifiedArityRule + "\n\n```katlang\nP(x, x) = x\nP(7, 8)\n```\n⇒ " + claim + "\n\n**Examples**\n\n" + claim + "\n");
        elsewhere = Change(elsewhere, "public `ArityMismatch`.\n", "public `ArityMismatch`.\n- " + claim + "\n");

        AssertNoFindings(CheckArityWording(elsewhere), "The obsolete claim was read outside the rule and qualifications of VAL-08");
    }

    [Fact]
    public void AQualificationWithoutABullet_ReportsTheClauseLineAfterTheLabel()
    {
        const string firstLine = "`ArityMismatch` reports a";
        var changed = Change(ArityWording, QualifiedArityRule, firstLine + "\n  cardinality failure only.\n" + QualifiedArityRule);

        var finding = Assert.Single(CheckArityWording(changed));
        Assert.Equal(ConstitutionProblem.ArityWithoutRepeatedNameCase, finding.Problem);
        Assert.Equal(LineNumber(changed, static line => line == firstLine), finding.Line);
        Assert.Equal("`ArityMismatch` reports a cardinality failure only.", finding.Actual);
    }

    [Fact]
    public void WrappingTheClausesTheGuardReads_ChangesNothing()
    {
        var wrapped = Change(ArityWording, "ordinary binder, unequal", "ordinary binder,\n  unequal");
        wrapped = Change(wrapped, "public `ArityMismatch`", "public\n  `ArityMismatch`");

        AssertNoFindings(CheckArityWording(wrapped), "A wrapped clause was reported");
    }

    // ------------------------------------------------------------------------------------------------------------
    // Helpers
    // ------------------------------------------------------------------------------------------------------------

    /// <summary>The one structural analysis, on a fixture: its own two texts, the fixture's exceptions and files.</summary>
    private static ConstitutionAnalysis AnalyzeFixture(string constitution, string index)
        => ConstitutionConsistency.Analyze(constitution, index, FixtureExceptions, FixtureFiles(constitution, index));

    private static IReadOnlyList<ConstitutionFinding> CheckFixture(string constitution, string index)
        => AnalyzeFixture(constitution, index).Findings;

    /// <summary>The files a fixture can link to, all in memory.</summary>
    private static ConstitutionLinkResolver FixtureFiles(string constitution, string index)
        => path => path switch
        {
            "constitution.md" => new ConstitutionLinkTarget(constitution),
            "constitution-summary.md" => new ConstitutionLinkTarget(index),
            "review-log.md" => new ConstitutionLinkTarget(ReviewLog),
            "evidence/Probe.lean" or "evidence/" => new ConstitutionLinkTarget(null),
            _ => null,
        };

    private static IReadOnlyList<ConstitutionFinding> CheckArityWording(string constitution)
        => ConstitutionConsistency.InStableOrder(ConstitutionConsistency.CheckRepeatedNameArityWording(
            ConstitutionDocument.Read(ConstitutionConsistency.ConstitutionFile, constitution)));

    /// <summary>Replaces the one occurrence of <paramref name="before"/>, so a fixture edit cannot turn a mistake into no change.</summary>
    private static string Change(string text, string before, string after)
    {
        var first = text.IndexOf(before, StringComparison.Ordinal);
        Assert.True(first >= 0, $"The fixture does not contain:\n{before}");
        Assert.True(
            text.IndexOf(before, first + 1, StringComparison.Ordinal) < 0,
            $"The fixture contains this text more than once:\n{before}");
        return text[..first] + after + text[(first + before.Length)..];
    }

    private static int LineNumber(string text, Func<string, bool> isLine)
    {
        var lines = text.Split('\n');
        var index = Array.FindIndex(lines, line => isLine(line));
        Assert.True(index >= 0, "The fixture has no such line.");
        return index + 1;
    }

    private static void AssertNoFindings(IReadOnlyList<ConstitutionFinding> findings, string summary)
        => Assert.True(findings.Count == 0, $"{summary} ({findings.Count}):\n" + string.Join("\n", findings));
}
