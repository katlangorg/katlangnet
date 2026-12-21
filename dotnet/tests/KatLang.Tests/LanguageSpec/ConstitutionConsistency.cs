using System.Text;
using System.Text.RegularExpressions;

namespace KatLang.Tests.LanguageSpec;

/// <summary>
/// One disagreement found in the KatLang Semantic Constitution or its law index. <see cref="Line"/> is 1-based, and
/// <see cref="LawId"/> is the law the line belongs to, where there is one.
/// </summary>
internal sealed record ConstitutionFinding(string File, int Line, string? LawId, string Problem, string Expected, string Actual)
{
    public override string ToString()
        => $"{File}:{Line}: {(LawId is null ? string.Empty : LawId + ": ")}{Problem}; expected {Expected}; actual {Actual}";
}

/// <summary>The problems <see cref="ConstitutionConsistency"/> reports, named once so a test and a check cannot drift apart.</summary>
internal static class ConstitutionProblem
{
    public const string UnterminatedFence = "fence is never closed";
    public const string FenceInsideFence = "fence opens inside an open fence";
    public const string IndentedFence = "fence is indented too far to be read as a fence";
    public const string EmptyInventory = "nothing was read";
    public const string MalformedFamilyHeading = "level-2 heading is not a family heading";
    public const string MalformedLawHeading = "level-3 heading is not a law heading";
    public const string LawOutsideFamily = "law precedes every family heading";
    public const string EmptyFamily = "family holds no law";
    public const string DuplicateFamily = "family heading is repeated";
    public const string DuplicateLaw = "law identifier is repeated";
    public const string MalformedAnchor = "anchor is not in the law-anchor form";
    public const string DuplicateAnchor = "anchor identifier is repeated";
    public const string MissingAnchor = "law has no anchor above its heading";
    public const string WrongAnchor = "anchor does not match its law";
    public const string OrphanAnchor = "anchor precedes no law heading";
    public const string MalformedRetiredStub = "retired stub is not in the form (retired: reason)";
    public const string RetiredLawHasBody = "retired law keeps text below its stub";
    public const string MergerWithoutSuccessor = "merger names no successor";
    public const string MergerSuccessorMissing = "merger names a successor that is no law";
    public const string MergerCycle = "merger chain returns to its start";
    public const string MalformedNote = "law-level note is not in an accepted form";
    public const string RepeatedNote = "law-level note is repeated";
    public const string NoteOrder = "law-level notes are out of order";
    public const string NoteSharesParagraph = "law-level note is not a paragraph of its own";
    public const string MisplacedNote = "law-level note is not directly under the heading";
    public const string EmptyOpenQuestion = "Open note states no question";
    public const string MalformedOpenId = "Open note does not lead with one plain question identifier";
    public const string ConflictingOpenIds = "Open note leads with more than one question identifier";
    public const string ActiveLawWithoutRule = "active law states no rule";
    public const string MalformedSectionLabel = "section label is not in its exact form";
    public const string RepeatedSection = "section label is repeated";
    public const string SectionOrder = "section is out of order";
    public const string EmptySection = "section is empty";
    public const string MalformedIndexEntry = "line under a family is not an index entry";
    public const string EntryOutsideFamily = "index entry precedes every family heading";
    public const string MalformedMarker = "index marker is malformed";
    public const string RepeatedMarker = "index marker is repeated";
    public const string MarkerOrder = "index markers are out of order";
    public const string MisplacedMarker = "index marker is not after the title";
    public const string DuplicateEntry = "index entry is repeated";
    public const string FamilyMissingFromIndex = "family is missing from the index";
    public const string FamilyNotInConstitution = "index family is no family of the Constitution";
    public const string FamilyHeadingDrift = "index family heading differs from the Constitution";
    public const string FamilyOrder = "index families are not in the Constitution's order";
    public const string LawMissingFromIndex = "law has no index entry";
    public const string EntryWithoutLaw = "index entry names no law";
    public const string FamilyPlacement = "index entry is under another family";
    public const string LawOrder = "index entries are not in the Constitution's order";
    public const string TitleDrift = "index title differs from the law heading";
    public const string WrongIndexTarget = "index link does not lead to the law's own anchor";
    public const string MissingMarker = "index entry lost its marker";
    public const string UnexpectedMarker = "index entry carries a marker its law does not state";
    public const string MarkerMismatch = "index marker differs from the law-level note";
    public const string PartialScopeLost = "partial C#-only scope is no longer stated";
    public const string UnregisteredPartialScope = "partial C#-only scope is not registered";
    public const string StaleMarkerException = "marker exception no longer applies";
    public const string FenceWithoutLanguage = "fence names no language";
    public const string ProgramWithoutOutcome = "program has no outcome";
    public const string EmptyOutcome = "outcome is empty";
    public const string DuplicateOutcome = "program has a second outcome";
    public const string OrphanOutcome = "outcome follows no program";
    public const string DatedChangeNote = "dated change note in the introduction";
    public const string SecondIndex = "Constitution holds a law index of its own";
    public const string ReferenceLinkDefinition = "reference-style link definition is not read";
    public const string EmptyLink = "link has no destination";
    public const string MissingLinkTarget = "link leads to no file";
    public const string BrokenFragment = "link fragment resolves to nothing";
    public const string LinkTextNamesAnotherLaw = "link text names another law than its target";

    // The wording guard of VAL-08 (ConstitutionConsistency.CheckRepeatedNameArityWording). No structural check reports these.
    public const string WordingCheckLawMissing = "law read by the wording check is missing";
    public const string Need04WithoutArityMismatch = "NEED-04 no longer names ArityMismatch in its rule or qualifications";
    public const string ArityWithoutRepeatedNameCase = "VAL-08 reads ArityMismatch as cardinality without the repeated-name case";
    public const string Val08WithoutNeed04Reference = "VAL-08 no longer refers to NEED-04 in its rule or qualifications";
}

internal enum MarkdownLineKind
{
    Prose,
    FenceOpen,
    FenceBody,
    FenceClose,
}

/// <summary>A fenced block by its 0-based line indexes. An unterminated fence closes at the line count.</summary>
internal sealed record MarkdownFence(int OpenIndex, int CloseIndex, string Info, bool Terminated);

/// <summary>
/// A Markdown text as lines that know whether they are prose or part of a fenced block, so that a heading, an anchor
/// or a link written inside a program is never read as one. Line endings are normalized; nothing else is changed.
/// A fence opens and closes with at most three spaces of indentation, as in CommonMark.
/// </summary>
internal sealed class MarkdownLines
{
    private static readonly Regex FenceOpenPattern = new(@"^ {0,3}(?<marks>`{3,}|~{3,})(?<info>.*)$", RegexOptions.CultureInvariant);
    private static readonly Regex IndentedFencePattern = new(@"^(?: {4,}| *\t\s*)(?:`{3,}|~{3,})[^`]*$", RegexOptions.CultureInvariant);

    private readonly string[] _lines;
    private readonly MarkdownLineKind[] _kinds;

    private MarkdownLines(
        string file,
        string[] lines,
        MarkdownLineKind[] kinds,
        IReadOnlyList<MarkdownFence> fences,
        IReadOnlyList<ConstitutionFinding> findings)
    {
        File = file;
        _lines = lines;
        _kinds = kinds;
        Fences = fences;
        Findings = findings;
    }

    public string File { get; }

    public int Count => _lines.Length;

    public string this[int index] => _lines[index];

    public IReadOnlyList<MarkdownFence> Fences { get; }

    /// <summary>Fences this reader could not read: one that never closes, one that opens inside another, one indented too far.</summary>
    public IReadOnlyList<ConstitutionFinding> Findings { get; }

    public MarkdownLineKind Kind(int index) => _kinds[index];

    public bool IsProse(int index) => _kinds[index] == MarkdownLineKind.Prose;

    /// <summary>A blank prose line. A blank line inside a fence is content.</summary>
    public bool IsBlank(int index) => IsProse(index) && string.IsNullOrWhiteSpace(_lines[index]);

    public static MarkdownLines Read(string file, string text)
    {
        var lines = text.ReplaceLineEndings("\n").Split('\n');
        var kinds = new MarkdownLineKind[lines.Length];
        var fences = new List<MarkdownFence>();
        var findings = new List<ConstitutionFinding>();
        var openIndex = -1;
        var openMark = '`';
        var openLength = 0;
        var openInfo = string.Empty;
        for (var index = 0; index < lines.Length; index++)
        {
            var line = lines[index];
            if (openIndex >= 0)
            {
                if (ClosesFence(line, openMark, openLength))
                {
                    kinds[index] = MarkdownLineKind.FenceClose;
                    fences.Add(new MarkdownFence(openIndex, index, openInfo, Terminated: true));
                    openIndex = -1;
                }
                else
                {
                    kinds[index] = MarkdownLineKind.FenceBody;

                    // A line that opens a fence is content while another fence is open, so a lost closing line hides
                    // everything up to the next one. These documents never write a fence inside a fence of its length.
                    var nested = FenceOpenPattern.Match(line);
                    if (nested.Success && nested.Groups["marks"].Value[0] == openMark && nested.Groups["marks"].Length >= openLength)
                    {
                        findings.Add(new ConstitutionFinding(
                            file,
                            index + 1,
                            null,
                            ConstitutionProblem.FenceInsideFence,
                            "a closing fence line before another fence opens",
                            ConstitutionConsistency.Shorten(line)));
                    }
                }

                continue;
            }

            var open = FenceOpenPattern.Match(line);
            if (open.Success)
            {
                var marks = open.Groups["marks"].Value;
                var info = open.Groups["info"].Value;

                // A backtick run followed by another backtick on its line is inline code, not a fence.
                if (marks[0] != '`' || !info.Contains('`'))
                {
                    openIndex = index;
                    openMark = marks[0];
                    openLength = marks.Length;
                    openInfo = info.Trim();
                    kinds[index] = MarkdownLineKind.FenceOpen;
                    continue;
                }
            }

            kinds[index] = MarkdownLineKind.Prose;
            if (IndentedFencePattern.IsMatch(line))
            {
                findings.Add(new ConstitutionFinding(
                    file,
                    index + 1,
                    null,
                    ConstitutionProblem.IndentedFence,
                    "a fence indented by at most three spaces",
                    ConstitutionConsistency.Shorten(line)));
            }
        }

        if (openIndex >= 0)
        {
            fences.Add(new MarkdownFence(openIndex, lines.Length, openInfo, Terminated: false));
            findings.Add(new ConstitutionFinding(
                file,
                openIndex + 1,
                null,
                ConstitutionProblem.UnterminatedFence,
                "a closing fence line",
                "the fence runs to the end of the document"));
        }

        return new MarkdownLines(file, lines, kinds, fences, findings);
    }

    private static bool ClosesFence(string line, char mark, int length)
    {
        var index = 0;
        while (index < line.Length && index < 3 && line[index] == ' ')
            index++;

        var start = index;
        while (index < line.Length && line[index] == mark)
            index++;

        if (index - start < length)
            return false;

        for (; index < line.Length; index++)
        {
            if (line[index] != ' ' && line[index] != '\t')
                return false;
        }

        return true;
    }
}

/// <summary>A family heading, <c>## CODE — Title</c>. <see cref="Heading"/> is the text after <c>## </c>.</summary>
internal sealed class ConstitutionFamily(string code, string heading, int index)
{
    public string Code { get; } = code;

    public string Heading { get; } = heading;

    public int Index { get; } = index;
}

/// <summary>A standalone <c>&lt;a id="…"&gt;&lt;/a&gt;</c> line.</summary>
internal sealed class ConstitutionAnchor(string id, int index)
{
    public string Id { get; } = id;

    public int Index { get; } = index;

    public bool Attached { get; set; }
}

internal enum ConstitutionNoteKind
{
    /// <summary><c>*C#-only by design.*</c>, with or without a reason after a colon.</summary>
    WholeLawCSharpOnly,

    /// <summary><c>*C#-only in …*</c> or <c>*C#-only for …*</c>: the note names the part that has no Lean counterpart.</summary>
    PartialCSharpOnly,

    /// <summary><c>*Open: question*</c>, or <c>*Open: Q-54 — question*</c> for a question that has an identifier.</summary>
    Open,
}

/// <summary>
/// An italic paragraph directly under a law heading. <see cref="Text"/> omits the enclosing asterisks, and
/// <see cref="Index"/> is the note's 0-based line. The two C#-only kinds are scope notes. Scope and Open status are
/// independent, so a law can carry one note of each.
/// <para>
/// <see cref="QuestionId"/> is the identifier an Open note leads with (<c>Q-54</c>, <c>FD-F2</c>). It is
/// <c>null</c> for an unnumbered Open note and for a scope note. <see cref="LeadIsReadable"/> is <c>false</c> when
/// an Open note leads with something that reads like an identifier and is not one plain identifier before a spaced
/// em dash: the reader reports that note, and nothing is derived from it.
/// </para>
/// </summary>
internal sealed record ConstitutionNote(
    ConstitutionNoteKind Kind,
    string Text,
    int Index,
    string? QuestionId = null,
    bool LeadIsReadable = true)
{
    public bool IsScope => Kind != ConstitutionNoteKind.Open;
}

internal sealed record ConstitutionSectionLabel(string Text, int Index);

/// <summary>
/// One <c>### ID — Title</c> heading with the lines that belong to it. The body runs from the line after the heading
/// to the next law's anchor (or heading), the next family heading or the end of the document.
/// </summary>
internal sealed class ConstitutionLaw(string id, string title, int headingIndex, ConstitutionFamily? family)
{
    private static readonly Regex RetiredTitlePattern = new(@"^\(retired\b", RegexOptions.CultureInvariant);

    public string Id { get; } = id;

    /// <summary>The Markdown title as written, markup included.</summary>
    public string Title { get; } = title;

    public int HeadingIndex { get; } = headingIndex;

    public ConstitutionFamily? Family { get; } = family;

    public bool IsRetired { get; } = RetiredTitlePattern.IsMatch(title);

    public ConstitutionAnchor? Anchor { get; set; }

    /// <summary>The attached anchor's line, or the heading's.</summary>
    public int StartIndex { get; set; } = headingIndex;

    public int BodyStart => HeadingIndex + 1;

    /// <summary>Exclusive.</summary>
    public int BodyEnd { get; set; }

    /// <summary>The law's C#-only note (the first, when the law wrongly repeats it), or <c>null</c>.</summary>
    public ConstitutionNote? ScopeNote { get; set; }

    /// <summary>The law's Open note (the first, when the law wrongly repeats it), or <c>null</c>.</summary>
    public ConstitutionNote? OpenNote { get; set; }

    /// <summary>The first line after the law-level notes.</summary>
    public int RuleStart { get; set; }

    /// <summary>The <c>**Qualifications**</c>, <c>**Examples**</c> and <c>**Related laws**</c> labels, in document order.</summary>
    public List<ConstitutionSectionLabel> Labels { get; } = [];

    public string AnchorId => "law-" + Id.ToLowerInvariant();
}

/// <summary>
/// The Constitution as families and laws, read by context: headings, anchors, notes and section labels count only on
/// prose lines. <see cref="Findings"/> holds what is wrong with the document on its own (its fences, headings,
/// anchors, stubs, notes, sections and mergers); the comparisons with the index are in
/// <see cref="ConstitutionConsistency"/>.
/// </summary>
internal sealed class ConstitutionDocument
{
    private const string Id = ConstitutionConsistency.LawIdPattern;

    private static readonly Regex FamilyHeadingPattern = new(@"^## (?<code>[A-Z]+) — \S.*$", RegexOptions.CultureInvariant);
    private static readonly Regex LawHeadingPattern = new($@"^### (?<id>{Id}) — (?<title>\S.*)$", RegexOptions.CultureInvariant);
    private static readonly Regex AnchorLinePattern = new(@"^<a id=""(?<id>[^""]*)""></a>$", RegexOptions.CultureInvariant);
    private static readonly Regex AnyAnchorPattern = new(@"<a\s[^>]*\b(?:id|name)\s*=", RegexOptions.CultureInvariant);
    private static readonly Regex RetiredStubPattern = new(@"^\(retired: \S.*\)$", RegexOptions.CultureInvariant);
    private static readonly Regex MergerPattern = new(@"\bmerged into\b(?<successors>.*)$", RegexOptions.CultureInvariant);
    private static readonly Regex LawIdReference = new($@"\b{Id}\b", RegexOptions.CultureInvariant);
    private static readonly Regex NoteStartPattern = new(@"^\*(?:C#-only|Open)\b", RegexOptions.CultureInvariant);
    private static readonly Regex MisplacedNotePattern = new(@"(?<!\*)\*(?:C#-only\b|Open:|\((?:C#-only|Open)\b)", RegexOptions.CultureInvariant);
    private static readonly Regex WholeLawNotePattern = new(@"^C#-only by design(?:\.|: \S.*)$", RegexOptions.CultureInvariant);
    private static readonly Regex PartialNotePattern = new(@"^C#-only (?:in|for) \S.*$", RegexOptions.CultureInvariant);
    private static readonly Regex OpenNotePattern = new(@"^Open:(?: (?<body>.*))?$", RegexOptions.CultureInvariant);

    // The one position that gives a law its question identifier: one plain identifier, a spaced em dash, the question.
    private const string QuestionId = ConstitutionConsistency.OpenQuestionIdPattern;

    private static readonly Regex IdentifiedOpenPattern = new($@"^(?<id>{QuestionId}) — (?<question>\S.*)$", RegexOptions.CultureInvariant);
    private static readonly Regex SecondLeadingIdPattern = new($@"^(?<id>{QuestionId}) — ", RegexOptions.CultureInvariant);
    private static readonly Regex IdWithoutQuestionPattern = new($@"^(?<id>{QuestionId})[\s\p{{P}}]*$", RegexOptions.CultureInvariant);
    private static readonly Regex SeveralLeadingIdsPattern = new(
        $@"^[(\[]*(?<first>{QuestionId})\s*(?:,|/|&|\+|\band\b|\bor\b)\s*(?<second>{QuestionId})\b",
        RegexOptions.CultureInvariant);

    // Reserve the prefixes even when the digits are missing or mistyped. A citation in parentheses, a link
    // or code can begin ordinary prose, but cannot take the identifier's place before the separator.
    private const string QuestionCitation = $@"(?:\({QuestionId}\)|\[{QuestionId}\](?:\([^)]*\))?|`+{QuestionId}`+|""{QuestionId}""|'{QuestionId}')";

    private static readonly Regex QuestionLikeLeadPattern = new(
        @"^(?:Q|FD)(?:[-\u2010-\u2015]| ?[A-Za-z]?[- ]?[0-9])",
        RegexOptions.CultureInvariant | RegexOptions.IgnoreCase);
    private static readonly Regex OtherIdentifierLeadPattern = new(
        $@"^(?:{QuestionCitation}|[A-Z]+-[A-Za-z]*[0-9][A-Za-z0-9.-]*) — ",
        RegexOptions.CultureInvariant);
    private static readonly Regex QuestionCitationOnlyPattern = new(
        $@"^{QuestionCitation}[\s\p{{P}}]*$",
        RegexOptions.CultureInvariant);
    private static readonly Regex StandaloneBoldPattern = new(@"^\*\*(?<text>[^*]+)\*\*$", RegexOptions.CultureInvariant);
    private static readonly Regex NearSectionLabelPattern = new(
        @"^(?:qualifications?|examples?|related(?: laws?)?)$",
        RegexOptions.CultureInvariant | RegexOptions.IgnoreCase);

    private static readonly IReadOnlyDictionary<string, int> SectionRank = new Dictionary<string, int>(StringComparer.Ordinal)
    {
        ["**Qualifications**"] = 0,
        ["**Examples**"] = 1,
        ["**Related laws**"] = 2,
    };

    private readonly ConstitutionLaw?[] _lawAtLine;

    private ConstitutionDocument(
        MarkdownLines text,
        List<ConstitutionFamily> families,
        List<ConstitutionLaw> laws,
        List<ConstitutionAnchor> anchors,
        List<ConstitutionFinding> findings)
    {
        Text = text;
        Families = families;
        Laws = laws;
        Anchors = anchors;
        Findings = findings;
        LawsById = ConstitutionConsistency.FirstBy(laws, static law => law.Id);
        _lawAtLine = new ConstitutionLaw?[text.Count];
        foreach (var law in laws)
        {
            for (var index = law.StartIndex; index < law.BodyEnd; index++)
                _lawAtLine[index] ??= law;
        }
    }

    public MarkdownLines Text { get; }

    public IReadOnlyList<ConstitutionFamily> Families { get; }

    /// <summary>Every law heading in document order, a repeated identifier included.</summary>
    public IReadOnlyList<ConstitutionLaw> Laws { get; }

    /// <summary>The first heading of each identifier.</summary>
    public IReadOnlyDictionary<string, ConstitutionLaw> LawsById { get; }

    public IReadOnlyList<ConstitutionAnchor> Anchors { get; }

    public IReadOnlyList<ConstitutionFinding> Findings { get; }

    /// <summary>The line of the first family heading, or the line count when there is none.</summary>
    public int IntroductionEnd => Families.Count > 0 ? Families[0].Index : Text.Count;

    /// <summary>The first heading of each identifier, in document order.</summary>
    public IEnumerable<ConstitutionLaw> DistinctLaws => Laws.Where(law => ReferenceEquals(LawsById[law.Id], law));

    public ConstitutionLaw? LawAt(int index) => _lawAtLine[index];

    public static ConstitutionDocument Read(string file, string text)
    {
        var lines = MarkdownLines.Read(file, text);
        var findings = new List<ConstitutionFinding>();
        var families = new List<ConstitutionFamily>();
        var laws = new List<ConstitutionLaw>();
        var anchors = new List<ConstitutionAnchor>();

        void Report(int index, string? lawId, string problem, string expected, string actual)
            => findings.Add(new ConstitutionFinding(file, index + 1, lawId, problem, expected, actual));

        for (var index = 0; index < lines.Count; index++)
        {
            if (!lines.IsProse(index))
                continue;

            var line = lines[index].TrimEnd();
            if (line.StartsWith("## ", StringComparison.Ordinal))
            {
                var family = FamilyHeadingPattern.Match(line);
                if (family.Success)
                    families.Add(new ConstitutionFamily(family.Groups["code"].Value, line[3..], index));
                else if (families.Count > 0)
                    Report(index, null, ConstitutionProblem.MalformedFamilyHeading, "## CODE — Title", line);
            }
            else if (line.StartsWith("### ", StringComparison.Ordinal))
            {
                var heading = LawHeadingPattern.Match(line);
                if (heading.Success)
                {
                    var id = heading.Groups["id"].Value;
                    if (families.Count == 0)
                        Report(index, id, ConstitutionProblem.LawOutsideFamily, "a family heading above the law", "no family heading yet");

                    laws.Add(new ConstitutionLaw(id, heading.Groups["title"].Value, index, families.Count > 0 ? families[^1] : null));
                }
                else if (families.Count > 0)
                {
                    Report(index, ConstitutionConsistency.LeadingLawId(line), ConstitutionProblem.MalformedLawHeading, "### ID — Title", line);
                }
            }

            var anchor = AnchorLinePattern.Match(line);
            if (anchor.Success)
            {
                anchors.Add(new ConstitutionAnchor(anchor.Groups["id"].Value, index));
            }
            else if (AnyAnchorPattern.IsMatch(ConstitutionConsistency.MaskCodeSpans(line)))
            {
                Report(
                    index,
                    null,
                    ConstitutionProblem.MalformedAnchor,
                    "<a id=\"law-…\"></a> alone on its line",
                    ConstitutionConsistency.Shorten(line));
            }
        }

        // An anchor belongs to the law heading it precedes with only blank lines between them.
        var anchorAt = new Dictionary<int, ConstitutionAnchor>();
        foreach (var anchor in anchors)
            anchorAt[anchor.Index] = anchor;

        foreach (var law in laws)
        {
            var above = law.HeadingIndex - 1;
            while (above >= 0 && lines.IsBlank(above))
                above--;

            if (above >= 0 && anchorAt.TryGetValue(above, out var attached))
            {
                law.Anchor = attached;
                attached.Attached = true;
                law.StartIndex = above;
            }
        }

        var boundaries = laws.Select(static law => law.StartIndex)
            .Concat(families.Select(static family => family.Index))
            .Append(lines.Count)
            .OrderBy(static boundary => boundary)
            .ToArray();
        foreach (var law in laws)
            law.BodyEnd = boundaries.First(boundary => boundary > law.HeadingIndex);

        // Inventories: a parsing mistake must not silently leave nothing to check.
        if (families.Count == 0)
            Report(0, null, ConstitutionProblem.EmptyInventory, "at least one family heading", "none");
        if (laws.Count == 0)
            Report(0, null, ConstitutionProblem.EmptyInventory, "at least one law", "none");

        foreach (var family in families)
        {
            if (!laws.Any(law => ReferenceEquals(law.Family, family)))
                Report(family.Index, null, ConstitutionProblem.EmptyFamily, "at least one law under the family", family.Heading);
        }

        // Duplicates are reported before anything is looked up by identifier.
        var firstLaw = new Dictionary<string, ConstitutionLaw>(StringComparer.Ordinal);
        foreach (var law in laws)
        {
            if (!firstLaw.TryAdd(law.Id, law))
                Report(law.HeadingIndex, law.Id, ConstitutionProblem.DuplicateLaw, "one heading per identifier", "a second heading");
        }

        var familyCodes = new HashSet<string>(StringComparer.Ordinal);
        foreach (var family in families)
        {
            if (!familyCodes.Add(family.Code))
                Report(family.Index, null, ConstitutionProblem.DuplicateFamily, "one heading per family", family.Heading);
        }

        var anchorIds = new HashSet<string>(StringComparer.Ordinal);
        foreach (var anchor in anchors)
        {
            if (!anchorIds.Add(anchor.Id))
                Report(anchor.Index, null, ConstitutionProblem.DuplicateAnchor, "one anchor per identifier", anchor.Id);
        }

        foreach (var law in laws)
        {
            if (law.Anchor is null)
                Report(law.HeadingIndex, law.Id, ConstitutionProblem.MissingAnchor, $"<a id=\"{law.AnchorId}\"></a> above the heading", "no anchor line");
            else if (law.Anchor.Id != law.AnchorId)
                Report(law.Anchor.Index, law.Id, ConstitutionProblem.WrongAnchor, law.AnchorId, law.Anchor.Id);
        }

        foreach (var anchor in anchors)
        {
            if (!anchor.Attached)
                Report(anchor.Index, null, ConstitutionProblem.OrphanAnchor, "a law heading directly below the anchor", anchor.Id);
        }

        var mergers = new Dictionary<string, List<string>>(StringComparer.Ordinal);
        foreach (var law in laws)
        {
            if (law.IsRetired)
                ReadRetiredLaw(lines, law, mergers, Report);
            else
                ReadActiveLaw(lines, law, Report);
        }

        foreach (var law in laws)
        {
            if (!mergers.TryGetValue(law.Id, out var successors) || !ReferenceEquals(firstLaw[law.Id], law))
                continue;

            foreach (var successor in successors)
            {
                if (!firstLaw.ContainsKey(successor))
                    Report(law.HeadingIndex, law.Id, ConstitutionProblem.MergerSuccessorMissing, $"a law {successor} in the Constitution", "none");
            }

            var path = new List<string> { law.Id };
            if (ReturnsTo(law.Id, law.Id, mergers, path, new HashSet<string>(StringComparer.Ordinal) { law.Id }))
                Report(law.HeadingIndex, law.Id, ConstitutionProblem.MergerCycle, "a merger chain that ends", string.Join(" → ", path));
        }

        var document = new ConstitutionDocument(lines, families, laws, anchors, findings);
        foreach (var finding in lines.Findings)
            findings.Add(finding with { LawId = document.LawAt(finding.Line - 1)?.Id });

        return document;
    }

    private static void ReadRetiredLaw(
        MarkdownLines lines,
        ConstitutionLaw law,
        Dictionary<string, List<string>> mergers,
        Action<int, string?, string, string, string> report)
    {
        law.RuleStart = law.BodyEnd;
        if (!RetiredStubPattern.IsMatch(law.Title))
            report(law.HeadingIndex, law.Id, ConstitutionProblem.MalformedRetiredStub, "(retired: reason)", law.Title);

        // A retired identifier keeps one line: its heading.
        for (var index = law.BodyStart; index < law.BodyEnd; index++)
        {
            if (lines.IsBlank(index))
                continue;

            report(index, law.Id, ConstitutionProblem.RetiredLawHasBody, "the one-line stub alone", ConstitutionConsistency.Shorten(lines[index]));
            break;
        }

        var merger = MergerPattern.Match(law.Title);
        if (!merger.Success)
            return;

        var successors = LawIdReference.Matches(merger.Groups["successors"].Value).Select(static match => match.Value).ToList();
        if (successors.Count == 0)
            report(law.HeadingIndex, law.Id, ConstitutionProblem.MergerWithoutSuccessor, "merged into ID", law.Title);

        mergers.TryAdd(law.Id, successors);
    }

    private static void ReadActiveLaw(MarkdownLines lines, ConstitutionLaw law, Action<int, string?, string, string, string> report)
    {
        if (MisplacedNotePattern.IsMatch(ConstitutionConsistency.MaskCodeSpans(law.Title)))
            report(law.HeadingIndex, law.Id, ConstitutionProblem.MisplacedNote, "the note directly under the heading", law.Title);

        // Law-level notes: the italic paragraphs directly under the heading that begin with C#-only or Open. A law
        // carries at most one scope note and then at most one Open note, each a paragraph of its own, with any number
        // of blank lines around them. The two are independent, and the rule starts after both.
        var index = law.BodyStart;
        while (true)
        {
            while (index < law.BodyEnd && lines.IsBlank(index))
                index++;

            if (index >= law.BodyEnd || !lines.IsProse(index))
                break;

            var line = lines[index].TrimEnd();
            if (!NoteStartPattern.IsMatch(line))
                break;

            var note = ReadNote(line, index, law.Id, report);
            if (note is null)
            {
                report(
                    index,
                    law.Id,
                    ConstitutionProblem.MalformedNote,
                    AcceptedNoteForms,
                    ConstitutionConsistency.Shorten(line));
            }
            else if (note.IsScope && law.ScopeNote is not null)
            {
                report(index, law.Id, ConstitutionProblem.RepeatedNote, "one C#-only note", "a second C#-only note");
            }
            else if (note.IsScope)
            {
                law.ScopeNote = note;
                if (law.OpenNote is not null)
                    report(index, law.Id, ConstitutionProblem.NoteOrder, "the C#-only note, then the Open note", "the Open note first");
            }
            else if (law.OpenNote is not null)
            {
                report(index, law.Id, ConstitutionProblem.RepeatedNote, "one Open note", "a second Open note");
            }
            else
            {
                law.OpenNote = note;
            }

            // Separate each note from the next note or rule with a blank line.
            if (index + 1 < law.BodyEnd && !lines.IsBlank(index + 1))
            {
                report(
                    index,
                    law.Id,
                    ConstitutionProblem.NoteSharesParagraph,
                    "a blank line after the note",
                    ConstitutionConsistency.Shorten(lines[index + 1].TrimEnd()));
            }

            index++;
        }

        law.RuleStart = index;

        for (index = law.RuleStart; index < law.BodyEnd; index++)
        {
            if (!lines.IsProse(index))
                continue;

            var line = lines[index].TrimEnd();
            if (SectionRank.ContainsKey(line))
            {
                law.Labels.Add(new ConstitutionSectionLabel(line, index));
                continue;
            }

            var bold = StandaloneBoldPattern.Match(line);
            if (bold.Success)
            {
                // A named subpart of a rule is a standalone bold line too; only a near miss of a section label is refused.
                if (NearSectionLabelPattern.IsMatch(bold.Groups["text"].Value.TrimEnd('.', ':', ' ', '\t')))
                {
                    report(
                        index,
                        law.Id,
                        ConstitutionProblem.MalformedSectionLabel,
                        "**Qualifications**, **Examples** or **Related laws**",
                        line);
                }
            }
            else if (line.Contains('*') && (NoteStartPattern.IsMatch(line)
                || MisplacedNotePattern.IsMatch(ConstitutionConsistency.MaskCodeSpans(line))))
            {
                report(index, law.Id, ConstitutionProblem.MisplacedNote, "the note directly under the heading", ConstitutionConsistency.Shorten(line));
            }
        }

        var ruleEnd = law.Labels.Count > 0 ? law.Labels[0].Index : law.BodyEnd;
        if (!HasContent(lines, law.RuleStart, ruleEnd, requireRule: true))
        {
            report(
                law.HeadingIndex,
                law.Id,
                ConstitutionProblem.ActiveLawWithoutRule,
                "a rule or a delegation under the heading",
                law.Labels.Count > 0 ? $"nothing before {law.Labels[0].Text}"
                    : law.RuleStart == ruleEnd ? "an empty law" : "only examples or evidence");
        }

        var seen = new HashSet<string>(StringComparer.Ordinal);
        var highestRank = -1;
        var highestLabel = string.Empty;
        for (var position = 0; position < law.Labels.Count; position++)
        {
            var label = law.Labels[position];
            var rank = SectionRank[label.Text];
            if (!seen.Add(label.Text))
            {
                report(label.Index, law.Id, ConstitutionProblem.RepeatedSection, $"one {label.Text} section", "a second label");
            }
            else if (rank < highestRank)
            {
                report(
                    label.Index,
                    law.Id,
                    ConstitutionProblem.SectionOrder,
                    "**Qualifications**, **Examples**, **Related laws** in that order",
                    $"{label.Text} after {highestLabel}");
            }

            if (rank > highestRank)
            {
                highestRank = rank;
                highestLabel = label.Text;
            }

            var sectionEnd = position + 1 < law.Labels.Count ? law.Labels[position + 1].Index : law.BodyEnd;
            if (!HasContent(lines, label.Index + 1, sectionEnd))
                report(label.Index, law.Id, ConstitutionProblem.EmptySection, $"content under {label.Text}", "nothing");
        }
    }

    private const string AcceptedNoteForms =
        "*C#-only by design.*, *C#-only by design: reason.*, *C#-only in|for part.*, *Open: question.* or *Open: ID — question.*";

    private const string AcceptedOpenLead = "*Open: Q-n — question* or *Open: FD-Fn — question*";

    /// <summary>
    /// Reads a line that begins like a law-level note. The note is one italic span that fills its line, in one of the
    /// accepted forms; anything else is malformed and gives <c>null</c>. An Open note that is recognizable but states
    /// no question, or whose lead is no plain identifier, is reported here and still returned as the law's Open note.
    /// </summary>
    private static ConstitutionNote? ReadNote(string line, int index, string lawId, Action<int, string?, string, string, string> report)
    {
        if (line.Length < 3 || !line.EndsWith('*') || line.EndsWith("**", StringComparison.Ordinal))
            return null;

        // An asterisk inside inline code is KatLang; one outside it would end the italic span early.
        var masked = ConstitutionConsistency.MaskCodeSpans(line);
        if (masked[1..^1].Contains('*'))
            return null;

        var text = line[1..^1];
        if (WholeLawNotePattern.IsMatch(text))
            return new ConstitutionNote(ConstitutionNoteKind.WholeLawCSharpOnly, text, index);
        if (PartialNotePattern.IsMatch(text))
            return new ConstitutionNote(ConstitutionNoteKind.PartialCSharpOnly, text, index);

        var open = OpenNotePattern.Match(text);
        return open.Success ? ReadOpenNote(text, open.Groups["body"].Value.Trim(), index, lawId, report) : null;
    }

    /// <summary>
    /// Reads what follows <c>Open:</c>. The question identifier is read from the leading position only:
    /// <c>Q-54 — question</c> or <c>FD-F2 — question</c>, one plain identifier, a spaced em dash and the question.
    /// Every other note is unnumbered, whatever identifiers its prose, links, citations, parentheses or code mention,
    /// unless its lead reads like an identifier: that lead claims the position, so it must be the plain form.
    /// </summary>
    private static ConstitutionNote ReadOpenNote(string text, string body, int index, string lawId, Action<int, string?, string, string, string> report)
    {
        var identified = IdentifiedOpenPattern.Match(body);
        if (identified.Success)
        {
            var id = identified.Groups["id"].Value;
            var question = identified.Groups["question"].Value;
            var second = SecondLeadingIdPattern.Match(question);
            if (second.Success)
            {
                report(index, lawId, ConstitutionProblem.ConflictingOpenIds, "one question identifier", $"{id}, {second.Groups["id"].Value}");
                return new ConstitutionNote(ConstitutionNoteKind.Open, text, index, LeadIsReadable: false);
            }

            if (!StatesQuestion(question))
                report(index, lawId, ConstitutionProblem.EmptyOpenQuestion, $"a question after {id} — ", question);

            return new ConstitutionNote(ConstitutionNoteKind.Open, text, index, id);
        }

        var alone = IdWithoutQuestionPattern.Match(body);
        if (alone.Success)
        {
            var id = alone.Groups["id"].Value;
            report(index, lawId, ConstitutionProblem.EmptyOpenQuestion, $"a question after {id} — ", body);
            return new ConstitutionNote(ConstitutionNoteKind.Open, text, index, LeadIsReadable: false);
        }

        if (body.StartsWith('—') || QuestionLikeLeadPattern.IsMatch(body) || OtherIdentifierLeadPattern.IsMatch(body))
        {
            var separator = body.IndexOf(" — ", StringComparison.Ordinal);
            var lead = separator < 0 ? body : body[..separator];
            var several = SeveralLeadingIdsPattern.Match(lead);
            if (several.Success && several.Groups["first"].Value != several.Groups["second"].Value)
            {
                report(
                    index,
                    lawId,
                    ConstitutionProblem.ConflictingOpenIds,
                    "one question identifier",
                    $"{several.Groups["first"].Value}, {several.Groups["second"].Value}");
            }
            else
            {
                report(index, lawId, ConstitutionProblem.MalformedOpenId, AcceptedOpenLead, ConstitutionConsistency.Shorten(lead, 60));
            }

            return new ConstitutionNote(ConstitutionNoteKind.Open, text, index, LeadIsReadable: false);
        }

        if (!StatesQuestion(body))
            report(index, lawId, ConstitutionProblem.EmptyOpenQuestion, "a question after Open:", body.Length == 0 ? "nothing" : body);

        return new ConstitutionNote(ConstitutionNoteKind.Open, text, index);
    }

    /// <summary>Punctuation or a citation alone does not state a question.</summary>
    private static bool StatesQuestion(string text)
        => text.Any(char.IsLetter) && !IdWithoutQuestionPattern.IsMatch(text) && !QuestionCitationOnlyPattern.IsMatch(text);

    private static bool HasContent(MarkdownLines lines, int start, int end, bool requireRule = false)
    {
        for (var index = start; index < end; index++)
        {
            var line = lines[index].Trim();
            if (line.Length == 0 || lines.Kind(index) is MarkdownLineKind.FenceOpen or MarkdownLineKind.FenceClose)
                continue;

            // A short illustration may sit beside a clause, but cannot take the place of the clause.
            if (requireRule && (!lines.IsProse(index) || line.StartsWith('⇒') || line.StartsWith("*Evidence", StringComparison.Ordinal)))
                continue;

            return true;
        }

        return false;
    }

    private static bool ReturnsTo(
        string start,
        string current,
        Dictionary<string, List<string>> mergers,
        List<string> path,
        HashSet<string> visited)
    {
        if (!mergers.TryGetValue(current, out var successors))
            return false;

        foreach (var successor in successors)
        {
            if (successor == start)
            {
                path.Add(successor);
                return true;
            }

            if (!visited.Add(successor) || !mergers.ContainsKey(successor))
                continue;

            path.Add(successor);
            if (ReturnsTo(start, successor, mergers, path, visited))
                return true;

            path.RemoveAt(path.Count - 1);
        }

        return false;
    }
}

/// <summary>
/// One entry of the index: <c>- **[ID](constitution.md#law-id)** Title *(C#-only)* *(Open Q-54)*</c>. The two
/// suffixes are independent and optional, the scope suffix first. <see cref="Index"/> is the entry's 0-based line.
/// </summary>
internal sealed class ConstitutionIndexEntry(
    string id,
    string target,
    string title,
    string? scope,
    string? open,
    int index,
    ConstitutionFamily family)
{
    public string Id { get; } = id;

    public string Target { get; } = target;

    /// <summary>The Markdown title as written, without the suffixes.</summary>
    public string Title { get; } = title;

    /// <summary>The scope suffix without its <c>*(</c> and <c>)*</c> (<c>C#-only</c>, <c>C#-only: part</c>), or <c>null</c>.</summary>
    public string? Scope { get; } = scope;

    /// <summary>The Open suffix without its <c>*(</c> and <c>)*</c> (<c>Open</c>, <c>Open Q-54</c>, <c>Open FD-F2</c>), or <c>null</c>.</summary>
    public string? Open { get; } = open;

    public int Index { get; } = index;

    public ConstitutionFamily Family { get; } = family;
}

/// <summary>The law index (<c>constitution-summary.md</c>) as families and entries.</summary>
internal sealed class ConstitutionIndex
{
    private const string Id = ConstitutionConsistency.LawIdPattern;

    private static readonly Regex FamilyHeadingPattern = new(@"^(?<code>[A-Z]+) — \S", RegexOptions.CultureInvariant);
    private static readonly Regex EntryStartPattern = new($@"^- \*\*\[{Id}\]", RegexOptions.CultureInvariant);
    private static readonly Regex EntryPattern = new(
        $@"^- \*\*\[(?<id>{Id})\]\((?<target>[^)\s]*)\)\*\* (?<rest>\S.*)$",
        RegexOptions.CultureInvariant);
    private static readonly Regex TitleAndMarkersPattern = new(@"^(?<title>.*?)(?<markers>(?: \*\([^()]*\)\*)*)$", RegexOptions.CultureInvariant);
    private static readonly Regex MarkerPattern = new(@" \*\((?<text>[^()]*)\)\*", RegexOptions.CultureInvariant);
    private static readonly Regex ScopeMarkerPattern = new(@"^C#-only(?:: \S.*)?$", RegexOptions.CultureInvariant);
    private static readonly Regex OpenMarkerPattern = new(
        $@"^Open(?: {ConstitutionConsistency.OpenQuestionIdPattern})?$",
        RegexOptions.CultureInvariant);
    private static readonly Regex MisplacedMarkerPattern = new(@"\*\((?:C#-only|Open)\b[^()]*\)\*", RegexOptions.CultureInvariant);
    private static readonly Regex UnmarkedStatusPattern = new(
        @"\(\s*(?:C#-only|Open)\b[^()]*\)\*?$",
        RegexOptions.CultureInvariant | RegexOptions.IgnoreCase);

    private const string AcceptedMarkerForms = "*(C#-only)*, *(C#-only: scope)*, *(Open)*, *(Open Q-n)* or *(Open FD-Fn)*";

    private ConstitutionIndex(
        MarkdownLines text,
        List<ConstitutionFamily> families,
        List<ConstitutionIndexEntry> entries,
        List<ConstitutionFinding> findings)
    {
        Text = text;
        Families = families;
        Entries = entries;
        Findings = findings;
        EntriesById = ConstitutionConsistency.FirstBy(entries, static entry => entry.Id);
    }

    public MarkdownLines Text { get; }

    public IReadOnlyList<ConstitutionFamily> Families { get; }

    /// <summary>Every entry in document order, a repeated identifier included.</summary>
    public IReadOnlyList<ConstitutionIndexEntry> Entries { get; }

    /// <summary>The first entry of each identifier.</summary>
    public IReadOnlyDictionary<string, ConstitutionIndexEntry> EntriesById { get; }

    public IReadOnlyList<ConstitutionFinding> Findings { get; }

    /// <summary>The line of the first family heading, or the line count when there is none.</summary>
    public int IntroductionEnd => Families.Count > 0 ? Families[0].Index : Text.Count;

    public string? EntryIdAt(int line) => Entries.FirstOrDefault(entry => entry.Index == line)?.Id;

    public static ConstitutionIndex Read(string file, string text)
    {
        var lines = MarkdownLines.Read(file, text);
        var findings = new List<ConstitutionFinding>(lines.Findings);
        var families = new List<ConstitutionFamily>();
        var entries = new List<ConstitutionIndexEntry>();

        void Report(int index, string? lawId, string problem, string expected, string actual)
            => findings.Add(new ConstitutionFinding(file, index + 1, lawId, problem, expected, actual));

        for (var index = 0; index < lines.Count; index++)
        {
            if (!lines.IsProse(index))
                continue;

            var line = lines[index].TrimEnd();
            if (line.StartsWith("## ", StringComparison.Ordinal))
            {
                var heading = line[3..];
                var family = FamilyHeadingPattern.Match(heading);
                if (!family.Success)
                    Report(index, null, ConstitutionProblem.MalformedFamilyHeading, "## CODE — Title", line);

                // A heading that is no family heading still ends the family above it.
                families.Add(new ConstitutionFamily(family.Success ? family.Groups["code"].Value : heading, heading, index));
                continue;
            }

            if (line.Length == 0)
                continue;

            if (families.Count == 0)
            {
                if (EntryStartPattern.IsMatch(line))
                    Report(index, ConstitutionConsistency.LeadingLawId(line), ConstitutionProblem.EntryOutsideFamily,
                        "index entries under a family heading", ConstitutionConsistency.Shorten(line));

                continue;
            }

            var entry = EntryPattern.Match(line);
            if (!entry.Success)
            {
                Report(
                    index,
                    ConstitutionConsistency.LeadingLawId(line),
                    ConstitutionProblem.MalformedIndexEntry,
                    "- **[ID](constitution.md#law-id)** Title",
                    ConstitutionConsistency.Shorten(line));
                continue;
            }

            var id = entry.Groups["id"].Value;
            var rest = entry.Groups["rest"].Value;

            // The terminal suffixes are found on the text with inline code masked, so `(E*)*` or `*(Open)*` in a title
            // is never a marker. The title and each suffix are then taken from the line as written.
            var split = TitleAndMarkersPattern.Match(ConstitutionConsistency.MaskCodeSpans(rest));
            var title = rest[..split.Groups["title"].Length];
            var suffixes = rest[title.Length..];
            string? scope = null;
            string? open = null;
            foreach (Match suffix in MarkerPattern.Matches(split.Groups["markers"].Value))
            {
                var marker = suffixes.Substring(suffix.Groups["text"].Index, suffix.Groups["text"].Length);
                if (ScopeMarkerPattern.IsMatch(marker))
                {
                    if (scope is not null)
                    {
                        Report(index, id, ConstitutionProblem.RepeatedMarker, "one scope marker", suffixes.Trim());
                    }
                    else
                    {
                        scope = marker;
                        if (open is not null)
                            Report(index, id, ConstitutionProblem.MarkerOrder, "the scope marker, then the Open marker", suffixes.Trim());
                    }
                }
                else if (OpenMarkerPattern.IsMatch(marker))
                {
                    if (open is not null)
                        Report(index, id, ConstitutionProblem.RepeatedMarker, "one Open marker", suffixes.Trim());
                    else
                        open = marker;
                }
                else
                {
                    Report(index, id, ConstitutionProblem.MalformedMarker, AcceptedMarkerForms, $"*({marker})*");
                }
            }

            var maskedTitle = ConstitutionConsistency.MaskCodeSpans(title);
            if (MisplacedMarkerPattern.IsMatch(maskedTitle))
                Report(index, id, ConstitutionProblem.MisplacedMarker, "every marker after the title", title);
            else if (UnmarkedStatusPattern.IsMatch(maskedTitle))
                Report(index, id, ConstitutionProblem.MalformedMarker, "a marker written *(…)* after the title", title);

            entries.Add(new ConstitutionIndexEntry(id, entry.Groups["target"].Value, title, scope, open, index, families[^1]));
        }

        if (entries.Count == 0)
            Report(0, null, ConstitutionProblem.EmptyInventory, "at least one index entry", "none");

        var entryIds = new HashSet<string>(StringComparer.Ordinal);
        foreach (var entry in entries)
        {
            if (!entryIds.Add(entry.Id))
                Report(entry.Index, entry.Id, ConstitutionProblem.DuplicateEntry, "one entry per identifier", "a second entry");
        }

        var familyCodes = new HashSet<string>(StringComparer.Ordinal);
        foreach (var family in families)
        {
            if (!familyCodes.Add(family.Code))
                Report(family.Index, null, ConstitutionProblem.DuplicateFamily, "one heading per family", family.Heading);
        }

        return new ConstitutionIndex(lines, families, entries, findings);
    }
}

/// <summary>
/// What a relative link of a reading document leads to. <see cref="MarkdownText"/> is the text of a Markdown file, in
/// which a fragment can be resolved; it is <c>null</c> for a directory and for any other file.
/// </summary>
internal sealed record ConstitutionLinkTarget(string? MarkdownText);

/// <summary>
/// Resolves a path written in a link, relative to the directory of the reading documents. Returns <c>null</c> when
/// nothing exists there. The checks never touch the file system themselves.
/// </summary>
internal delegate ConstitutionLinkTarget? ConstitutionLinkResolver(string relativePath);

/// <summary>A law whose C#-only note covers a part of it. <see cref="NotePhrase"/> is text its note must keep.</summary>
internal sealed record ConstitutionPartialScope(string IndexMarker, string? NotePhrase);

/// <summary>
/// The exceptions to the rule that an index scope marker is derived from the law's C#-only note alone. Every other
/// law is subject to the general checks, and an exception that no longer applies is itself reported. No exception
/// concerns Open status: an Open note and its suffix are compared the same way for every law, a law with a partial
/// scope included.
/// </summary>
internal sealed record ConstitutionMarkerExceptions(
    IReadOnlyDictionary<string, string> RetiredIndexMarkers,
    IReadOnlyDictionary<string, ConstitutionPartialScope> PartialScopes)
{
    /// <summary>
    /// The exceptions of the live documents.
    /// <list type="bullet">
    ///   <item><b>ALG-04, LOOP-04.</b> A retired stub is one heading line and carries no note, yet the index keeps
    ///   the <c>*(C#-only)*</c> scope label these two laws had when they were merged. The label is index-only.</item>
    ///   <item><b>VAL-11, OP-05, OP-12, OP-13, OP-14.</b> The note names the part of the law that has no Lean
    ///   counterpart (<c>*C#-only in its representation clauses: …*</c>, <c>*C#-only for …*</c>). The index keeps the
    ///   plain <c>*(C#-only)*</c>; the note must go on naming a part, because <c>*C#-only by design.*</c> would claim
    ///   the whole law.</item>
    ///   <item><b>PAR-03, PAR-07, MOD-09.</b> The note names the C#-only part and the index summarizes it.
    ///   Each law must keep a partial note and its exact qualified index marker.</item>
    ///   <item><b>LOOP-05.</b> Only the rejection of a non-integral count is C#-only. Its note reads like a whole-law
    ///   note with a reason, so the scope is pinned on both sides: the index marker carries the qualification, and
    ///   the note keeps the words <c>non-integral count</c>.</item>
    /// </list>
    /// A law that gains or loses a partial scope changes this table in the same edit.
    /// </summary>
    public static ConstitutionMarkerExceptions Live { get; } = new(
        new Dictionary<string, string>(StringComparer.Ordinal)
        {
            ["ALG-04"] = "C#-only",
            ["LOOP-04"] = "C#-only",
        },
        new Dictionary<string, ConstitutionPartialScope>(StringComparer.Ordinal)
        {
            ["VAL-11"] = new ConstitutionPartialScope("C#-only", null),
            ["PAR-03"] = new ConstitutionPartialScope("C#-only: source inference and row analysis", null),
            ["PAR-07"] = new ConstitutionPartialScope("C#-only: source elaboration and rewriting", null),
            ["MOD-09"] = new ConstitutionPartialScope(
                "C#-only: acquisition, URL handling, identity assignment and splice charges", null),
            ["OP-05"] = new ConstitutionPartialScope("C#-only", null),
            ["OP-12"] = new ConstitutionPartialScope("C#-only", null),
            ["OP-13"] = new ConstitutionPartialScope("C#-only", null),
            ["OP-14"] = new ConstitutionPartialScope("C#-only", null),
            ["LOOP-05"] = new ConstitutionPartialScope("C#-only: non-integral count rejection", "non-integral count"),
        });
}

/// <summary>
/// What the structural checks of one category found in one pair of documents, in stable order.
/// <see cref="Summary"/> says what a finding of the category means, for a failure message.
/// </summary>
internal sealed record ConstitutionCategoryFindings(string Category, string Summary, IReadOnlyList<ConstitutionFinding> Findings);

/// <summary>
/// One structural analysis of a Constitution text and an index text, made by
/// <see cref="ConstitutionConsistency.Analyze"/>: the two documents as they were read, once each, and every
/// structural finding, once. <see cref="Categories"/> and <see cref="Findings"/> are two views of the same findings.
/// An analysis is complete when it is built and is only read afterwards.
/// </summary>
internal sealed class ConstitutionAnalysis
{
    internal ConstitutionAnalysis(
        ConstitutionDocument constitution,
        ConstitutionIndex index,
        IReadOnlyList<ConstitutionCategoryFindings> categories)
    {
        Constitution = constitution;
        Index = index;
        Categories = categories;
        Findings = ConstitutionConsistency.InStableOrder(categories.SelectMany(static category => category.Findings));
    }

    public ConstitutionDocument Constitution { get; }

    public ConstitutionIndex Index { get; }

    /// <summary>Every registered category in registration order, a category with no finding included.</summary>
    public IReadOnlyList<ConstitutionCategoryFindings> Categories { get; }

    /// <summary>The findings of every category, in stable order.</summary>
    public IReadOnlyList<ConstitutionFinding> Findings { get; }
}

/// <summary>
/// The consistency checks of the KatLang Semantic Constitution (<c>docs/constitution/constitution.md</c>) and its law
/// index (<c>constitution-summary.md</c>). <see cref="Analyze"/> is the one structural analysis: it reads each text
/// once and runs every check of <see cref="StructuralChecks"/> on the pair. <see cref="ConstitutionConsistencyTests"/>
/// reaches the two real documents and every in-memory fixture through it, so both are held to the same checks.
/// Every check takes text and returns findings; none reads a file, runs a program or rewrites anything.
/// <para>
/// The checks compare structure. They cannot tell whether a rule, a qualification or an outcome is right: a law
/// removed from both documents, a qualification narrowed without authority and a plausible but wrong outcome all
/// pass, and are for the reviewer.
/// </para>
/// <para>
/// <see cref="CheckRepeatedNameArityWording"/> is a separate guard of one known wording regression. It is no
/// structural check, and <see cref="Analyze"/> does not run it.
/// </para>
/// </summary>
internal static class ConstitutionConsistency
{
    public const string ConstitutionDirectory = "docs/constitution";
    public const string ConstitutionFile = "constitution.md";
    public const string IndexFile = "constitution-summary.md";
    public const string GuideFile = "reading-guide.md";

    /// <summary>A law identifier: <c>VAL-01</c>, <c>CR-1</c>, <c>FORMAL-08</c>. Families do not follow from it (REF holds CR laws, CALL holds PAR laws).</summary>
    public const string LawIdPattern = "[A-Z]+-[0-9]+";

    /// <summary>
    /// The identifier of an open question: <c>Q-54</c> in the registry <c>open-questions.md</c>, <c>FD-F2</c> in the
    /// formal-correspondence ledger. An Open note leads with it and the index suffix repeats it.
    /// </summary>
    public const string OpenQuestionIdPattern = "(?:Q-[0-9]+|FD-F[0-9]+)";

    // Keep an identifiable law in the diagnostic even when its heading or link failed the strict parser.
    private static readonly Regex LeadingId = new($@"^(?:### |- )\**\[?(?<id>{LawIdPattern})\b", RegexOptions.CultureInvariant);

    public static string? LeadingLawId(string line)
        => LeadingId.Match(line) is { Success: true } match ? match.Groups["id"].Value : null;

    private const char CodeMask = '\u0001';

    private static readonly Regex OutcomeLinePattern = new(@"^\s*⇒", RegexOptions.CultureInvariant);
    private static readonly Regex FilledOutcomePattern = new(@"^\s*⇒\s*\S", RegexOptions.CultureInvariant);
    private static readonly Regex DatedNotePattern = new(@"^ {0,3}>\s*\*\*(?<lead>.*)$", RegexOptions.CultureInvariant);
    private static readonly Regex IsoDatePattern = new(@"\b[0-9]{4}-[0-9]{2}-[0-9]{2}\b", RegexOptions.CultureInvariant);

    private const string IndexCell = @"(?:\*\*\[" + LawIdPattern + @"\]\([^)]*\)\*\*|\[" + LawIdPattern + @"\]\([^)]*\)|\*\*" + LawIdPattern + @"\*\*)";

    private static readonly Regex IndexListItemPattern = new(@"^\s*[-*+]\s+" + IndexCell + @"(?:\s|$)", RegexOptions.CultureInvariant);
    private static readonly Regex IndexTableRowPattern = new(@"^\s*\|\s*(?:" + IndexCell + "|" + LawIdPattern + @")\s*\|", RegexOptions.CultureInvariant);

    private static readonly Regex LinkPattern = new(
        @"\[(?<text>[^\[\]]*)\]\((?<destination>[^()\s]*(?:\([^()\s]*\)[^()\s]*)*)(?:\s+""[^""]*"")?\)",
        RegexOptions.CultureInvariant);
    private static readonly Regex SchemePattern = new(@"^[A-Za-z][A-Za-z0-9+.\-]*:", RegexOptions.CultureInvariant);
    private static readonly Regex ReferenceDefinitionPattern = new(@"^ {0,3}\[[^\]]+\]:\s+(?<destination>\S+)", RegexOptions.CultureInvariant);
    private static readonly Regex WholeLawId = new("^" + LawIdPattern + "$", RegexOptions.CultureInvariant);
    private static readonly Regex AtxHeadingPattern = new(@"^ {0,3}#{1,6}[ \t]+(?<text>.*?)(?:[ \t]+#+)?[ \t]*$", RegexOptions.CultureInvariant);
    private static readonly Regex ExplicitAnchorPattern = new(@"<a\s+(?:id|name)\s*=\s*""(?<id>[^""]+)""", RegexOptions.CultureInvariant);
    private static readonly Regex InlineLinkPattern = new(@"\[(?<text>[^\]]*)\]\([^)]*\)", RegexOptions.CultureInvariant);
    private static readonly Regex HtmlTagPattern = new("<[^>]+>", RegexOptions.CultureInvariant);

    // Like MaintainedDocumentationConsistencyTests, guard a superseded formulation, never a keyword.
    // Only the rule and qualifications of VAL-08 restate this part of NEED-04 here.
    private static readonly Regex StaleArityShape = new(
        @"\buse\s+[""“”']?arity[""“”']?\s+for\s+supply\s+and\s+emitted[- ]slot\s+cardinality\s+only\b"
        + @"|\bArityMismatch\s+reports?\s+(?:a\s+)?cardinality\s+(?:failures?\s+)?only\b",
        RegexOptions.CultureInvariant | RegexOptions.IgnoreCase);

    // Two identifiers, each whole: `BranchOutputArityMismatch` is another error and NEED-041 another law.
    private static readonly Regex ArityMismatchIdentifier = new(@"\bArityMismatch\b", RegexOptions.CultureInvariant);
    private static readonly Regex Need04Identifier = new(@"(?<![\w-])NEED-04\b", RegexOptions.CultureInvariant);

    private const string Need04Anchor = "#law-need-04";

    /// <summary>What a structural check reads: the pair as it was read, the marker exceptions and the link targets of one analysis.</summary>
    private sealed record StructuralInputs(
        ConstitutionDocument Constitution,
        ConstitutionIndex Index,
        ConstitutionMarkerExceptions Exceptions,
        LinkTargets Links,
        MarkdownLines? Guide,
        IEnumerable<MarkdownLines> OtherDocuments);

    /// <summary>One entry of <see cref="StructuralChecks"/>: a category, what a finding of it means, and its checks.</summary>
    private sealed record StructuralCheck(string Category, string Summary, Func<StructuralInputs, IEnumerable<ConstitutionFinding>> Find);

    /// <summary>
    /// THE list of structural checks, by category. <see cref="Analyze"/> runs every entry on the pair it is given,
    /// and the tests reach the live documents and every fixture through <see cref="Analyze"/> alone. A new check is
    /// therefore registered here and nowhere else: add it to the function of the category it belongs to, or add an
    /// entry with a category and a summary of its own. The live theory takes its rows from
    /// <see cref="StructuralCategories"/>, so a new category is asserted on the live documents without a test edit.
    /// <para>
    /// The wording guard of VAL-08 (<see cref="CheckRepeatedNameArityWording"/>) is deliberately not an entry: a
    /// structurally valid pair need not hold VAL-08 or NEED-04.
    /// </para>
    /// </summary>
    private static readonly StructuralCheck[] StructuralChecks =
    [
        new(
            "Constitution structure",
            "The Constitution is not well formed (fences, family and law headings, anchors, retired stubs, law-level notes, sections, mergers)",
            static inputs => inputs.Constitution.Findings),
        new(
            "laws and index",
            "The law index and the Constitution disagree",
            static inputs => inputs.Index.Findings.Concat(CheckLawsAgainstIndex(inputs.Constitution, inputs.Index))),
        new(
            "markers",
            "A scope or Open marker of the index and the notes of its law disagree (scope exceptions: ConstitutionMarkerExceptions.Live)",
            static inputs => CheckMarkers(inputs.Constitution, inputs.Index, inputs.Exceptions)),
        new(
            "examples",
            "A fenced program and its outcome line are not paired",
            static inputs => CheckExamples(inputs.Constitution, inputs.Index)),
        new(
            "history and single index",
            "History or a second index returned to the reading documents",
            static inputs => CheckHistoryAndSingleIndex(inputs.Constitution, inputs.Index)),
        new(
            "links",
            "A relative link in a reading document or a link to the Constitution does not resolve",
            CheckLinks),
    ];

    /// <summary>The categories of <see cref="StructuralChecks"/>, in registration order.</summary>
    public static IEnumerable<string> StructuralCategories => StructuralChecks.Select(static check => check.Category);

    /// <summary>
    /// The structural analysis of one pair of documents. Each text is read once, every entry of
    /// <see cref="StructuralChecks"/> runs once on the pair that was read, and each finding is kept once, under its
    /// category and in the aggregate. Both readers report whatever the other found: a malformed Constitution does
    /// not hide the findings of the index, nor the reverse.
    /// <para>
    /// Nothing is remembered between calls. A pair is analyzed with its own <paramref name="exceptions"/> and its
    /// own <paramref name="resolveLink"/>, which is asked once for each path the reading documents link to.
    /// The optional guide and incoming links participate only in the links category.
    /// </para>
    /// </summary>
    public static ConstitutionAnalysis Analyze(
        string constitutionText,
        string indexText,
        ConstitutionMarkerExceptions exceptions,
        ConstitutionLinkResolver resolveLink,
        string? guideText = null,
        IEnumerable<MarkdownLines>? otherDocuments = null)
    {
        var constitution = ConstitutionDocument.Read(ConstitutionFile, constitutionText);
        var index = ConstitutionIndex.Read(IndexFile, indexText);
        var documents = new List<(string, MarkdownLines)> { (constitutionText, constitution.Text), (indexText, index.Text) };
        MarkdownLines? guide = null;
        if (guideText is not null)
        {
            guide = MarkdownLines.Read(GuideFile, guideText);
            documents.Add((guideText, guide));
        }

        var links = new LinkTargets(resolveLink, documents);
        var inputs = new StructuralInputs(constitution, index, exceptions, links, guide, otherDocuments ?? []);
        var categories = new ConstitutionCategoryFindings[StructuralChecks.Length];
        for (var position = 0; position < categories.Length; position++)
        {
            var check = StructuralChecks[position];
            categories[position] = new ConstitutionCategoryFindings(check.Category, check.Summary, InStableOrder(check.Find(inputs)));
        }

        return new ConstitutionAnalysis(constitution, index, Array.AsReadOnly(categories));
    }

    /// <summary>
    /// The laws and the index list the same families and laws, both ways: one entry per identifier, under the same
    /// family, in the same order, with the exact Markdown title and a link to the law's own anchor. The scope and
    /// Open suffixes are compared separately, by <see cref="CheckMarkers"/>.
    /// </summary>
    private static IReadOnlyList<ConstitutionFinding> CheckLawsAgainstIndex(ConstitutionDocument constitution, ConstitutionIndex index)
    {
        var findings = new List<ConstitutionFinding>();
        var constitutionFile = constitution.Text.File;
        var indexFile = index.Text.File;
        var families = FirstBy(constitution.Families, static family => family.Code);
        var listedFamilies = FirstBy(index.Families, static family => family.Code);

        foreach (var family in constitution.Families)
        {
            if (!ReferenceEquals(families[family.Code], family))
                continue;

            if (!listedFamilies.TryGetValue(family.Code, out var listed))
            {
                findings.Add(new ConstitutionFinding(
                    constitutionFile,
                    family.Index + 1,
                    null,
                    ConstitutionProblem.FamilyMissingFromIndex,
                    $"## {family.Heading} in {indexFile}",
                    "no such heading"));
            }
            else if (listed.Heading != family.Heading)
            {
                findings.Add(new ConstitutionFinding(indexFile, listed.Index + 1, null, ConstitutionProblem.FamilyHeadingDrift, family.Heading, listed.Heading));
            }
        }

        foreach (var listed in index.Families)
        {
            if (ReferenceEquals(listedFamilies[listed.Code], listed) && !families.ContainsKey(listed.Code))
            {
                findings.Add(new ConstitutionFinding(
                    indexFile,
                    listed.Index + 1,
                    null,
                    ConstitutionProblem.FamilyNotInConstitution,
                    "a family heading of the Constitution",
                    listed.Heading));
            }
        }

        var familyOrder = constitution.Families
            .Where(family => ReferenceEquals(families[family.Code], family) && listedFamilies.ContainsKey(family.Code))
            .Select(static family => family.Code)
            .ToList();
        var listedFamilyOrder = index.Families
            .Where(family => ReferenceEquals(listedFamilies[family.Code], family) && families.ContainsKey(family.Code))
            .ToList();
        for (var position = 0; position < familyOrder.Count; position++)
        {
            if (familyOrder[position] == listedFamilyOrder[position].Code)
                continue;

            findings.Add(new ConstitutionFinding(
                indexFile,
                listedFamilyOrder[position].Index + 1,
                null,
                ConstitutionProblem.FamilyOrder,
                familyOrder[position],
                listedFamilyOrder[position].Code));
            break;
        }

        foreach (var law in constitution.DistinctLaws)
        {
            if (index.EntriesById.ContainsKey(law.Id))
                continue;

            findings.Add(new ConstitutionFinding(
                constitutionFile,
                law.HeadingIndex + 1,
                law.Id,
                ConstitutionProblem.LawMissingFromIndex,
                $"- **[{law.Id}]({ConstitutionFile}#{law.AnchorId})** {law.Title}",
                "no entry"));
        }

        foreach (var entry in index.Entries)
        {
            if (!ReferenceEquals(index.EntriesById[entry.Id], entry))
                continue;

            // The path and the fragment are exact: a retired law links to its own stub, never to its successor.
            var target = $"{ConstitutionFile}#law-{entry.Id.ToLowerInvariant()}";
            if (entry.Target != target)
                findings.Add(new ConstitutionFinding(indexFile, entry.Index + 1, entry.Id, ConstitutionProblem.WrongIndexTarget, target, entry.Target));

            if (!constitution.LawsById.TryGetValue(entry.Id, out var law))
            {
                findings.Add(new ConstitutionFinding(
                    indexFile,
                    entry.Index + 1,
                    entry.Id,
                    ConstitutionProblem.EntryWithoutLaw,
                    $"a ### {entry.Id} — … heading in the Constitution",
                    "none"));
                continue;
            }

            var family = law.Family?.Code ?? "(none)";
            if (family != entry.Family.Code)
                findings.Add(new ConstitutionFinding(indexFile, entry.Index + 1, entry.Id, ConstitutionProblem.FamilyPlacement, family, entry.Family.Code));

            if (law.Title != entry.Title)
                findings.Add(new ConstitutionFinding(indexFile, entry.Index + 1, entry.Id, ConstitutionProblem.TitleDrift, law.Title, entry.Title));
        }

        // Order is compared inside each family, over the laws both documents place there.
        foreach (var family in constitution.Families)
        {
            if (!ReferenceEquals(families[family.Code], family))
                continue;

            var lawOrder = constitution.DistinctLaws
                .Where(law => law.Family?.Code == family.Code
                    && index.EntriesById.TryGetValue(law.Id, out var entry)
                    && entry.Family.Code == family.Code)
                .Select(static law => law.Id)
                .ToList();
            var entryOrder = index.Entries
                .Where(entry => ReferenceEquals(index.EntriesById[entry.Id], entry)
                    && entry.Family.Code == family.Code
                    && constitution.LawsById.TryGetValue(entry.Id, out var law)
                    && law.Family?.Code == family.Code)
                .ToList();
            for (var position = 0; position < lawOrder.Count; position++)
            {
                if (lawOrder[position] == entryOrder[position].Id)
                    continue;

                findings.Add(new ConstitutionFinding(
                    indexFile,
                    entryOrder[position].Index + 1,
                    entryOrder[position].Id,
                    ConstitutionProblem.LawOrder,
                    lawOrder[position],
                    entryOrder[position].Id));
                break;
            }
        }

        return findings;
    }

    /// <summary>
    /// The suffixes of an index entry are derived from the law-level notes of its law, each dimension on its own. The
    /// scope note gives <c>*(C#-only)*</c>, and no scope note gives no scope suffix. The Open note gives
    /// <c>*(Open)*</c> or, when it leads with an identifier, <c>*(Open Q-54)*</c> or <c>*(Open FD-F2)*</c>, and no Open
    /// note gives no Open suffix. An identifier that prose, a link, a citation, parentheses or code merely mentions
    /// gives nothing. A partial scope is checked the same way whether or not the law also carries an Open note. The
    /// exceptions are <paramref name="exceptions"/>.
    /// </summary>
    private static IReadOnlyList<ConstitutionFinding> CheckMarkers(
        ConstitutionDocument constitution,
        ConstitutionIndex index,
        ConstitutionMarkerExceptions exceptions)
    {
        var findings = new List<ConstitutionFinding>();
        var constitutionFile = constitution.Text.File;
        var indexFile = index.Text.File;

        foreach (var law in constitution.DistinctLaws)
        {
            string? expectedScope = null;
            string? expectedOpen = null;
            var scopeNote = law.ScopeNote;
            var openNote = law.OpenNote;
            var partialScope = exceptions.PartialScopes.TryGetValue(law.Id, out var scope) ? scope : null;
            if (law.IsRetired)
            {
                expectedScope = exceptions.RetiredIndexMarkers.TryGetValue(law.Id, out var kept) ? kept : null;
            }
            else
            {
                if (openNote is not null)
                    expectedOpen = openNote.QuestionId is null ? "Open" : "Open " + openNote.QuestionId;

                if (scopeNote is null)
                {
                    if (partialScope is not null)
                    {
                        findings.Add(new ConstitutionFinding(
                            constitutionFile,
                            law.HeadingIndex + 1,
                            law.Id,
                            ConstitutionProblem.PartialScopeLost,
                            "a C#-only note that names the part of the law",
                            "no C#-only note"));
                    }
                }
                else if (partialScope is null)
                {
                    expectedScope = "C#-only";
                    if (scopeNote.Kind == ConstitutionNoteKind.PartialCSharpOnly)
                    {
                        findings.Add(new ConstitutionFinding(
                            constitutionFile,
                            scopeNote.Index + 1,
                            law.Id,
                            ConstitutionProblem.UnregisteredPartialScope,
                            "*C#-only by design…*, or the law registered as a partial scope",
                            $"*{scopeNote.Text}*"));
                    }
                }
                else
                {
                    expectedScope = partialScope.IndexMarker;

                    // Only LOOP-05 states the part in the reason after "by design". For all the others,
                    // a whole-law note loses the scope even when it supplies a reason of its own.
                    if (partialScope.NotePhrase is null && scopeNote.Kind != ConstitutionNoteKind.PartialCSharpOnly)
                    {
                        findings.Add(new ConstitutionFinding(
                            constitutionFile,
                            scopeNote.Index + 1,
                            law.Id,
                            ConstitutionProblem.PartialScopeLost,
                            "a note that names the C#-only part of the law",
                            $"*{scopeNote.Text}*"));
                    }

                    if (partialScope.NotePhrase is { } phrase && !scopeNote.Text.Contains(phrase, StringComparison.Ordinal))
                    {
                        findings.Add(new ConstitutionFinding(
                            constitutionFile,
                            scopeNote.Index + 1,
                            law.Id,
                            ConstitutionProblem.PartialScopeLost,
                            $"a note that keeps '{phrase}'",
                            $"*{scopeNote.Text}*"));
                    }
                }
            }

            if (!index.EntriesById.TryGetValue(law.Id, out var entry))
                continue;

            AddMarkerDifference(findings, indexFile, entry, expectedScope, entry.Scope, "scope");

            // An Open note whose lead could not be read was reported by the reader, and nothing is derived from it.
            if (openNote is null or { LeadIsReadable: true })
                AddMarkerDifference(findings, indexFile, entry, expectedOpen, entry.Open, "Open");
        }

        // An exception stays only while the law it names still needs it.
        foreach (var id in exceptions.RetiredIndexMarkers.Keys.OrderBy(static key => key, StringComparer.Ordinal))
        {
            if (constitution.LawsById.TryGetValue(id, out var law) && law.IsRetired)
                continue;

            findings.Add(new ConstitutionFinding(
                constitutionFile,
                law is null ? 1 : law.HeadingIndex + 1,
                id,
                ConstitutionProblem.StaleMarkerException,
                "a retired law for the index-only marker",
                law is null ? "no such law" : "an active law"));
        }

        foreach (var id in exceptions.PartialScopes.Keys.OrderBy(static key => key, StringComparer.Ordinal))
        {
            if (constitution.LawsById.TryGetValue(id, out var law) && !law.IsRetired)
                continue;

            findings.Add(new ConstitutionFinding(
                constitutionFile,
                law is null ? 1 : law.HeadingIndex + 1,
                id,
                ConstitutionProblem.StaleMarkerException,
                "an active law for the partial scope",
                law is null ? "no such law" : "a retired law"));
        }

        return findings;
    }

    /// <summary>
    /// Every fenced <c>katlang</c> program is followed, on the line after its closing fence, by <c>⇒</c> and a
    /// nonempty outcome; an outcome line follows exactly one program. Nothing is run and no outcome is inferred. An
    /// inline illustration (<c>⇒</c> inside a line of running text) is not an outcome line and is left alone. The
    /// Constitution must hold at least one program; the index need not hold any.
    /// </summary>
    private static IEnumerable<ConstitutionFinding> CheckExamples(ConstitutionDocument constitution, ConstitutionIndex index)
        => CheckExamples(constitution.Text, line => constitution.LawAt(line)?.Id, requirePrograms: true)
            .Concat(CheckExamples(index.Text, index.EntryIdAt, requirePrograms: false));

    private static IReadOnlyList<ConstitutionFinding> CheckExamples(MarkdownLines lines, Func<int, string?> lawAt, bool requirePrograms)
    {
        var findings = new List<ConstitutionFinding>();
        var programCloses = new HashSet<int>();

        void Report(int index, string problem, string expected, string actual)
            => findings.Add(new ConstitutionFinding(lines.File, index + 1, lawAt(index), problem, expected, actual));

        foreach (var fence in lines.Fences)
        {
            if (!fence.Terminated)
                continue;

            if (fence.Info.Length == 0)
            {
                Report(fence.OpenIndex, ConstitutionProblem.FenceWithoutLanguage, "```katlang with an outcome, or the language of the block", "```");
                continue;
            }

            if (!Regex.IsMatch(fence.Info, @"^katlang(?:\s|$)", RegexOptions.CultureInvariant))
                continue;

            programCloses.Add(fence.CloseIndex);
            var next = fence.CloseIndex + 1;
            if (next >= lines.Count || !lines.IsProse(next) || !OutcomeLinePattern.IsMatch(lines[next]))
            {
                Report(
                    fence.CloseIndex,
                    ConstitutionProblem.ProgramWithoutOutcome,
                    "⇒ and the outcome on the line after the closing fence",
                    next >= lines.Count ? "the end of the document" : string.IsNullOrWhiteSpace(lines[next]) ? "a blank line" : Shorten(lines[next]));
            }
            else if (!FilledOutcomePattern.IsMatch(lines[next]))
            {
                Report(next, ConstitutionProblem.EmptyOutcome, "an outcome after ⇒", lines[next]);
            }
        }

        for (var index = 0; index < lines.Count; index++)
        {
            if (!lines.IsProse(index) || !OutcomeLinePattern.IsMatch(lines[index]))
                continue;

            var above = index - 1;
            if (above >= 0 && programCloses.Contains(above))
                continue;

            if (above >= 0 && lines.IsProse(above) && OutcomeLinePattern.IsMatch(lines[above]))
                Report(index, ConstitutionProblem.DuplicateOutcome, "one outcome per program", Shorten(lines[index]));
            else
                Report(index, ConstitutionProblem.OrphanOutcome, "a fenced katlang program directly above", Shorten(lines[index]));
        }

        if (requirePrograms && programCloses.Count == 0)
            findings.Add(new ConstitutionFinding(lines.File, 1, null, ConstitutionProblem.EmptyInventory, "at least one fenced katlang program", "none"));

        return findings;
    }

    /// <summary>
    /// Two regressions of the history relocation. Dated change notes stay in the review log: the introduction of
    /// either document (everything before its first family heading) holds no block quote that opens with a bold lead
    /// carrying an ISO date, the distinctive form the former notes had. A date in an example, in a link or in running
    /// text is legal. Look for repeated index entries even if a table or the linked index is pasted after the
    /// final law. A single navigation link and ordinary cross-references in the body of a law are legal.
    /// </summary>
    private static IReadOnlyList<ConstitutionFinding> CheckHistoryAndSingleIndex(ConstitutionDocument constitution, ConstitutionIndex index)
    {
        var findings = new List<ConstitutionFinding>();
        AddDatedChangeNotes(constitution.Text, constitution.IntroductionEnd, findings);
        AddDatedChangeNotes(index.Text, index.IntroductionEnd, findings);

        var lines = constitution.Text;
        var count = 0;
        var first = -1;
        var indexTable = false;
        for (var line = 0; line < lines.Count; line++)
        {
            if (!lines.IsProse(line))
                continue;

            var masked = MaskCodeSpans(lines[line]);
            var outsideLaw = constitution.LawAt(line) is null;
            if (!masked.StartsWith('|'))
                indexTable = false;
            else if (masked.StartsWith("| Law | Statement |", StringComparison.Ordinal))
                indexTable = true;

            var listEntry = IndexListItemPattern.IsMatch(masked)
                && (outsideLaw || masked.StartsWith("- **[", StringComparison.Ordinal));
            var tableEntry = (outsideLaw || indexTable) && IndexTableRowPattern.IsMatch(masked);
            if (!listEntry && !tableEntry)
                continue;

            count++;
            if (first < 0)
                first = line;
        }

        if (count > 1)
        {
            findings.Add(new ConstitutionFinding(
                lines.File,
                first + 1,
                null,
                ConstitutionProblem.SecondIndex,
                $"the one linked index in {index.Text.File} and a short navigation link here",
                $"{count} index-shaped line(s), the first: {Shorten(lines[first])}"));
        }

        return findings;
    }

    /// <summary>
    /// Relative links of the Constitution, index and reading guide. A path is resolved against their directory by the
    /// analysis's <see cref="ConstitutionLinkResolver"/>; a link with a scheme (<c>https:</c>) is outside the scan. A
    /// fragment is resolved when its target is the reading document or another Markdown file: it must be an explicit
    /// <c>&lt;a id&gt;</c> anchor or the slug of a heading there (<see cref="HeadingSlug"/>).
    /// <para>
    /// Limits of fragment coverage: the slug rule approximates the renderer's, and a heading whose text carries
    /// emphasis underscores, or a setext heading, is not covered; a fragment on a file that is not Markdown is not
    /// interpreted (only the file must exist); reference-style definitions are reported rather than followed; links
    /// from elsewhere in the repository are checked only for destinations ending in constitution.md#fragment.
    /// </para>
    /// </summary>
    private static IEnumerable<ConstitutionFinding> CheckLinks(StructuralInputs inputs)
    {
        var findings = CheckLinks(inputs.Constitution.Text, inputs.Links, line => inputs.Constitution.LawAt(line)?.Id)
            .Concat(CheckLinks(inputs.Index.Text, inputs.Links, inputs.Index.EntryIdAt));
        if (inputs.Guide is { } guide)
            findings = findings.Concat(guide.Findings).Concat(CheckLinks(guide, inputs.Links, static _ => null));

        var fragments = inputs.Links.FragmentsOf(inputs.Constitution.Text);
        return findings.Concat(inputs.OtherDocuments.SelectMany(lines => CheckIncomingLinks(lines, fragments)));
    }

    private static IEnumerable<ConstitutionFinding> CheckIncomingLinks(MarkdownLines lines, HashSet<string> fragments)
    {
        for (var index = 0; index < lines.Count; index++)
        {
            if (!lines.IsProse(index) || !lines[index].Contains(ConstitutionFile + "#", StringComparison.Ordinal))
                continue;

            var masked = MaskCodeSpans(lines[index]);
            foreach (Match link in LinkPattern.Matches(masked).Concat(ReferenceDefinitionPattern.Matches(masked)))
            {
                var destination = link.Groups["destination"].Value;
                var hash = destination.IndexOf('#');
                if (hash < 0 || IsExternal(destination))
                    continue;

                var path = Uri.UnescapeDataString(destination[..hash]);
                if (path != ConstitutionFile && !path.EndsWith("/" + ConstitutionFile, StringComparison.Ordinal))
                    continue;

                var target = Path.Combine(Path.GetDirectoryName(lines.File)!, path);
                if (Path.GetRelativePath(ConstitutionDirectory, target) != ConstitutionFile)
                    yield return new(lines.File, index + 1, null, ConstitutionProblem.MissingLinkTarget, ConstitutionDirectory + "/" + ConstitutionFile, path);
                else if (!fragments.Contains(Uri.UnescapeDataString(destination[(hash + 1)..])))
                    yield return new(lines.File, index + 1, null, ConstitutionProblem.BrokenFragment, "an anchor or heading of constitution.md", destination);
            }
        }
    }

    private static IReadOnlyList<ConstitutionFinding> CheckLinks(MarkdownLines lines, LinkTargets targets, Func<int, string?> lawAt)
    {
        var findings = new List<ConstitutionFinding>();
        var ownFragments = targets.FragmentsOf(lines);
        var relativeLinks = 0;

        for (var index = 0; index < lines.Count; index++)
        {
            if (!lines.IsProse(index))
                continue;

            // Inline code is masked first: `A[0](1)` is KatLang, not a link.
            var masked = MaskCodeSpans(lines[index]);
            var lawId = lawAt(index);
            var definition = ReferenceDefinitionPattern.Match(masked);
            if (definition.Success && !IsExternal(definition.Groups["destination"].Value))
            {
                findings.Add(new ConstitutionFinding(
                    lines.File,
                    index + 1,
                    lawId,
                    ConstitutionProblem.ReferenceLinkDefinition,
                    "an inline link",
                    Shorten(lines[index])));
            }

            foreach (Match link in LinkPattern.Matches(masked))
            {
                var destination = link.Groups["destination"].Value;
                if (IsExternal(destination))
                    continue;

                relativeLinks++;
                var hash = destination.IndexOf('#');
                var path = hash < 0 ? destination : destination[..hash];
                var fragment = hash < 0 ? null : Uri.UnescapeDataString(destination[(hash + 1)..]);

                var label = link.Groups["text"].Value.Trim();
                if (label.Length > 4 && label.StartsWith("**", StringComparison.Ordinal) && label.EndsWith("**", StringComparison.Ordinal))
                    label = label[2..^2];

                var targetsConstitution = path == ConstitutionFile || (path.Length == 0 && lines.File == ConstitutionFile);
                if ((targetsConstitution || fragment?.StartsWith("law-", StringComparison.Ordinal) == true)
                    && WholeLawId.IsMatch(label)
                    && fragment != "law-" + label.ToLowerInvariant())
                {
                    findings.Add(new ConstitutionFinding(
                        lines.File,
                        index + 1,
                        lawId,
                        ConstitutionProblem.LinkTextNamesAnotherLaw,
                        "law-" + label.ToLowerInvariant(),
                        fragment ?? "(no fragment)"));
                }

                HashSet<string>? fragments;
                if (path.Length == 0)
                {
                    if (string.IsNullOrEmpty(fragment))
                    {
                        findings.Add(new ConstitutionFinding(lines.File, index + 1, lawId, ConstitutionProblem.EmptyLink, "a path or a fragment", destination));
                        continue;
                    }

                    fragments = ownFragments;
                }
                else
                {
                    if (!targets.TryResolve(Uri.UnescapeDataString(path), out fragments))
                    {
                        findings.Add(new ConstitutionFinding(
                            lines.File,
                            index + 1,
                            lawId,
                            ConstitutionProblem.MissingLinkTarget,
                            "an existing file or directory, by a path relative to the document",
                            path));
                        continue;
                    }

                    if (string.IsNullOrEmpty(fragment) || fragments is null)
                        continue;
                }

                if (!fragments.Contains(fragment))
                {
                    findings.Add(new ConstitutionFinding(
                        lines.File,
                        index + 1,
                        lawId,
                        ConstitutionProblem.BrokenFragment,
                        path.Length == 0 ? "an anchor or heading of this document" : $"an anchor or heading of {path}",
                        "#" + fragment));
                }
            }
        }

        if (relativeLinks == 0)
            findings.Add(new ConstitutionFinding(lines.File, 1, null, ConstitutionProblem.EmptyInventory, "at least one relative link", "none"));

        return findings;
    }

    private static bool IsExternal(string destination)
        => SchemePattern.IsMatch(destination) || destination.StartsWith("//", StringComparison.Ordinal);

    /// <summary>
    /// What the relative links of one analysis lead to. A path is resolved once, whichever document writes it, and a
    /// Markdown text is read for its fragments once: a target whose text is one of the reading documents answers
    /// with the fragments of that document as the analysis read it. Nothing here outlives its analysis.
    /// </summary>
    private sealed class LinkTargets
    {
        private readonly ConstitutionLinkResolver _resolveLink;
        private readonly (string Text, MarkdownLines Lines, HashSet<string> Fragments)[] _readingDocuments;

        // A path that leads nowhere is kept too, so the resolver is asked once. A directory and a file that is not
        // Markdown exist and have no fragments to resolve.
        private readonly Dictionary<string, (bool Exists, HashSet<string>? Fragments)> _targets = new(StringComparer.Ordinal);

        public LinkTargets(ConstitutionLinkResolver resolveLink, IEnumerable<(string Text, MarkdownLines Lines)> readingDocuments)
        {
            _resolveLink = resolveLink;
            _readingDocuments = [.. readingDocuments.Select(static document => (document.Text, document.Lines, Fragments(document.Lines)))];
        }

        /// <summary>The fragments of one of the reading documents.</summary>
        public HashSet<string> FragmentsOf(MarkdownLines lines)
            => _readingDocuments.First(document => ReferenceEquals(document.Lines, lines)).Fragments;

        /// <summary>
        /// Resolves a path written in a link, and returns <c>false</c> when nothing exists there. A rooted path is
        /// never resolved. <paramref name="fragments"/> is <c>null</c> for a target in which no fragment can be resolved.
        /// </summary>
        public bool TryResolve(string relativePath, out HashSet<string>? fragments)
        {
            if (!_targets.TryGetValue(relativePath, out var known))
            {
                var target = relativePath.StartsWith('/') ? null : _resolveLink(relativePath);
                known = (target is not null, target?.MarkdownText is { } markdown ? FragmentsOfText(relativePath, markdown) : null);
                _targets[relativePath] = known;
            }

            fragments = known.Fragments;
            return known.Exists;
        }

        // The fragments of a text depend on the text alone, so equal text has the fragments already read.
        private HashSet<string> FragmentsOfText(string relativePath, string text)
        {
            foreach (var document in _readingDocuments)
            {
                if (document.Text == text)
                    return document.Fragments;
            }

            return Fragments(MarkdownLines.Read(relativePath, text));
        }
    }

    /// <summary>
    /// The wording guard of VAL-08, kept apart from the structural analysis: it reads a Constitution that is already
    /// parsed, and <see cref="Analyze"/> does not run it. It guards one known regression, the reading of
    /// <c>ArityMismatch</c> as a cardinality error only, which NEED-04 superseded. It establishes four facts and
    /// nothing else:
    /// <list type="number">
    ///   <item>VAL-08 and NEED-04 are active laws. A missing or retired one is reported, never skipped.</item>
    ///   <item>No rule or qualification clause of VAL-08 has the shape of a superseded cardinality-only statement
    ///   (<see cref="StaleArityShape"/>), wrapped prose and quotation variants included. The finding keeps the line
    ///   the clause starts on. Examples, outcome lines, fenced code, inline code and other laws are not scanned.</item>
    ///   <item>A rule or qualification clause of VAL-08 refers to NEED-04 explicitly: by the plain identifier, as in
    ///   <c>(NEED-04)</c>, or by a link to its anchor, <c>#law-need-04</c>.</item>
    ///   <item>A rule or qualification clause of NEED-04 names the public error identifier <c>ArityMismatch</c>.</item>
    /// </list>
    /// The guard checks references and known obsolete phrases. It cannot establish the meaning of either law.
    /// The executable evidence is the
    /// <c>unequal-values</c> case of <c>RepeatedNameConstraintTests</c>
    /// (<c>dotnet/tests/KatLang.Tests/RepeatedNameConstraintTests.cs</c>), where <c>P(x, x) = x</c> followed by
    /// <c>P(7, 8)</c> gives <c>ArityMismatch</c>. Whether the two laws describe that behavior correctly
    /// is for the reviewer. Nothing is evaluated here.
    /// </summary>
    public static IReadOnlyList<ConstitutionFinding> CheckRepeatedNameArityWording(ConstitutionDocument constitution)
    {
        var lines = constitution.Text;
        var findings = new List<ConstitutionFinding>();
        constitution.LawsById.TryGetValue("VAL-08", out var val08);
        constitution.LawsById.TryGetValue("NEED-04", out var need04);
        foreach (var (id, law) in new[] { ("VAL-08", val08), ("NEED-04", need04) })
        {
            if (law is null || law.IsRetired)
                findings.Add(new ConstitutionFinding(lines.File, law is null ? 1 : law.HeadingIndex + 1, id,
                    ConstitutionProblem.WordingCheckLawMissing, "an active law", law is null ? "none" : law.Title));
        }

        if (val08 is null || need04 is null || val08.IsRetired || need04.IsRetired)
            return findings;

        if (!RuleClauses(lines, need04).Any(static clause => ArityMismatchIdentifier.IsMatch(LinkPattern.Replace(clause.Text, "${text}"))))
        {
            findings.Add(new ConstitutionFinding(lines.File, need04.HeadingIndex + 1, need04.Id,
                ConstitutionProblem.Need04WithoutArityMismatch, "the public error identifier ArityMismatch in the rule or qualifications of NEED-04",
                "none: review VAL-08 and this check together"));
        }

        var refersToNeed04 = false;
        foreach (var (index, text, original) in RuleClauses(lines, val08))
        {
            refersToNeed04 |= RefersToNeed04(text);
            if (StaleArityShape.IsMatch(text))
            {
                findings.Add(new ConstitutionFinding(lines.File, index + 1, val08.Id,
                    ConstitutionProblem.ArityWithoutRepeatedNameCase, "cardinality and the repeated-name case of NEED-04",
                    Shorten(original)));
            }
        }

        if (!refersToNeed04)
        {
            findings.Add(new ConstitutionFinding(lines.File, val08.HeadingIndex + 1, val08.Id,
                ConstitutionProblem.Val08WithoutNeed04Reference, "NEED-04, or a link to #law-need-04, in the rule or qualifications of VAL-08", "none"));
        }

        return findings;
    }

    // Only prose outside a link can give a plain reference. For a link, its destination decides.
    private static bool RefersToNeed04(string maskedClause)
        => Need04Identifier.IsMatch(LinkPattern.Replace(maskedClause, " "))
            || LinkPattern.Matches(maskedClause).Any(static link =>
            {
                var destination = link.Groups["destination"].Value;
                return destination == Need04Anchor || destination == ConstitutionFile + Need04Anchor
                    || destination == "./" + ConstitutionFile + Need04Anchor;
            });

    // The rule and the qualifications of a law, as clauses: everything before **Examples** or **Related laws**.
    // Join wrapped prose within a clause. Keep the error name when written as code, but ignore illustrations.
    private static IEnumerable<(int Index, string Text, string Original)> RuleClauses(MarkdownLines lines, ConstitutionLaw law)
    {
        var end = law.Labels.FirstOrDefault(label => label.Text is "**Examples**" or "**Related laws**")?.Index ?? law.BodyEnd;
        bool IsClauseLine(int line)
            => lines.IsProse(line) && !lines.IsBlank(line) && !OutcomeLinePattern.IsMatch(lines[line])
                && !law.Labels.Any(label => label.Index == line);

        for (var index = law.RuleStart; index < end; index++)
        {
            if (!IsClauseLine(index))
                continue;

            var start = index;
            var text = lines[index].Trim();
            while (index + 1 < end && IsClauseLine(index + 1)
                && !lines[index + 1].TrimStart().StartsWith("- ", StringComparison.Ordinal))
            {
                text += " " + lines[++index].Trim();
            }

            yield return (start, MaskCodeSpans(text.Replace("`ArityMismatch`", "ArityMismatch", StringComparison.Ordinal)), text);
        }
    }

    /// <summary>By document (the Constitution, then its index, then any other), line, problem and actual value.</summary>
    public static IReadOnlyList<ConstitutionFinding> InStableOrder(IEnumerable<ConstitutionFinding> findings)
        => Array.AsReadOnly(findings
            .OrderBy(static finding => finding.File == ConstitutionFile ? 0 : finding.File == IndexFile ? 1 : 2)
            .ThenBy(static finding => finding.File, StringComparer.Ordinal)
            .ThenBy(static finding => finding.Line)
            .ThenBy(static finding => finding.Problem, StringComparer.Ordinal)
            .ThenBy(static finding => finding.Actual, StringComparer.Ordinal)
            .ToArray());

    /// <summary>
    /// Replaces every inline code span, delimiters included, with a placeholder of the same length, so that a link, a
    /// marker or an anchor is looked for in prose only and positions still match the original line. A span opens with
    /// a run of backticks and closes with the next run of the same length on the line; an unmatched run is literal.
    /// </summary>
    public static string MaskCodeSpans(string line)
    {
        if (!line.Contains('`'))
            return line;

        var characters = line.ToCharArray();
        var index = 0;
        while (index < characters.Length)
        {
            if (characters[index] != '`')
            {
                index++;
                continue;
            }

            var runStart = index;
            while (index < characters.Length && characters[index] == '`')
                index++;

            var runLength = index - runStart;
            var close = -1;
            var scan = index;
            while (scan < characters.Length && close < 0)
            {
                if (characters[scan] != '`')
                {
                    scan++;
                    continue;
                }

                var candidate = scan;
                while (scan < characters.Length && characters[scan] == '`')
                    scan++;

                if (scan - candidate == runLength)
                    close = candidate;
            }

            if (close < 0)
                continue;

            for (var masked = runStart; masked < close + runLength; masked++)
                characters[masked] = CodeMask;

            index = close + runLength;
        }

        return new string(characters);
    }

    /// <summary>
    /// The fragment a renderer gives a heading, approximated: links keep their text, HTML tags are dropped, the text
    /// is lowercased, every character that is not a letter, a number, a hyphen, an underscore or a space is removed,
    /// and each space becomes a hyphen. <c>NEED-04 — Ordered pattern inspection</c> gives
    /// <c>need-04--ordered-pattern-inspection</c>.
    /// </summary>
    public static string HeadingSlug(string headingText)
    {
        var text = InlineLinkPattern.Replace(headingText, "${text}");
        text = HtmlTagPattern.Replace(text, string.Empty).Trim().ToLowerInvariant();
        var slug = new StringBuilder(text.Length);
        foreach (var character in text)
        {
            if (character == ' ')
                slug.Append('-');
            else if (char.IsLetter(character) || char.IsNumber(character) || character is '-' or '_')
                slug.Append(character);
        }

        return slug.ToString();
    }

    /// <summary>
    /// The fragments a Markdown text answers to: its explicit <c>&lt;a id&gt;</c> and <c>&lt;a name&gt;</c> anchors
    /// and the slugs of its ATX headings, a repeated slug numbered <c>-1</c>, <c>-2</c> as the renderer numbers it.
    /// </summary>
    public static HashSet<string> Fragments(MarkdownLines lines)
    {
        var fragments = new HashSet<string>(StringComparer.Ordinal);
        var seen = new Dictionary<string, int>(StringComparer.Ordinal);
        for (var index = 0; index < lines.Count; index++)
        {
            if (!lines.IsProse(index))
                continue;

            foreach (Match anchor in ExplicitAnchorPattern.Matches(MaskCodeSpans(lines[index])))
                fragments.Add(anchor.Groups["id"].Value);

            var heading = AtxHeadingPattern.Match(lines[index]);
            if (!heading.Success)
                continue;

            var slug = HeadingSlug(heading.Groups["text"].Value);
            if (seen.TryGetValue(slug, out var repeats))
            {
                repeats++;
                seen[slug] = repeats;
                fragments.Add($"{slug}-{repeats}");
            }
            else
            {
                seen[slug] = 0;
                fragments.Add(slug);
            }
        }

        return fragments;
    }

    /// <summary>The first item of each key, in the order given. A repeated key is reported by the reader, not here.</summary>
    public static Dictionary<string, T> FirstBy<T>(IEnumerable<T> items, Func<T, string> key)
    {
        var first = new Dictionary<string, T>(StringComparer.Ordinal);
        foreach (var item in items)
            first.TryAdd(key(item), item);

        return first;
    }

    public static string Shorten(string text, int limit = 160)
        => text.Length <= limit ? text : text[..limit] + "…";

    /// <summary>
    /// One dimension of an entry against its law: <paramref name="dimension"/> is <c>scope</c> or <c>Open</c>, and a
    /// missing, an extra and a different suffix are three problems.
    /// </summary>
    private static void AddMarkerDifference(
        List<ConstitutionFinding> findings,
        string indexFile,
        ConstitutionIndexEntry entry,
        string? expected,
        string? actual,
        string dimension)
    {
        if (expected == actual)
            return;

        var problem = actual is null
            ? ConstitutionProblem.MissingMarker
            : expected is null
                ? ConstitutionProblem.UnexpectedMarker
                : ConstitutionProblem.MarkerMismatch;
        findings.Add(new ConstitutionFinding(
            indexFile,
            entry.Index + 1,
            entry.Id,
            problem,
            MarkerText(expected, dimension),
            MarkerText(actual, dimension)));
    }

    private static string MarkerText(string? marker, string dimension)
        => marker is null ? $"no {dimension} marker" : $"*({marker})*";

    private static void AddDatedChangeNotes(MarkdownLines lines, int introductionEnd, List<ConstitutionFinding> findings)
    {
        for (var index = 0; index < introductionEnd; index++)
        {
            if (!lines.IsProse(index))
                continue;

            var note = DatedNotePattern.Match(MaskCodeSpans(lines[index]));
            if (!note.Success)
                continue;

            var lead = note.Groups["lead"].Value;
            var leadEnd = lead.IndexOf("**", StringComparison.Ordinal);
            if (leadEnd >= 0)
                lead = lead[..leadEnd];

            if (IsoDatePattern.IsMatch(InlineLinkPattern.Replace(lead, string.Empty)))
            {
                findings.Add(new ConstitutionFinding(
                    lines.File,
                    index + 1,
                    null,
                    ConstitutionProblem.DatedChangeNote,
                    "dated change notes in constitution-review-log.md",
                    Shorten(lines[index])));
            }
        }
    }
}
