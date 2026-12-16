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
    public const string SeveralNotes = "law carries more than one law-level note";
    public const string MisplacedNote = "law-level note is not directly under the heading";
    public const string ActiveLawWithoutRule = "active law states no rule";
    public const string MalformedSectionLabel = "section label is not in its exact form";
    public const string RepeatedSection = "section label is repeated";
    public const string SectionOrder = "section is out of order";
    public const string EmptySection = "section is empty";
    public const string MalformedIndexEntry = "line under a family is not an index entry";
    public const string EntryOutsideFamily = "index entry precedes every family heading";
    public const string MalformedMarker = "index marker is malformed";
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
    public const string OpenNoteNamesSeveralQuestions = "Open note names more than one question";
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
    public const string WordingCheckLawMissing = "law read by the wording check is missing";
    public const string RepeatedNamePremiseMissing = "NEED-04 no longer states the premise VAL-08 restates";
    public const string ArityWithoutRepeatedNameCase = "VAL-08 reads ArityMismatch as cardinality without the repeated-name case";
    public const string ArityQualificationMissing = "VAL-08 omits NEED-04's repeated-name case of ArityMismatch";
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

    /// <summary><c>*Open: question*</c>.</summary>
    Open,
}

/// <summary>A law-level note: the italic paragraph directly under a law heading. <see cref="Text"/> has no asterisks.</summary>
internal sealed record ConstitutionNote(ConstitutionNoteKind Kind, string Text, int Index);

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

    public List<ConstitutionNote> Notes { get; } = [];

    /// <summary>The first line after the law-level notes.</summary>
    public int RuleStart { get; set; }

    /// <summary>The <c>**Qualifications**</c>, <c>**Examples**</c> and <c>**Related laws**</c> labels, in document order.</summary>
    public List<ConstitutionSectionLabel> Labels { get; } = [];

    public ConstitutionNote? Note => Notes.Count > 0 ? Notes[0] : null;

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
    private static readonly Regex WholeLawNotePattern = new(@"^C#-only by design(?:\.|: \S.*)$", RegexOptions.CultureInvariant);
    private static readonly Regex PartialNotePattern = new(@"^C#-only (?:in|for) \S.*$", RegexOptions.CultureInvariant);
    private static readonly Regex OpenNotePattern = new(@"^Open: \S.*$", RegexOptions.CultureInvariant);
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
        // Law-level notes: the italic paragraphs directly under the heading that begin with C#-only or Open.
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

            var note = ReadNote(line, index);
            if (note is null)
            {
                report(
                    index,
                    law.Id,
                    ConstitutionProblem.MalformedNote,
                    "*C#-only by design.*, *C#-only by design: reason.*, *C#-only in|for part.* or *Open: question.*",
                    ConstitutionConsistency.Shorten(line));
            }
            else
            {
                law.Notes.Add(note);
            }

            index++;
        }

        law.RuleStart = index;
        if (law.Notes.Count > 1)
            report(law.Notes[1].Index, law.Id, ConstitutionProblem.SeveralNotes, "one law-level note", $"{law.Notes.Count} notes");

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
            else if (NoteStartPattern.IsMatch(line) && line.EndsWith('*'))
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

    /// <summary>
    /// Reads a line that begins like a law-level note. The note is one italic span that fills its line, in one of the
    /// three accepted forms; anything else is malformed and gives <c>null</c>.
    /// </summary>
    private static ConstitutionNote? ReadNote(string line, int index)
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
        if (OpenNotePattern.IsMatch(text))
            return new ConstitutionNote(ConstitutionNoteKind.Open, text, index);

        return null;
    }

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

/// <summary>One entry of the index: <c>- **[ID](constitution.md#law-id)** Title *(marker)*</c>.</summary>
internal sealed class ConstitutionIndexEntry(string id, string target, string title, string? marker, int index, ConstitutionFamily family)
{
    public string Id { get; } = id;

    public string Target { get; } = target;

    /// <summary>The Markdown title as written, without the status suffix.</summary>
    public string Title { get; } = title;

    /// <summary>The status suffix without its <c>*(</c> and <c>)*</c>, or <c>null</c> for a Current law.</summary>
    public string? Marker { get; } = marker;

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
    private static readonly Regex KnownMarkerPattern = new(@"^(?:C#-only(?:: \S.*)?|Open(?: Q-[0-9]+)?)$", RegexOptions.CultureInvariant);
    private static readonly Regex UnmarkedStatusPattern = new(
        @"\(\s*(?:C#-only|Open)\b[^()]*\)\*?$",
        RegexOptions.CultureInvariant | RegexOptions.IgnoreCase);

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

            // The status suffix is found on the text with inline code masked, so `(E*)*` in a title is never a marker.
            var split = TitleAndMarkersPattern.Match(ConstitutionConsistency.MaskCodeSpans(rest));
            var title = rest[..split.Groups["title"].Length];
            var markers = MarkerPattern.Matches(split.Groups["markers"].Value).Select(static match => match.Groups["text"].Value).ToList();
            string? marker = null;
            if (markers.Count > 1)
                Report(index, id, ConstitutionProblem.MalformedMarker, "one marker per entry", split.Groups["markers"].Value.Trim());

            foreach (var candidate in markers)
            {
                if (KnownMarkerPattern.IsMatch(candidate))
                    marker ??= candidate;
                else
                    Report(index, id, ConstitutionProblem.MalformedMarker, "*(C#-only)*, *(C#-only: scope)*, *(Open)* or *(Open Q-n)*", $"*({candidate})*");
            }

            if (UnmarkedStatusPattern.IsMatch(ConstitutionConsistency.MaskCodeSpans(title)))
                Report(index, id, ConstitutionProblem.MalformedMarker, "a marker written *(…)* after the title", title);

            entries.Add(new ConstitutionIndexEntry(id, entry.Groups["target"].Value, title, marker, index, families[^1]));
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
/// The exceptions to the rule that an index marker is derived from the law-level note alone. Every other law is
/// subject to the general checks, and an exception that no longer applies is itself reported.
/// </summary>
internal sealed record ConstitutionMarkerExceptions(
    IReadOnlyDictionary<string, string> RetiredIndexMarkers,
    IReadOnlyDictionary<string, ConstitutionPartialScope> PartialScopes)
{
    /// <summary>
    /// The exceptions of the live documents.
    /// <list type="bullet">
    ///   <item><b>ALG-04, LOOP-04.</b> A retired stub is one heading line and carries no note, yet the index keeps
    ///   the <c>*(C#-only)*</c> label these two laws had when they were merged. The label is index-only.</item>
    ///   <item><b>VAL-11, OP-05, OP-12, OP-13, OP-14.</b> The note names the part of the law that has no Lean
    ///   counterpart (<c>*C#-only in its representation clauses: …*</c>, <c>*C#-only for …*</c>). The index keeps the
    ///   plain <c>*(C#-only)*</c>; the note must go on naming a part, because <c>*C#-only by design.*</c> would claim
    ///   the whole law.</item>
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
            ["OP-05"] = new ConstitutionPartialScope("C#-only", null),
            ["OP-12"] = new ConstitutionPartialScope("C#-only", null),
            ["OP-13"] = new ConstitutionPartialScope("C#-only", null),
            ["OP-14"] = new ConstitutionPartialScope("C#-only", null),
            ["LOOP-05"] = new ConstitutionPartialScope("C#-only: non-integral count rejection", "non-integral count"),
        });
}

/// <summary>
/// The consistency checks of the KatLang Semantic Constitution (<c>docs/constitution/constitution.md</c>) and its law
/// index (<c>constitution-summary.md</c>). Every check takes text and returns findings; none reads a file, runs a
/// program or rewrites anything. <see cref="ConstitutionConsistencyTests"/> runs them on the two real documents and
/// on in-memory fixtures.
/// <para>
/// The checks compare structure. They cannot tell whether a rule, a qualification or an outcome is right: a law
/// removed from both documents, a qualification narrowed without authority and a plausible but wrong outcome all
/// pass, and are for the reviewer.
/// </para>
/// </summary>
internal static class ConstitutionConsistency
{
    public const string ConstitutionFile = "constitution.md";
    public const string IndexFile = "constitution-summary.md";

    /// <summary>A law identifier: <c>VAL-01</c>, <c>CR-1</c>, <c>FORMAL-08</c>. Families do not follow from it (REF holds CR laws, CALL holds PAR laws).</summary>
    public const string LawIdPattern = "[A-Z]+-[0-9]+";

    // Keep an identifiable law in the diagnostic even when its heading or link failed the strict parser.
    private static readonly Regex LeadingId = new($@"^(?:### |- )\**\[?(?<id>{LawIdPattern})\b", RegexOptions.CultureInvariant);

    public static string? LeadingLawId(string line)
        => LeadingId.Match(line) is { Success: true } match ? match.Groups["id"].Value : null;

    private const char CodeMask = '\u0001';

    private static readonly Regex OutcomeLinePattern = new(@"^\s*⇒", RegexOptions.CultureInvariant);
    private static readonly Regex FilledOutcomePattern = new(@"^\s*⇒\s*\S", RegexOptions.CultureInvariant);
    private static readonly Regex QuestionPattern = new(@"\bQ-[0-9]+\b", RegexOptions.CultureInvariant);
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
    private static readonly Regex UnequalPattern = new(@"\b(?:inequality|unequal|differ)\b", RegexOptions.CultureInvariant | RegexOptions.IgnoreCase);
    private static readonly Regex RepeatedNamePattern = new(@"\b(?:NEED-04|repeated[- ]name(?:s)?)\b", RegexOptions.CultureInvariant | RegexOptions.IgnoreCase);

    /// <summary>Every structural check of the two documents, in stable order.</summary>
    public static IReadOnlyList<ConstitutionFinding> CheckAll(
        string constitutionText,
        string indexText,
        ConstitutionMarkerExceptions exceptions,
        ConstitutionLinkResolver resolveLink)
    {
        var constitution = ConstitutionDocument.Read(ConstitutionFile, constitutionText);
        var index = ConstitutionIndex.Read(IndexFile, indexText);
        var findings = new List<ConstitutionFinding>();
        findings.AddRange(constitution.Findings);
        findings.AddRange(index.Findings);
        findings.AddRange(CheckLawsAgainstIndex(constitution, index));
        findings.AddRange(CheckMarkers(constitution, index, exceptions));
        findings.AddRange(CheckExamples(constitution, index));
        findings.AddRange(CheckHistoryAndSingleIndex(constitution, index));
        findings.AddRange(CheckLinks(constitution.Text, resolveLink, line => constitution.LawAt(line)?.Id));
        findings.AddRange(CheckLinks(index.Text, resolveLink, index.EntryIdAt));
        return InStableOrder(findings);
    }

    /// <summary>
    /// The laws and the index list the same families and laws, both ways: one entry per identifier, under the same
    /// family, in the same order, with the exact Markdown title and a link to the law's own anchor. The status suffix
    /// is compared separately, by <see cref="CheckMarkers"/>.
    /// </summary>
    public static IReadOnlyList<ConstitutionFinding> CheckLawsAgainstIndex(ConstitutionDocument constitution, ConstitutionIndex index)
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
    /// The status suffix of an index entry is derived from the law-level note of its law, never from a question that
    /// prose merely mentions: no note gives no marker, a C#-only note gives <c>*(C#-only)*</c>, and an Open note gives
    /// <c>*(Open)*</c> or, when the note names one question, <c>*(Open Q-n)*</c>. The exceptions are
    /// <paramref name="exceptions"/>.
    /// </summary>
    public static IReadOnlyList<ConstitutionFinding> CheckMarkers(
        ConstitutionDocument constitution,
        ConstitutionIndex index,
        ConstitutionMarkerExceptions exceptions)
    {
        var findings = new List<ConstitutionFinding>();
        var constitutionFile = constitution.Text.File;
        var indexFile = index.Text.File;

        foreach (var law in constitution.DistinctLaws)
        {
            string? expected = null;
            var note = law.Note;
            var partialScope = exceptions.PartialScopes.TryGetValue(law.Id, out var scope) ? scope : null;
            if (law.IsRetired)
            {
                expected = exceptions.RetiredIndexMarkers.TryGetValue(law.Id, out var kept) ? kept : null;
            }
            else if (note is not null && note.Kind == ConstitutionNoteKind.Open)
            {
                var questions = QuestionPattern.Matches(MaskCodeSpans(note.Text))
                    .Select(static match => match.Value)
                    .Distinct(StringComparer.Ordinal)
                    .OrderBy(static question => question, StringComparer.Ordinal)
                    .ToList();
                if (questions.Count > 1)
                {
                    findings.Add(new ConstitutionFinding(
                        constitutionFile,
                        note.Index + 1,
                        law.Id,
                        ConstitutionProblem.OpenNoteNamesSeveralQuestions,
                        "one question number, or none",
                        string.Join(", ", questions)));
                }

                expected = questions.Count == 1 ? "Open " + questions[0] : "Open";
            }
            else if (note is not null)
            {
                expected = partialScope is null ? "C#-only" : partialScope.IndexMarker;
                if (partialScope is null)
                {
                    if (note.Kind == ConstitutionNoteKind.PartialCSharpOnly)
                    {
                        findings.Add(new ConstitutionFinding(
                            constitutionFile,
                            note.Index + 1,
                            law.Id,
                            ConstitutionProblem.UnregisteredPartialScope,
                            "*C#-only by design…*, or the law registered as a partial scope",
                            $"*{note.Text}*"));
                    }
                }
                else
                {
                    // Only LOOP-05 states the part in the reason after "by design". For all the others,
                    // a whole-law note loses the scope even when it supplies a reason of its own.
                    if (partialScope.NotePhrase is null && note.Kind != ConstitutionNoteKind.PartialCSharpOnly)
                    {
                        findings.Add(new ConstitutionFinding(
                            constitutionFile,
                            note.Index + 1,
                            law.Id,
                            ConstitutionProblem.PartialScopeLost,
                            "a note that names the C#-only part of the law",
                            $"*{note.Text}*"));
                    }

                    if (partialScope.NotePhrase is { } phrase && !note.Text.Contains(phrase, StringComparison.Ordinal))
                    {
                        findings.Add(new ConstitutionFinding(
                            constitutionFile,
                            note.Index + 1,
                            law.Id,
                            ConstitutionProblem.PartialScopeLost,
                            $"a note that keeps '{phrase}'",
                            $"*{note.Text}*"));
                    }
                }
            }

            if (partialScope is not null && !law.IsRetired && (note is null || note.Kind == ConstitutionNoteKind.Open))
            {
                findings.Add(new ConstitutionFinding(
                    constitutionFile,
                    law.HeadingIndex + 1,
                    law.Id,
                    ConstitutionProblem.PartialScopeLost,
                    "a C#-only note that names the part of the law",
                    "no C#-only note"));
            }

            if (!index.EntriesById.TryGetValue(law.Id, out var entry) || expected == entry.Marker)
                continue;

            var problem = entry.Marker is null
                ? ConstitutionProblem.MissingMarker
                : expected is null
                    ? ConstitutionProblem.UnexpectedMarker
                    : ConstitutionProblem.MarkerMismatch;
            findings.Add(new ConstitutionFinding(indexFile, entry.Index + 1, law.Id, problem, MarkerText(expected), MarkerText(entry.Marker)));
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
    /// inline illustration (<c>⇒</c> inside a line of running text) is not an outcome line and is left alone.
    /// </summary>
    public static IEnumerable<ConstitutionFinding> CheckExamples(ConstitutionDocument constitution, ConstitutionIndex index)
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
    public static IReadOnlyList<ConstitutionFinding> CheckHistoryAndSingleIndex(ConstitutionDocument constitution, ConstitutionIndex index)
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
    /// Relative links of one reading document. A path is resolved against the document's directory by
    /// <paramref name="resolveLink"/>; a link with a scheme (<c>https:</c>) is outside the scan. A fragment is
    /// resolved when its target is this document or another Markdown file: it must be an explicit
    /// <c>&lt;a id&gt;</c> anchor or the slug of a heading there (<see cref="HeadingSlug"/>).
    /// <para>
    /// Limits of fragment coverage: the slug rule approximates the renderer's, and a heading whose text carries
    /// emphasis underscores, or a setext heading, is not covered; a fragment on a file that is not Markdown is not
    /// interpreted (only the file must exist); reference-style definitions are reported rather than followed; links
    /// from other documents into these two, and links inside the historical records, are not scanned.
    /// </para>
    /// </summary>
    public static IReadOnlyList<ConstitutionFinding> CheckLinks(MarkdownLines lines, ConstitutionLinkResolver resolveLink, Func<int, string?> lawAt)
    {
        var findings = new List<ConstitutionFinding>();
        var ownFragments = Fragments(lines);
        var targets = new Dictionary<string, HashSet<string>?>(StringComparer.Ordinal);
        var missing = new HashSet<string>(StringComparer.Ordinal);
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
                    var relativePath = Uri.UnescapeDataString(path);
                    if (!targets.TryGetValue(relativePath, out fragments) && !missing.Contains(relativePath))
                    {
                        var target = relativePath.StartsWith('/') ? null : resolveLink(relativePath);
                        if (target is null)
                            missing.Add(relativePath);
                        else
                            targets[relativePath] = fragments = target.MarkdownText is null ? null : Fragments(MarkdownLines.Read(relativePath, target.MarkdownText));
                    }

                    if (missing.Contains(relativePath))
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
    /// NEED-04 makes an unequal counted value of a repeated name an ordinary binding ArityMismatch.
    /// Check the premise and its restatement separately from the obsolete cardinality-only wording.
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

        if (!RuleClauses(lines, need04).Any(clause => clause.Text.Contains("ArityMismatch", StringComparison.Ordinal)
            && UnequalPattern.IsMatch(clause.Text)))
        {
            findings.Add(new ConstitutionFinding(lines.File, need04.HeadingIndex + 1, need04.Id,
                ConstitutionProblem.RepeatedNamePremiseMissing, "the unequal repeated value gives ArityMismatch",
                "none: review VAL-08 and this check together"));
        }

        var qualified = false;
        foreach (var (index, text, original) in RuleClauses(lines, val08))
        {
            if (text.Contains("ArityMismatch", StringComparison.Ordinal) && RepeatedNamePattern.IsMatch(text))
                qualified = true;

            if (StaleArityShape.IsMatch(text))
            {
                findings.Add(new ConstitutionFinding(lines.File, index + 1, val08.Id,
                    ConstitutionProblem.ArityWithoutRepeatedNameCase, "cardinality and the repeated-name case of NEED-04",
                    Shorten(original)));
            }
        }

        if (!qualified)
        {
            findings.Add(new ConstitutionFinding(lines.File, val08.HeadingIndex + 1, val08.Id,
                ConstitutionProblem.ArityQualificationMissing, "ArityMismatch tied to the repeated-name case of NEED-04", "none"));
        }

        return findings;
    }

    // Join wrapped prose within a clause. Keep the error name when written as code, but ignore illustrations.
    private static IEnumerable<(int Index, string Text, string Original)> RuleClauses(MarkdownLines lines, ConstitutionLaw law)
    {
        var end = law.Labels.FirstOrDefault(label => label.Text is "**Examples**" or "**Related laws**")?.Index ?? law.BodyEnd;
        for (var index = law.RuleStart; index < end; index++)
        {
            if (!lines.IsProse(index) || lines.IsBlank(index) || OutcomeLinePattern.IsMatch(lines[index]))
                continue;

            var start = index;
            var text = lines[index].Trim();
            while (index + 1 < end && lines.IsProse(index + 1) && !lines.IsBlank(index + 1)
                && !lines[index + 1].TrimStart().StartsWith("- ", StringComparison.Ordinal))
            {
                text += " " + lines[++index].Trim();
            }

            yield return (start, MaskCodeSpans(text.Replace("`ArityMismatch`", "ArityMismatch", StringComparison.Ordinal)), text);
        }
    }

    /// <summary>By document (the Constitution, then its index, then any other), line, problem and actual value.</summary>
    public static IReadOnlyList<ConstitutionFinding> InStableOrder(IEnumerable<ConstitutionFinding> findings)
        => findings
            .OrderBy(static finding => finding.File == ConstitutionFile ? 0 : finding.File == IndexFile ? 1 : 2)
            .ThenBy(static finding => finding.File, StringComparer.Ordinal)
            .ThenBy(static finding => finding.Line)
            .ThenBy(static finding => finding.Problem, StringComparer.Ordinal)
            .ThenBy(static finding => finding.Actual, StringComparer.Ordinal)
            .ToList();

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

    public static string Shorten(string text)
        => text.Length <= 160 ? text : text[..160] + "…";

    private static string MarkerText(string? marker)
        => marker is null ? "no marker" : $"*({marker})*";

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
