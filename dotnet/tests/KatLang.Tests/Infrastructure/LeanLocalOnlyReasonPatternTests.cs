using System.Text.RegularExpressions;

namespace KatLang.Tests.Infrastructure;

/// <summary>
/// THE OMITTED-REASON GUARD for Lean's <c>Error.localOnlyProperty</c> (task of 2026-12-07). Its fourth field, the
/// refusal's <c>LocalOnlyReason</c>, is DEFAULTED to <c>.exposure</c> so that every three-argument CONSTRUCTION keeps its
/// text and meaning. In a PATTERN Lean fills the omitted argument with the same default, so a three-argument pattern
/// matches only the <c>.exposure</c> reason: a wildcard match then silently stops seeing the two alias reuse refusals
/// (<c>.unnamedAliasReuse</c>, <c>.namedAliasReuse</c>), and nothing fails. This guard rejects such a pattern in every
/// maintained Lean source and in every C# emitter of Lean text. It is SCOPED to pattern positions: a construction keeps
/// its intentional default, and a pattern that names its reason (an explicit <c>.exposure</c> included) or writes
/// <c>..</c> is accepted.
/// <para>The maintained matches use <c>.localOnlyProperty</c> or a qualified constructor. Match arms and nested
/// patterns may span lines. The bare constructor declaration and tactic alternative names have no default to fill.</para>
/// </summary>
public class LeanLocalOnlyReasonPatternTests
{
    public enum SiteKind
    {
        /// <summary>A construction with three arguments: the intentional default reason.</summary>
        ConstructionDefault,

        /// <summary>A construction that names its reason.</summary>
        ConstructionExplicit,

        /// <summary>A pattern that names its reason (an explicit <c>.exposure</c> included).</summary>
        PatternExplicit,

        /// <summary>A pattern that writes <c>..</c>: every reason matches.</summary>
        PatternEllipsis,

        /// <summary>A pattern that omits the reason, which Lean fills with <c>.exposure</c>: REJECTED.</summary>
        PatternOmitted,
    }

    internal sealed record Site(string File, int Line, SiteKind Kind, int Arguments, string Text);

    private static readonly Regex Token = new(
        """
        "(?:\\.|[^"\\])*"|\.\.(?![\p{L}_])|\#[\p{L}_]+|@?\.?[\p{L}_][\p{L}\p{N}_'!?]*(?:\.[\p{L}_][\p{L}\p{N}_'!?]*)*|\d+|=>|:=|==|!=|<-|\|\||\|>\.|\|>|<\||&&|::|\+\+|\S
        """.Trim(),
        RegexOptions.CultureInvariant);

    private static readonly HashSet<string> ArgumentStops = new(StringComparer.Ordinal)
    {
        "=>", ",", ")", "]", "⟩", "}", "|", ":=", "=", "==", "!=", "≠", "&&", "||", "::", "++", "<|", "|>", "|>.",
        "with", "then", "else", "do", "at", "in", "if", "match", "fun", "let", "from",
    };

    // A line break written as `\n` inside a C# string literal: the Lean text's line ends there.
    private const char EmittedNewline = '\u001e';

    private static readonly HashSet<string> PatternStarters = new(StringComparer.Ordinal) { "|", "let", "fun", "matches" };

    // Keep independent declarations separate while permitting line breaks anywhere in a match arm.
    private static readonly Regex CommandStart = new(
        @"^\s*(?:(?:private|protected|partial|noncomputable|unsafe)\s+)*(?:def|theorem|example|abbrev|structure|inductive|namespace|end|#guard|#eval|#check)\b",
        RegexOptions.CultureInvariant);

    private static readonly HashSet<string> TermStops = new(StringComparer.Ordinal)
    {
        "=>", ":=", "=", "==", "!=", "≠", "<-", "←", "then", "else", "do", "return", "throw", "pure", "match", "if",
        "#guard", "#eval", "#check", "#print", "||", "&&", "<|", "|>", "|>.", "$",
    };

    private static readonly Dictionary<string, string> Closers = new(StringComparer.Ordinal)
    {
        ["("] = ")", ["["] = "]", ["⟨"] = "⟩", ["{"] = "}",
    };

    /// <summary>
    /// Every occurrence of a qualified <c>localOnlyProperty</c> in <paramref name="text"/>, classified: a Lean module
    /// (<paramref name="lean"/>), or C# source, whose string literals hold the Lean text it emits.
    /// </summary>
    internal static IReadOnlyList<Site> Scan(string file, string text, bool lean)
    {
        if (!text.Contains(".localOnlyProperty", StringComparison.Ordinal))
            return [];
        var normalized = text.ReplaceLineEndings("\n");
        var lines = MaskLeanCommentsAndStrings(lean ? normalized : CSharpStringContents(normalized)).Split('\n');
        var original = normalized.Split('\n');
        var sites = new List<Site>();
        var start = 0;
        var hasConstructor = false;
        for (var end = 0; end <= lines.Length; end++)
        {
            if (end == lines.Length || CommandStart.IsMatch(lines[end]))
            {
                if (hasConstructor)
                    ScanCommand(start, end);
                start = end;
                hasConstructor = false;
            }
            if (end < lines.Length)
                hasConstructor |= lines[end].Contains(".localOnlyProperty", StringComparison.Ordinal);
        }
        return sites;

        void ScanCommand(int firstLine, int endLine)
        {
            var tokens = new List<string>();
            var constructors = new List<(int Index, int Line)>();
            for (var line = firstLine; line < endLine; line++)
            {
                foreach (Match match in Token.Matches(lines[line].Replace(EmittedNewline, ' ')))
                {
                    if (IsConstructor(match.Value))
                        constructors.Add((tokens.Count, line));
                    tokens.Add(match.Value);
                }
            }
            foreach (var (index, line) in constructors)
            {
                var (arguments, ellipsis, next) = Arguments(tokens, index + 1);
                var pattern = next == "=>" || PrecededByPatternStarter(tokens, index);
                var kind = pattern
                    ? ellipsis ? SiteKind.PatternEllipsis : arguments >= 4 ? SiteKind.PatternExplicit : SiteKind.PatternOmitted
                    : arguments >= 4 ? SiteKind.ConstructionExplicit : SiteKind.ConstructionDefault;
                sites.Add(new Site(file, line + 1, kind, arguments, original[line].Trim()));
            }
        }
    }

    private static bool IsConstructor(string token) => token.EndsWith(".localOnlyProperty", StringComparison.Ordinal);

    private static (int Count, bool Ellipsis, string? Next) Arguments(List<string> tokens, int start)
    {
        var count = 0;
        var ellipsis = false;
        var j = start;
        while (j < tokens.Count)
        {
            var token = tokens[j];
            if (ArgumentStops.Contains(token))
                break;
            if (token == "..")
            {
                ellipsis = true;
                j++;
                continue;
            }
            if (Closers.TryGetValue(token, out _))
            {
                j = SkipGroup(tokens, j);
                count++;
                continue;
            }
            if (token[0] == '"' || char.IsLetterOrDigit(token[0]) || token[0] is '_' or '.' or '@')
            {
                count++;
                j++;
                continue;
            }
            break;
        }
        return (count, ellipsis, j < tokens.Count ? tokens[j] : null);
    }

    // Skip one grouped argument, including any nested argument patterns.
    private static int SkipGroup(List<string> tokens, int open)
    {
        var stack = new Stack<string>();
        for (var j = open; j < tokens.Count; j++)
        {
            if (Closers.TryGetValue(tokens[j], out var closer))
                stack.Push(closer);
            else if (stack.Count > 0 && tokens[j] == stack.Peek())
            {
                stack.Pop();
                if (stack.Count == 0)
                    return j + 1;
            }
        }
        return tokens.Count;
    }

    private static bool PrecededByPatternStarter(List<string> tokens, int index)
    {
        for (var k = index - 1; k >= 0; k--)
        {
            if (PatternStarters.Contains(tokens[k]))
                return true;
            if (TermStops.Contains(tokens[k]))
                return false;
        }
        return false;
    }

    /// <summary>
    /// Lean text with its comments blanked and its string literals reduced to <c>""</c>, line structure kept: a pattern
    /// quoted in a docstring or a string is no pattern of the module.
    /// </summary>
    internal static string MaskLeanCommentsAndStrings(string text)
    {
        var builder = new System.Text.StringBuilder(text.Length);
        var depth = 0;
        for (var i = 0; i < text.Length; i++)
        {
            var c = text[i];
            var next = i + 1 < text.Length ? text[i + 1] : '\0';
            if (depth > 0)
            {
                if (c == '/' && next == '-') { depth++; builder.Append("  "); i++; }
                else if (c == '-' && next == '/') { depth--; builder.Append("  "); i++; }
                else builder.Append(c == '\n' ? '\n' : ' ');
                continue;
            }
            if (c == '/' && next == '-') { depth = 1; builder.Append("  "); i++; continue; }
            if (c == '-' && next == '-')
            {
                while (i < text.Length && text[i] is not ('\n' or EmittedNewline)) { builder.Append(' '); i++; }
                if (i < text.Length) builder.Append(text[i]);
                continue;
            }
            if (c == '"')
            {
                builder.Append('"');
                i++;
                while (i < text.Length && text[i] != '"' && text[i] != '\n')
                {
                    if (text[i] == '\\') i++;
                    i++;
                }
                builder.Append('"');
                if (i < text.Length && text[i] == '\n') builder.Append('\n');
                continue;
            }
            builder.Append(c);
        }
        return builder.ToString();
    }

    /// <summary>
    /// The contents of the string literals of C# source, everything else blanked and line structure kept: regular,
    /// verbatim, interpolated and raw literals (interpolation holes stay as written), with <c>\"</c> and a verbatim
    /// <c>""</c> read as one quote and a <c>\n</c> escape as <see cref="EmittedNewline"/>. Comments and character literals
    /// are blanked.
    /// </summary>
    internal static string CSharpStringContents(string text)
    {
        var builder = new System.Text.StringBuilder(text.Length);
        var i = 0;
        while (i < text.Length)
        {
            var c = text[i];
            var next = i + 1 < text.Length ? text[i + 1] : '\0';
            if (c == '/' && next == '/')
            {
                while (i < text.Length && text[i] != '\n') { builder.Append(' '); i++; }
                continue;
            }
            if (c == '/' && next == '*')
            {
                i += 2;
                while (i < text.Length && !(text[i] == '*' && i + 1 < text.Length && text[i + 1] == '/'))
                {
                    builder.Append(text[i] == '\n' ? '\n' : ' ');
                    i++;
                }
                i = Math.Min(text.Length, i + 2);
                continue;
            }
            if (c == '\'')
            {
                i++;
                while (i < text.Length && text[i] != '\'' && text[i] != '\n')
                    i += text[i] == '\\' ? 2 : 1;
                i = Math.Min(text.Length, i + 1);
                builder.Append(' ');
                continue;
            }
            var start = i;
            var verbatim = false;
            while (start < text.Length && text[start] is '$' or '@')
                verbatim |= text[start++] == '@';
            if (start >= text.Length || text[start] != '"')
            {
                builder.Append(c == '\n' ? '\n' : ' ');
                i++;
                continue;
            }
            var quotes = 0;
            while (start + quotes < text.Length && text[start + quotes] == '"')
                quotes++;
            builder.Append(' ');
            if (quotes >= 3)
            {
                i = start + quotes;
                var close = new string('"', quotes);
                while (i < text.Length && string.CompareOrdinal(text, i, close, 0, quotes) != 0)
                    builder.Append(text[i++]);
                i = Math.Min(text.Length, i + quotes);
                continue;
            }
            i = start + 1;
            while (i < text.Length)
            {
                if (text[i] == '"')
                {
                    if (verbatim && i + 1 < text.Length && text[i + 1] == '"') { builder.Append('"'); i += 2; continue; }
                    i++;
                    break;
                }
                if (!verbatim && text[i] == '\n')
                    break;
                if (!verbatim && text[i] == '\\' && i + 1 < text.Length)
                {
                    builder.Append(text[i + 1] switch { 'n' => EmittedNewline, 't' or 'r' => ' ', var escaped => escaped });
                    i += 2;
                    continue;
                }
                builder.Append(text[i++]);
            }
            builder.Append(' ');
        }
        return builder.ToString();
    }

    private static string ThisFile => Path.Combine("dotnet", "tests", "KatLang.Tests", "Infrastructure", "LeanLocalOnlyReasonPatternTests.cs");

    /// <summary>
    /// The maintained Lean sources (every <c>.lean</c> file under <c>lean/</c> outside the build directory, generated
    /// modules included) and the C# emitters of Lean text (every <c>.cs</c> file under <c>dotnet/</c> and
    /// <c>docs/design/experiments/</c> outside build output that writes a qualified <c>localOnlyProperty</c>; this file,
    /// whose planted samples are the guard's own teeth, excepted).
    /// </summary>
    internal static IReadOnlyList<Site> Inventory()
    {
        var root = RepoRoot.Find();
        static bool Built(string relative)
            => relative.Split(Path.DirectorySeparatorChar, Path.AltDirectorySeparatorChar)
                .Any(segment => segment is ".lake" or "bin" or "obj");
        var sites = new List<Site>();
        foreach (var path in Directory.EnumerateFiles(Path.Combine(root, "lean"), "*.lean", SearchOption.AllDirectories))
        {
            var relative = Path.GetRelativePath(root, path);
            if (!Built(relative))
                sites.AddRange(Scan(relative, File.ReadAllText(path), lean: true));
        }
        foreach (var directory in new[] { "dotnet", Path.Combine("docs", "design", "experiments") })
        {
            foreach (var path in Directory.EnumerateFiles(Path.Combine(root, directory), "*.cs", SearchOption.AllDirectories))
            {
                var relative = Path.GetRelativePath(root, path);
                if (Built(relative) || relative == ThisFile)
                    continue;
                var text = File.ReadAllText(path);
                if (text.Contains(".localOnlyProperty", StringComparison.Ordinal))
                    sites.AddRange(Scan(relative, text, lean: false));
            }
        }
        return sites;
    }

    [Fact]
    public void NoMaintainedLeanPatternOrEmitterOmitsTheLocalOnlyReason()
    {
        var sites = Inventory();
        var omitted = sites.Where(site => site.Kind == SiteKind.PatternOmitted)
            .Select(site => $"{site.File}:{site.Line}: {site.Text}").ToArray();
        Assert.True(omitted.Length == 0,
            "A `localOnlyProperty` pattern omits its fourth field, the LocalOnlyReason. Lean fills it with `.exposure`, so "
            + "the pattern silently skips the alias reuse refusals. Name the reason (`_`, a variable, or an explicit "
            + "`.exposure`) or write `..`:\n" + string.Join("\n", omitted));
    }

    /// <summary>
    /// The inventory cannot pass vacuously: it reaches the Lean observation helpers and the hand-kept copies, the
    /// generated corpus modules, the guards that match by name, and each C# emitter of Lean text, and it sees the
    /// intentional three-argument constructions of the production model as constructions.
    /// </summary>
    [Fact]
    public void Inventory_ReachesTheMaintainedMatchesAndEveryEmitter()
    {
        var sites = Inventory();
        var patterns = sites.Where(site => site.Kind is SiteKind.PatternExplicit or SiteKind.PatternEllipsis).ToArray();
        string Normalized(string file) => file.Replace('\\', '/');

        foreach (var file in new[]
        {
            "lean/CoreTests/Common.lean", "lean/CoreTests/HigherOrderCalls.lean", "lean/CoreTests/NameOwnership.lean",
            "lean/CoreTests/PlannedLoopPublications.lean", "lean/CoreTests/HostParentDifferential.lean",
            "lean/CoreTests/ModuleDifferential.lean", "lean/LanguageSpecCases.lean",
            "lean/KatLangArityLaws/NavigationSourceDomainGuards.lean",
            "dotnet/tests/KatLang.Tests/LeanObsTemplate.cs",
            "dotnet/tests/KatLang.Tests/HostParentDifferential/OpenConsumptionTrace.cs",
            "dotnet/tests/KatLang.Tests/HostParentDifferential/HeldPlanEventTrace.cs",
            "dotnet/tests/KatLang.Tests/ExposureCensus/CensusLean.cs", "lean/SemanticExplorerCases.lean",
            "lean/CoreTests/PlannedLoopTempFamily.lean", "lean/CoreTests/SemanticGeneratedCases.lean",
            "lean/KatLangArityLaws/HeapInsertionCellsBornGuards.lean",
            "lean/CoreTests/FrontEndDecisionCases.lean", "lean/KatLangArityLaws/InvocationRouteGuards.lean",
            "dotnet/tests/KatLang.Tests/FrontEndDecisionLeanArtifactTests.cs",
        })
            Assert.Contains(patterns, site => Normalized(site.File) == file);

        // The production model's refusals keep their three-argument construction and its default reason.
        Assert.Contains(sites, site => Normalized(site.File) == "lean/KatLang.lean" && site.Kind == SiteKind.ConstructionDefault);
        Assert.Contains(sites, site => Normalized(site.File) == "dotnet/tests/KatLang.Tests/DifferentialErrorContracts.cs"
            && site.Kind == SiteKind.ConstructionDefault);
    }

    /// <summary>The guard's teeth: planted patterns are rejected; legitimate constructions and complete patterns are not.</summary>
    [Theory]
    // Planted omitted-reason patterns, in every position a maintained source writes one.
    [InlineData("  | .localOnlyProperty _ name exposure =>", true, SiteKind.PatternOmitted)]
    [InlineData("  | .error e => (match innermost e with | .localOnlyProperty _ \"Q\" _ => true | _ => false)", true, SiteKind.PatternOmitted)]
    [InlineData("  | .withContext msg (.localOnlyProperty receiver member exposure) =>", true, SiteKind.PatternOmitted)]
    [InlineData("  | .withContext msg\n      (.localOnlyProperty d n e)\n      => true", true, SiteKind.PatternOmitted)]
    [InlineData("  if err matches .localOnlyProperty d n e then 1 else 0", true, SiteKind.PatternOmitted)]
    [InlineData("  | some ⟨reads, Error.localOnlyProperty provider member exposure⟩ =>", true, SiteKind.PatternOmitted)]
    [InlineData("  if let .localOnlyProperty d n e := err then true else false", true, SiteKind.PatternOmitted)]
    [InlineData("def isRefusal : Error -> Bool := fun | .localOnlyProperty d n e => true | _ => false", true, SiteKind.PatternOmitted)]
    // C# emitters: an interpolated template line and a string with escaped Lean quotes.
    [InlineData("builder.Append($\"          | .localOnlyProperty {owner} {name} {exposure} => \\\"refused\\\"\n\");", false, SiteKind.PatternOmitted)]
    [InlineData("var guard = \"  | .error e => (match innermost e with | .localOnlyProperty \\\"Lib\\\" \\\"Sub\\\" _ => true | _ => false)\";", false, SiteKind.PatternOmitted)]
    [InlineData("var guard = \"  | .error e => (match innermost e with | .localOnlyProperty \\\"Lib\\\" \\\"Sub\\\" _ _ => true | _ => false)\";", false, SiteKind.PatternExplicit)]
    // Patterns that name the reason or write `..`.
    [InlineData("  | .localOnlyProperty _ name exposure reason =>", true, SiteKind.PatternExplicit)]
    [InlineData("  | .withContext msg (.localOnlyProperty receiver member exposure .exposure) =>", true, SiteKind.PatternExplicit)]
    [InlineData("  | .withContext msg (.localOnlyProperty _ _\n      (.localCapturedAncestorParams _)\n      .namedAliasReuse) => true", true, SiteKind.PatternExplicit)]
    [InlineData("  | .localOnlyProperty _ n e -- explicit exposure-only match\n      .exposure => n", true, SiteKind.PatternExplicit)]
    [InlineData("  | .localOnlyProperty\n      .. => true", true, SiteKind.PatternEllipsis)]
    [InlineData("  | .error e => (match innermost e with | .localOnlyProperty _ \"Q\" _ _ => true | _ => false)", true, SiteKind.PatternExplicit)]
    [InlineData("  | .localOnlyProperty .. => true", true, SiteKind.PatternEllipsis)]
    [InlineData("  let .localOnlyProperty d n e r := err", true, SiteKind.PatternExplicit)]
    // Legitimate constructions with the intentional default, and explicit constructions.
    [InlineData("def refusal : Error := .localOnlyProperty \"detached\" \"x\" .exported", true, SiteKind.ConstructionDefault)]
    [InlineData("  | some id => noteCellInput ctx id (Error.localOnlyProperty detachedReadDescription binding.name binding.exposure)", true, SiteKind.ConstructionDefault)]
    [InlineData("  | some p =>\n    .error (.localOnlyProperty d\n      p.name p.exposure)", true, SiteKind.ConstructionDefault)]
    [InlineData("var arm = \"| .some -- arm\\n (.localOnlyProperty d n e) => true\";", false, SiteKind.PatternOmitted)]
    [InlineData("      .error (Error.localOnlyProperty receiverName member .localConditional)", true, SiteKind.ConstructionDefault)]
    [InlineData("#guard sharedError (.localOnlyProperty \"object\" \"x\" .exported) == (some { kind := \"localOnlyProperty\" })", true, SiteKind.ConstructionDefault)]
    [InlineData("    (.error (.localOnlyProperty \"F\" \"A\" localOnly), EvalState.empty) := by", true, SiteKind.ConstructionDefault)]
    [InlineData("  | some property => Error.localOnlyProperty detachedReadDescription property.name property.exposure .namedAliasReuse", true, SiteKind.ConstructionExplicit)]
    [InlineData("        new(e, \"(.localOnlyProperty \\\"object\\\" \\\"x\\\" .exported)\", ErrorComparison.Partial, p),", false, SiteKind.ConstructionDefault)]
    public void Scan_RejectsOmittedReasonPatterns_AndAcceptsConstructionsAndCompletePatterns(string line, bool lean, SiteKind expected)
    {
        var site = Assert.Single(Scan("sample", line, lean));
        Assert.Equal(expected, site.Kind);
    }

    /// <summary>
    /// A C# emitter's raw template is read like a Lean module: its omitted-reason arm is rejected and its
    /// complete arm accepted, while C# code and comments around the template are no Lean text.
    /// </summary>
    [Fact]
    public void Scan_ReadsTheRawTemplatesOfCSharpEmitters()
    {
        const string emitter = """"
            // | .localOnlyProperty d n e => a C# comment is no template
            internal const string Template = """
                def kind : Error -> String
                  | .localOnlyProperty _ _ _ => "localOnlyProperty"
                  | .localOnlyProperty _ name exposure reason => name -- | .localOnlyProperty a b c =>
                """;
            """";
        var sites = Scan("sample.cs", emitter, lean: false);
        Assert.Equal([(4, SiteKind.PatternOmitted), (5, SiteKind.PatternExplicit)], sites.Select(site => (site.Line, site.Kind)));
    }

    /// <summary>
    /// A theorem statement's three-argument construction stays a construction even where <c>:=</c> follows it, and quoted
    /// Lean text in a comment or a string is no pattern of the module.
    /// </summary>
    [Fact]
    public void Scan_ReadsStatementsCommentsAndStringsAsNoPatterns()
    {
        const string module = """
            /-- A pattern in a docstring: `| .localOnlyProperty d n e => true` -/
            theorem t (d : String) (n : Ident) (e : PropExposure) :
                Error.localOnlyProperty d n e = Error.localOnlyProperty d n e .exposure := rfl
            -- | .localOnlyProperty d n e => false
            def quoted : String := "| .localOnlyProperty d n e => true"
            """;
        var sites = Scan("sample", module, lean: true);
        Assert.Equal([SiteKind.ConstructionDefault, SiteKind.ConstructionExplicit], sites.Select(site => site.Kind));
        Assert.All(sites, site => Assert.Equal(3, site.Line));
    }
}
