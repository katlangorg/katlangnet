using System.Globalization;
using System.Numerics;

namespace KatLang;

/// <summary>
/// Tokenizes a KatLang source string into a list of tokens.
/// Digit-leading base-10 numeric literals may include a fractional part, a lowercase
/// <c>e</c> exponent with an optional sign, and underscore separators within digit runs.
/// The C# runtime stores numeric values as IEEE 754 <c>Decimal128</c> (parsed directly,
/// with no narrower intermediate representation); the Lean core intentionally
/// models numeric semantics abstractly with <c>Int</c>. Comments start with <c>#</c>.
/// Single-quoted strings are raw text with no escapes and are the ONLY string literal form
/// (STR-03). A double quote outside a comment or a single-quoted string is not KatLang syntax:
/// it is rejected with one <see cref="DiagnosticCode.UnsupportedDoubleQuotedString"/>
/// diagnostic and recovered as one string-literal token (see <c>LexUnsupportedDoubleQuotedRun</c>).
/// </summary>
public static class Lexer
{
    private static readonly (string Name, TokenKind Kind)[] KeywordDefinitions =
    [
        ("div", TokenKind.KeywordDiv),
        ("mod", TokenKind.KeywordMod),
        ("and", TokenKind.KeywordAnd),
        ("or", TokenKind.KeywordOr),
        ("xor", TokenKind.KeywordXor),
        ("not", TokenKind.KeywordNot),
        ("public", TokenKind.KeywordPublic),
        ("open", TokenKind.KeywordOpen),
        ("true", TokenKind.KeywordTrue),
        ("false", TokenKind.KeywordFalse),
    ];

    private static readonly IReadOnlyDictionary<string, TokenKind> Keywords =
        KeywordDefinitions.ToDictionary(
            static keyword => keyword.Name,
            static keyword => keyword.Kind,
            StringComparer.Ordinal);

    // ── Identifier character policy ──────────────────────────────────────────
    // THE one authoritative identifier character policy: the tokenizer's scan
    // loop, the whole-string helpers below, and every identifier-shape consumer
    // (`CallableSignature` parameter-name validation, `KatLangError` display
    // heuristics) read these predicates, so the character rule cannot fork.
    // Classification is per UTF-16 CODE UNIT (System.Char): a supplementary-
    // plane letter arrives as a surrogate pair whose halves are not letters, so
    // it is never an identifier character, and combining marks are not
    // identifier characters (a precomposed accented letter is a letter; the
    // decomposed spelling is an identifier followed by an unexpected-character
    // diagnostic). Nothing normalizes source text. The identifier terminal
    // claims in KatLang.ebnf are mechanically pinned to these predicates by
    // EbnfLexicalSyncTests.

    /// <summary>
    /// Whether <paramref name="c"/> may START an identifier: an underscore or a
    /// UTF-16 code unit in Unicode letter category Lu, Ll, Lt, Lm, or Lo
    /// (<see cref="char.IsLetter(char)"/>).
    /// </summary>
    internal static bool IsIdentifierStartChar(char c)
        => char.IsLetter(c) || c == '_';

    /// <summary>
    /// Whether <paramref name="c"/> may CONTINUE an identifier: an
    /// identifier-start code unit or a Unicode decimal digit (category Nd,
    /// <see cref="char.IsDigit(char)"/>). A digit never STARTS an identifier
    /// because the number production claims a leading digit first.
    /// </summary>
    internal static bool IsIdentifierPartChar(char c)
        => char.IsLetterOrDigit(c) || c == '_';

    /// <summary>
    /// Whether <paramref name="text"/> is identifier-SHAPED — one
    /// identifier-start code unit followed by identifier-part code units — with
    /// NO reserved-keyword exclusion: a keyword spelling such as "open" is
    /// identifier-shaped even though it lexes as a keyword token. Shape-only
    /// consumers (AST-level parameter-name validation mirroring Lean
    /// `callableParameterNameIsIdentifierLike`, diagnostic display heuristics)
    /// use this; names that must be writable in source use
    /// <see cref="IsValidIdentifier"/>.
    /// </summary>
    internal static bool IsIdentifierShaped(string text)
    {
        if (text.Length == 0 || !IsIdentifierStartChar(text[0]))
            return false;

        for (var i = 1; i < text.Length; i++)
        {
            if (!IsIdentifierPartChar(text[i]))
                return false;
        }

        return true;
    }

    /// <summary>
    /// Whether <paramref name="text"/> is lexed as one identifier token rather than a
    /// keyword. Kept on the lexer so host-facing signature validation cannot drift from
    /// the language's identifier and keyword rules.
    /// </summary>
    /// <exception cref="ArgumentNullException"><paramref name="text"/> is null.</exception>
    public static bool IsValidIdentifier(string text)
    {
        ArgumentNullException.ThrowIfNull(text);
        return IsIdentifierShaped(text) && ClassifyIdentifierOrKeyword(text) == TokenKind.Identifier;
    }

    /// <summary>
    /// The reserved keyword spellings, exactly the words
    /// <see cref="ClassifyIdentifierOrKeyword"/> refuses to lex as identifiers.
    /// Editor tooling reads this instead of hardcoding the keyword set. Both
    /// this list and identifier classification are derived from the one
    /// keyword-definition table above.
    /// </summary>
    public static IReadOnlyList<string> KeywordNames { get; } =
        SafeReadOnlyCollection.Over(KeywordDefinitions.Select(static keyword => keyword.Name).ToArray());

    private static TokenKind ClassifyIdentifierOrKeyword(string text)
        => Keywords.TryGetValue(text, out var keywordKind)
            ? keywordKind
            : TokenKind.Identifier;

    /// <summary>
    /// The KatLang-facing spelling of an unexpected code unit in a diagnostic. A
    /// visible character is quoted verbatim (<c>'@'</c>). A code unit with no glyph of
    /// its own — a control character, an invisible Unicode format character (bidi
    /// controls, zero-width spaces, byte-order marks), or an UNPAIRED surrogate — is
    /// named by its code point (<c>U+001B</c>, <c>U+D83D</c>) with its category, so the
    /// message itself is always well-formed, printable UTF-16 text: a raw control
    /// character would steer the terminal or log that displays the message, and a raw
    /// lone surrogate would make the message ill-formed (rendered as U+FFFD at every
    /// UTF-8 boundary). The span still locates the code unit exactly.
    /// </summary>
    internal static string DescribeUnexpectedCharacter(char c)
        => DescribeUnexpectedCharacter(c, char.GetUnicodeCategory(c));

    // A well-formed surrogate pair at `index` is one scalar: described by its code point and
    // category, so a supplementary format character reads like a BMP one.
    private static string DescribeUnexpectedPair(string source, int index)
        => DescribeUnexpectedCharacter(
            char.ConvertToUtf32(source, index),
            System.Globalization.CharUnicodeInfo.GetUnicodeCategory(source, index));

    private static string DescribeUnexpectedCharacter(int codePoint, System.Globalization.UnicodeCategory category)
    {
        if (category == System.Globalization.UnicodeCategory.Control)
            return $"U+{codePoint:X4} (a control character)";
        if (category == System.Globalization.UnicodeCategory.Surrogate)
            return $"U+{codePoint:X4} (an unpaired surrogate code unit)";
        if (category == System.Globalization.UnicodeCategory.Format)
            return $"U+{codePoint:X4} (an invisible format character)";
        return $"'{char.ConvertFromUtf32(codePoint)}'";
    }

    /// <summary>
    /// Tokenizes <paramref name="source"/> into its tokens and lexical diagnostics. This is
    /// the supported way to obtain <see cref="Token"/> values: the list always ends with the
    /// one <see cref="TokenKind.EndOfFile"/> token, comments are emitted as
    /// <see cref="TokenKind.Comment"/> tokens (the parser skips them), and an unexpected
    /// character becomes a <see cref="TokenKind.Bad"/> token beside its diagnostic, so the
    /// tokens are in source order and every code unit outside whitespace belongs to
    /// exactly one token, whatever the input.
    /// <para>The token list is always complete. The diagnostic list is bounded like every
    /// diagnostic list KatLang produces
    /// (<see cref="SourceProcessingLimits.MaxSupportedDiagnosticCount"/>): past that many lexical
    /// errors it keeps the first ones and ends with one
    /// <see cref="DiagnosticCode.DiagnosticCountExceeded"/> diagnostic, while every unrecognized
    /// character is still its own <see cref="TokenKind.Bad"/> token.</para>
    /// <para>The source length is bounded by the same always-active hard ceiling as every
    /// parser entry point (<see cref="SourceProcessingLimits.MaxSupportedSourceLength"/> UTF-16
    /// code units, inclusive). A longer source is rejected before any of it is scanned or any
    /// token is allocated: this method never returns a partial token list.</para>
    /// </summary>
    /// <exception cref="ArgumentNullException"><paramref name="source"/> is null.</exception>
    /// <exception cref="ArgumentOutOfRangeException">The length of <paramref name="source"/>
    /// exceeds <see cref="SourceProcessingLimits.MaxSupportedSourceLength"/>.</exception>
    public static (IReadOnlyList<Token> Tokens, IReadOnlyList<Diagnostic> Diagnostics) Tokenize(string source)
    {
        ArgumentNullException.ThrowIfNull(source);
        // The parser applies this ceiling before calling the internal overload (reporting a
        // structured SourceLengthExceeded diagnostic); this standalone entry has no diagnostic
        // context that could mark a refused result, so it refuses the input outright.
        if (source.Length > SourceProcessingLimits.MaxSupportedSourceLength)
        {
            throw new ArgumentOutOfRangeException(
                nameof(source),
                source.Length,
                $"Source length {source.Length} UTF-16 code units exceeds the maximum of {SourceProcessingLimits.MaxSupportedSourceLength} UTF-16 code units.");
        }

        var diagnostics = new DiagnosticBag();
        var tokens = Tokenize(source, diagnostics, lexicalErrorStarts: null);
        return (tokens, SafeReadOnlyCollection.Over(diagnostics.ToArray()));
    }

    /// <summary>
    /// Tokenizes <paramref name="source"/>, reporting lexical diagnostics into the operation's
    /// bag. <paramref name="lexicalErrorStarts"/>, when supplied, receives the start of EVERY
    /// lexical error in source order — whether or not the bag stores its diagnostic — because
    /// the parser's clause-head recovery asks where lexical errors are, and that answer must not
    /// depend on the diagnostic budget.
    /// </summary>
    internal static IReadOnlyList<Token> Tokenize(string source, DiagnosticBag diagnostics, List<SourcePosition>? lexicalErrorStarts)
    {
        var tokens = new List<Token>();
        var i = 0;
        var line = 1;
        var col = 1;
        while (i < source.Length)
        {
            var c = source[i];

            // Whitespace (including newlines — no newline tokens)
            if (char.IsWhiteSpace(c))
            {
                if (c == '\n') { line++; col = 1; }
                else if (c != '\r') { col++; }
                i++;
                continue;
            }

            // Comments — emitted as Comment tokens so callers (e.g. colorizers) can use them.
            // The parser skips them via its navigation helpers. A '#' starts a comment
            // regardless of what precedes it (whitespace before '#' is not required);
            // the comment ends before the next newline, which keeps its normal
            // line-boundary semantics, or at end of source.
            if (c == '#')
            {
                var commentStart = i;
                var commentLine = line;
                var commentCol = col;
                i += 1; col += 1;
                while (i < source.Length && source[i] != '\n' && source[i] != '\r')
                { i++; col++; }
                var commentText = source[(commentStart + 1)..i]; // text after the leading #
                tokens.Add(Token.CreateComment(commentText, commentStart, i - commentStart, commentLine, commentCol));
                continue;
            }

            LexCodeToken(source, ref i, ref col, line, tokens, diagnostics, lexicalErrorStarts);
        }

        tokens.Add(Token.EndOfFile(i, line, col));
        return SafeReadOnlyCollection.OverList(tokens);
    }

    /// <summary>
    /// Lexes ONE code token that starts at <paramref name="i"/>, which is neither whitespace
    /// nor a comment start: a number, a single-quoted string, a rejected double-quoted run, an
    /// identifier or keyword, an operator or delimiter, or an unexpected character (a
    /// <see cref="TokenKind.Bad"/> token beside its diagnostic).
    /// A token never crosses a line break, so <paramref name="line"/> is unchanged.
    /// </summary>
    private static void LexCodeToken(
        string source,
        ref int i,
        ref int col,
        int line,
        List<Token> tokens,
        DiagnosticBag diagnostics,
        List<SourcePosition>? lexicalErrorStarts)
    {
        var c = source[i];

        // Numbers (integers and floating-point)
        if (char.IsDigit(c))
        {
            var start = i;
            var startLine = line;
            var startCol = col;
            ScanDigits(source, ref i, ref col);

            // Check for decimal part
            if (i + 1 < source.Length && source[i] == '.' && char.IsDigit(source[i + 1]))
            {
                i++; col++; // skip dot
                ScanDigits(source, ref i, ref col);
            }

            var significandEnd = i;
            // Check for scientific notation part (e, optional sign, digits)
            if (i < source.Length && source[i] == 'e')
            {
                var savedI = i;
                var savedCol = col;
                i++; col++; // tentatively skip 'e'
                if (i < source.Length && (source[i] == '+' || source[i] == '-'))
                { i++; col++; }
                if (i < source.Length && char.IsDigit(source[i]))
                    ScanDigits(source, ref i, ref col);
                else
                { i = savedI; col = savedCol; } // no digit after 'e' — backtrack
            }

            // Distinguish underflow from written zero using only the significand.
            DiagnosticCode code;
            string message;
            if (!TryParseNumberLiteral(source.AsSpan(start, i - start), out var value))
            {
                code = DiagnosticCode.InvalidNumberLiteral;
                message = "Number literal is not a valid KatLang number: only the ASCII digits 0-9 are recognized (with an optional fraction and a lowercase 'e' exponent).";
            }
            else if (!Decimal128.IsFinite(value))
            {
                code = DiagnosticCode.NumberLiteralTooLarge;
                message = "Number literal is too large.";
            }
            else if (value == Decimal128.Zero && source.AsSpan(start, significandEnd - start).ContainsAnyInRange('1', '9'))
            {
                code = DiagnosticCode.InvalidNumberLiteral;
                message = "Number literal is too small to represent as a nonzero value.";
            }
            else
            {
                tokens.Add(Token.CreateNumber(value, start, i - start, startLine, startCol));
                return;
            }

            var placeholder = Token.CreateNumber(0, start, i - start, startLine, startCol);
            diagnostics.Report(code, message, placeholder.Span);
            lexicalErrorStarts?.Add(placeholder.Span.Start);
            tokens.Add(placeholder);
            return;
        }

        // Single-quoted string literals: raw text with no escapes, ended by the next quote
        // or the end of the line. Their payload is exactly the source text between the quotes.
        if (c == '\'')
        {
            var start = i;
            var startLine = line;
            var startCol = col;
            i++; col++; // skip opening quote
            var valueStart = i;
            while (i < source.Length && source[i] != '\'' && source[i] != '\n' && source[i] != '\r')
            { i++; col++; }
            var value = source[valueStart..i];
            var terminated = i < source.Length && source[i] == '\'';
            if (terminated)
            { i++; col++; } // skip closing quote
            var literal = Token.CreateStringLiteral(value, start, i - start, startLine, startCol);
            if (!terminated)
            {
                // The diagnostic covers exactly the consumed text — the token's span,
                // whose exclusive end is the lexer's live cursor column (at least the
                // opening quote was consumed; the literal ends before the line break
                // or the end of input, so it never crosses a line).
                diagnostics.Report(DiagnosticCode.UnterminatedStringLiteral, "Unterminated string literal.", literal.Span);
                lexicalErrorStarts?.Add(literal.Span.Start);
            }
            tokens.Add(literal);
            return;
        }

        if (c == '"')
        {
            LexUnsupportedDoubleQuotedRun(source, ref i, ref col, line, tokens, diagnostics, lexicalErrorStarts);
            return;
        }

        // Identifiers and keywords — the scan loop reads the one shared
        // identifier character policy above, so it cannot drift from
        // whole-string validation.
        if (IsIdentifierStartChar(c))
        {
            var start = i;
            var startLine = line;
            var startCol = col;
            while (i < source.Length && IsIdentifierPartChar(source[i]))
            { i++; col++; }

            var text = source[start..i];
            var wordKind = ClassifyIdentifierOrKeyword(text);
            var token = wordKind == TokenKind.Identifier
                ? Token.CreateIdentifier(text, start, i - start, startLine, startCol)
                : Token.Create(wordKind, start, i - start, startLine, startCol);
            tokens.Add(token);
            return;
        }

        // Single-character tokens
        var singleStart = i;
        var singleLine = line;
        var singleCol = col;

        i++; col++;
        switch (c)
        {
            case '+': tokens.Add(Token.Create(TokenKind.Plus,      singleStart, 1, singleLine, singleCol)); break;
            case '-': tokens.Add(Token.Create(TokenKind.Minus,     singleStart, 1, singleLine, singleCol)); break;
            case '*': tokens.Add(Token.Create(TokenKind.Star,      singleStart, 1, singleLine, singleCol)); break;
            case '/': tokens.Add(Token.Create(TokenKind.Slash,     singleStart, 1, singleLine, singleCol)); break;
            case '^': tokens.Add(Token.Create(TokenKind.Caret,     singleStart, 1, singleLine, singleCol)); break;
            case '<':
                if (i < source.Length && source[i] == '=')
                { i++; col++; tokens.Add(Token.Create(TokenKind.LessEqual, singleStart, 2, singleLine, singleCol)); }
                else tokens.Add(Token.Create(TokenKind.LessThan, singleStart, 1, singleLine, singleCol));
                break;
            case '>':
                if (i < source.Length && source[i] == '=')
                { i++; col++; tokens.Add(Token.Create(TokenKind.GreaterEqual, singleStart, 2, singleLine, singleCol)); }
                else tokens.Add(Token.Create(TokenKind.GreaterThan, singleStart, 1, singleLine, singleCol));
                break;
            case '=':
                if (i < source.Length && source[i] == '=')
                { i++; col++; tokens.Add(Token.Create(TokenKind.EqualEqual, singleStart, 2, singleLine, singleCol)); }
                else tokens.Add(Token.Create(TokenKind.Equals, singleStart, 1, singleLine, singleCol));
                break;
            case '!':
                if (i < source.Length && source[i] == '=')
                { i++; col++; tokens.Add(Token.Create(TokenKind.BangEqual, singleStart, 2, singleLine, singleCol)); }
                else
                {
                    var bang = Token.Bad(singleStart, 1, singleLine, singleCol);
                    tokens.Add(bang);
                    diagnostics.Report(
                        DiagnosticCode.UnexpectedCharacter,
                        "Unexpected character: '!'. Use 'not' for logical negation.",
                        bang.Span);
                    lexicalErrorStarts?.Add(bang.Span.Start);
                }
                break;
            case '(': tokens.Add(Token.Create(TokenKind.LParen,     singleStart, 1, singleLine, singleCol)); break;
            case ')': tokens.Add(Token.Create(TokenKind.RParen,     singleStart, 1, singleLine, singleCol)); break;
            case '{': tokens.Add(Token.Create(TokenKind.LBrace,     singleStart, 1, singleLine, singleCol)); break;
            case '}': tokens.Add(Token.Create(TokenKind.RBrace,     singleStart, 1, singleLine, singleCol)); break;
            case '[': tokens.Add(Token.Create(TokenKind.LBracket,   singleStart, 1, singleLine, singleCol)); break;
            case ']': tokens.Add(Token.Create(TokenKind.RBracket,   singleStart, 1, singleLine, singleCol)); break;
            case ',': tokens.Add(Token.Create(TokenKind.Comma,      singleStart, 1, singleLine, singleCol)); break;
            case ';': tokens.Add(Token.Create(TokenKind.Semicolon,  singleStart, 1, singleLine, singleCol)); break;
            case ':': tokens.Add(Token.Create(TokenKind.Colon,      singleStart, 1, singleLine, singleCol)); break;
            case '.': tokens.Add(Token.Create(TokenKind.Dot,        singleStart, 1, singleLine, singleCol)); break;
            case '~': tokens.Add(Token.Create(TokenKind.Tilde,      singleStart, 1, singleLine, singleCol)); break;
            default:
                if (char.IsHighSurrogate(c) && i < source.Length && char.IsLowSurrogate(source[i]))
                {
                    // A well-formed pair is one scalar. Supplementary format characters
                    // need the same printable description as BMP format characters;
                    // visible scalars remain quoted over both UTF-16 code units.
                    i++; col++;
                    var pair = Token.Bad(singleStart, 2, singleLine, singleCol);
                    tokens.Add(pair);
                    diagnostics.Report(
                        DiagnosticCode.UnexpectedCharacter,
                        pair.Span,
                        (source, singleStart),
                        static pairAt => $"Unexpected character: {DescribeUnexpectedPair(pairAt.source, pairAt.singleStart)}.");
                    lexicalErrorStarts?.Add(pair.Span.Start);
                    break;
                }

                var unexpected = Token.Bad(singleStart, 1, singleLine, singleCol);
                tokens.Add(unexpected);
                diagnostics.Report(
                    DiagnosticCode.UnexpectedCharacter,
                    unexpected.Span,
                    c,
                    static character => $"Unexpected character: {DescribeUnexpectedCharacter(character)}.");
                lexicalErrorStarts?.Add(unexpected.Span.Start);
                break;
        }
    }

    private const string UnsupportedDoubleQuotedStringMessage =
        "Double-quoted strings are not supported. Write text in single quotes: 'text'.";

    private const string UnsupportedInterpolatedStringMessage =
        "Double-quoted strings and string interpolation are not supported. Write text in single quotes and give each value as a separate item: 'Total', x.";

    /// <summary>
    /// Rejects the double-quoted run whose opening quote is <c>source[i]</c> (STR-03). KatLang
    /// has one string literal form, raw single-quoted text; a double quote outside a comment or
    /// a single-quoted string is an error, and this is its LEXICAL RECOVERY, not a string
    /// syntax. The run extends to the next double quote on the same physical line, or to the
    /// end of that line when there is none (the line break is never consumed). Nothing inside
    /// it is interpreted — no backslash escape, no brace, no hole — so the run can never take
    /// text that belongs to a later line.
    /// <para>The run becomes ONE <see cref="TokenKind.StringLiteral"/> token whose payload is
    /// the undecoded text between the delimiters, beside exactly ONE
    /// <see cref="DiagnosticCode.UnsupportedDoubleQuotedString"/> diagnostic over the whole run
    /// (both quotes when it is closed). An unclosed run is this diagnostic alone, never also
    /// <see cref="DiagnosticCode.UnterminatedStringLiteral"/>. The run's start is recorded as a
    /// lexical error, which is what makes the parser build a RECOVERY literal from the token
    /// (<c>Parser.StringLiteralAt</c>): rejected text can never become a module URL.</para>
    /// <para>The message names interpolation when the run contains an opening brace, since
    /// that is what such text was written for.</para>
    /// </summary>
    private static void LexUnsupportedDoubleQuotedRun(
        string source,
        ref int i,
        ref int col,
        int line,
        List<Token> tokens,
        DiagnosticBag diagnostics,
        List<SourcePosition>? lexicalErrorStarts)
    {
        var start = i;
        var startCol = col;
        i++; col++; // skip opening quote
        var valueStart = i;
        var hasOpeningBrace = false;
        while (i < source.Length && source[i] != '"' && source[i] != '\n' && source[i] != '\r')
        {
            hasOpeningBrace |= source[i] == '{';
            i++; col++;
        }

        var value = source[valueStart..i];
        if (i < source.Length && source[i] == '"')
        { i++; col++; } // skip closing quote

        var run = Token.CreateStringLiteral(value, start, i - start, line, startCol);
        diagnostics.Report(
            DiagnosticCode.UnsupportedDoubleQuotedString,
            hasOpeningBrace ? UnsupportedInterpolatedStringMessage : UnsupportedDoubleQuotedStringMessage,
            run.Span);
        lexicalErrorStarts?.Add(run.Span.Start);
        tokens.Add(run);
    }

    /// <summary>
    /// Advances <paramref name="i"/> and <paramref name="col"/> past a run of digits, allowing
    /// underscore digit-separators between digits. Trailing underscores (not followed by a digit)
    /// are not consumed, preserving the invariant that <c>_</c> only appears between digits.
    /// </summary>
    private static void ScanDigits(string source, ref int i, ref int col)
    {
        while (i < source.Length && char.IsDigit(source[i]))
        {
            i++; col++;
            // Consume a run of underscores only when a digit follows — enforces
            // the rule that underscores must appear between digits.
            if (i < source.Length && source[i] == '_')
            {
                var savedI = i;
                var savedCol = col;
                while (i < source.Length && source[i] == '_') { i++; col++; }
                if (i >= source.Length || !char.IsDigit(source[i]))
                {
                    // Underscore not followed by a digit: back up, stop scanning.
                    i = savedI;
                    col = savedCol;
                    break;
                }
            }
        }
    }

    /// <summary>
    /// Converts the text of an already-scanned numeric literal to its value. The scan loop
    /// alone decides where a literal ends; this reads exactly the selected text, so a false
    /// result means Decimal128 could not read it (a non-ASCII digit), never that the scan
    /// stopped early. An ordinary literal parses straight from the span over the source.
    /// Digit separators — admitted by <see cref="ScanDigits"/> only between digits — are not
    /// Decimal128 syntax, so a literal containing one is first copied without them into one
    /// exactly-sized temporary string: the rare separator form pays for the copy, the common
    /// form allocates nothing.
    /// </summary>
    private static bool TryParseNumberLiteral(ReadOnlySpan<char> literal, out Decimal128 value)
    {
        if (literal.Contains('_'))
        {
            literal = string.Create(literal.Length - literal.Count('_'), literal, static (destination, source) =>
            {
                var written = 0;
                foreach (var c in source)
                {
                    if (c != '_')
                        destination[written++] = c;
                }
            });
        }

        if (!Decimal128.TryParse(literal, NumberStyles.Float, CultureInfo.InvariantCulture, out value))
            return false;

        // .NET 11 can return infinity for an extreme negative exponent, or Epsilon
        // for an exact tie with trailing zeros (5.0e-6177). Check just these results
        // against the written magnitude, after parsing has rejected non-ASCII digits.
        if ((!Decimal128.IsFinite(value) || value == Decimal128.Epsilon) && RoundsToZero(literal))
            value = Decimal128.Zero;
        return true;
    }

    private static bool RoundsToZero(ReadOnlySpan<char> literal)
    {
        var exponent = 0;
        var marker = literal.IndexOf('e');
        if (marker >= 0)
        {
            var digits = literal[(marker + 1)..];
            // The exponent is already well formed. If it exceeds Int32, even the
            // entire source (at most MaxSupportedSourceLength digits) cannot offset it.
            if (!int.TryParse(digits, NumberStyles.AllowLeadingSign, CultureInfo.InvariantCulture, out exponent))
                return digits[0] == '-';
            literal = literal[..marker];
        }

        // The first nonzero digit's place relative to the point gives the adjustment
        // to the explicit exponent. Widen before adding even a one-digit offset.
        var first = literal.IndexOfAnyInRange('1', '9');
        if (first < 0)
            return false;
        var point = literal.IndexOf('.');
        if (point < 0)
            point = literal.Length;
        var order = (long)exponent + point - first - (first < point ? 1 : 0);

        // Half of the least subnormal is 5e-6177. The tie goes to even zero.
        var halfOrder = Decimal128Numerics.MinQuantumExponent - 1;
        if (order != halfOrder)
            return order < halfOrder;
        return literal[first] < '5'
            || (literal[first] == '5' && !literal[(first + 1)..].ContainsAnyInRange('1', '9'));
    }
}
