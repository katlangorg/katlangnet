using System.Globalization;
using System.Text;
using KatLang;
using KatLang.Semantics;

namespace KatLang.ParserFuzz;

/// <summary>Which kind of tree the request's semantic model was built over (a model is always built).</summary>
internal enum EditorToolingOutcome
{
    /// <summary>A semantic model over a tree whose modules are all elaborated (or that uses none).</summary>
    Built,

    /// <summary>A semantic model over a tree that still carries an unresolved <c>load</c> directive:
    /// the editor target has no downloader, so every module is UNAVAILABLE (the elaborated mode
    /// publishes a provisional elaboration around each directive). Building it is an ordinary,
    /// supported request — <c>SemanticModelBuilder</c> models each missing module as indeterminate
    /// and never throws for it — so the outcome only keeps these cases apart in the fingerprint and
    /// out of the metamorphic relations, which compare complete programs.</summary>
    BuiltWithUnavailableModules,
}

/// <summary>What one tooling request produced.</summary>
internal sealed record EditorToolingResult(
    EditorToolingOutcome Outcome,
    SemanticModel Model,
    Algorithm Root,
    IReadOnlyList<Diagnostic> Diagnostics);

/// <summary>
/// The editor-tooling oracle. Runs the real parser/front end and <c>SemanticModelBuilder</c>, holds
/// the builtin-name and synthetic-name oracles read from production metadata (never re-declared),
/// checks every invariant the semantic model must satisfy, and produces a deterministic structural
/// digest of a model plus the cursor query results for the determinism comparisons.
/// </summary>
internal static class EditorModel
{
    /// <summary>
    /// Every name the semantic model is allowed to classify as a builtin, read from the production
    /// registry rather than re-declared here. A name outside this set classified as a builtin would
    /// be an invented symbol.
    /// </summary>
    public static readonly IReadOnlySet<string> AllowedBuiltinNames = BuildAllowedBuiltinNames();

    private static HashSet<string> BuildAllowedBuiltinNames()
    {
        var names = new HashSet<string>(StringComparer.Ordinal);
        foreach (var name in BuiltinRegistry.BuiltinNames) names.Add(name);
        foreach (var name in BuiltinRegistry.MathMemberNames) names.Add(name);
        foreach (var name in BuiltinRegistry.MathAliasNames) names.Add(name);
        names.Add("Math");
        names.Add("string");
        // `spread` is deliberately NOT here: since the star syntax landed it is an ordinary
        // identifier, so the tooling classifying it as a builtin would be an invented symbol.
        names.Add("load");
        return names;
    }

    /// <summary>
    /// Runs the tooling request: parse to the requested boundary and build the semantic model —
    /// always, an unresolved <c>load</c> included (an unavailable module is an analysis state the
    /// builder models, never a reason to decline). Nothing is caught: an unexpected exception
    /// escapes to the fuzzing engine.
    /// </summary>
    public static EditorToolingResult Run(string source, EditorExecutionMode mode)
    {
        ArgumentNullException.ThrowIfNull(source);

        Algorithm root;
        IReadOnlyList<Diagnostic> diagnostics;
        if (mode == EditorExecutionMode.Elaborated)
        {
            var parsed = Parser.Parse(source);
            // The frontend target's capture owner-depth invariant, on the tree the model is built from
            // (a raw tree publishes no capture positions, so the raw mode has nothing to check).
            FrontEndInvariants.CheckCaptureOwnerDepths(parsed.Root, "editor Parser.Parse");
            root = parsed.Root;
            diagnostics = parsed.Diagnostics;
        }
        else
        {
            var syntax = Parser.ParseSyntax(source);
            root = syntax.Root;
            diagnostics = syntax.Diagnostics;
        }

        var outcome = LoadElaborationGuard.TryFindFirstUnresolvedLoad(root, out _)
            ? EditorToolingOutcome.BuiltWithUnavailableModules
            : EditorToolingOutcome.Built;
        var model = SemanticModelBuilder.Build(root);
        return new EditorToolingResult(outcome, model, root, diagnostics);
    }

    public static bool IsSyntheticName(string name)
        => name.Length == 0 || name.Contains('$', StringComparison.Ordinal);

    // ── Model invariants ─────────────────────────────────────────────────────

    /// <summary>
    /// Checks every property the semantic model must satisfy for the current source. A violation
    /// throws <see cref="EditorInvariantException"/>, which escapes to the fuzzing engine.
    /// </summary>
    public static void ValidateModel(string source, SemanticModel model)
    {
        ArgumentNullException.ThrowIfNull(source);
        ArgumentNullException.ThrowIfNull(model);

        var lineWidths = SourceSpanValidator.LineWidths(source);

        CheckOrdering(model);

        foreach (var occurrence in model.IdentifierOccurrences)
        {
            ValidateSpan(source, lineWidths, occurrence.Span, $"occurrence '{Safe(occurrence.Name)}'");
            CheckNoSynthetic(occurrence.Name, "identifier occurrence");
            CheckSlice(source, occurrence.Span, occurrence.Name, "occurrence");
        }

        foreach (var declaration in model.Declarations)
        {
            ValidateSpan(source, lineWidths, declaration.Span, $"declaration '{Safe(declaration.Name)}'");
            CheckNoSynthetic(declaration.Name, "declaration");
            CheckSlice(source, declaration.Span, declaration.Name, "declaration");
        }

        foreach (var resolution in model.IdentifierResolutions)
        {
            ValidateSpan(source, lineWidths, resolution.Occurrence.Span, $"resolution '{Safe(resolution.Occurrence.Name)}'");
            CheckNoSynthetic(resolution.Occurrence.Name, "resolution occurrence");
            CheckResolvedDeclaration(model, lineWidths, source, resolution);
            CheckBuiltin(resolution);
        }

        foreach (var property in model.PropertyInfos)
        {
            CheckNoSynthetic(property.Name, "property metadata");
            if (property.Declaration is { } declaration)
                ValidateSpan(source, lineWidths, declaration.Span, $"property '{Safe(property.Name)}' declaration");

            foreach (var parameter in property.Parameters)
                if (parameter.Span is { } parameterSpan)
                    ValidateSpan(source, lineWidths, parameterSpan, $"parameter '{Safe(parameter.Name)}' of '{Safe(property.Name)}'");

            foreach (var signature in property.Signatures)
                foreach (var parameter in signature.Parameters)
                    if (parameter.Span is { } parameterSpan)
                        ValidateSpan(source, lineWidths, parameterSpan, $"signature parameter '{Safe(parameter.Name)}'");

            foreach (var branch in property.ConditionalBranches)
                if (branch.HeadSpan is { } headSpan)
                    ValidateSpan(source, lineWidths, headSpan, $"branch head of '{Safe(property.Name)}'");
        }

        CheckLookupConsistency(model);
    }

    private static void CheckOrdering(SemanticModel model)
    {
        RequireSortedBySpan(model.IdentifierOccurrences.Select(o => o.Span), "identifier occurrences");
        RequireSortedBySpan(model.Declarations.Select(d => d.Span), "declarations");
        RequireSortedBySpan(model.IdentifierResolutions.Select(r => r.Occurrence.Span), "identifier resolutions");
    }

    private static void RequireSortedBySpan(IEnumerable<SourceSpan> spans, string what)
    {
        SourceSpan? previous = null;
        foreach (var span in spans)
        {
            if (previous is { } earlier && CompareSpan(earlier, span) > 0)
                throw new EditorInvariantException(
                    $"The model's {what} are not sorted by span: {SourceSpanValidator.Describe(previous)} " +
                    $"precedes {SourceSpanValidator.Describe(span)} out of order.");
            previous = span;
        }
    }

    private static void CheckResolvedDeclaration(
        SemanticModel model, int[] lineWidths, string source, IdentifierResolution resolution)
    {
        if (resolution.ResolvedDeclaration is not { } declaration)
            return;

        ValidateSpan(source, lineWidths, declaration.Span, $"resolved declaration of '{Safe(resolution.Occurrence.Name)}'");

        if (!string.Equals(declaration.Name, resolution.Occurrence.Name, StringComparison.Ordinal))
            throw new EditorInvariantException(
                $"Resolution of '{Safe(resolution.Occurrence.Name)}' points to a declaration named " +
                $"'{Safe(declaration.Name)}': tooling resolved an identifier to a differently named symbol.");

        if (!model.Declarations.Contains(declaration))
            throw new EditorInvariantException(
                $"Resolution of '{Safe(resolution.Occurrence.Name)}' points to a declaration " +
                $"{SourceSpanValidator.Describe(declaration.Span)} that is not among the model's declarations: " +
                "the target is outside the current source's declared symbols.");
    }

    private static void CheckBuiltin(IdentifierResolution resolution)
    {
        if (resolution.Classification != IdentifierClassification.Builtin)
            return;

        if (!AllowedBuiltinNames.Contains(resolution.Occurrence.Name))
            throw new EditorInvariantException(
                $"Tooling classified '{Safe(resolution.Occurrence.Name)}' as a builtin, but no such builtin exists in " +
                "the runtime metadata: an invented builtin symbol.");
    }

    private static void CheckLookupConsistency(SemanticModel model)
    {
        foreach (var declaration in model.Declarations)
        {
            if (!model.FindDeclarations(declaration.Name).Contains(declaration))
                throw new EditorInvariantException(
                    $"FindDeclarations('{Safe(declaration.Name)}') does not return a declaration the model lists.");
        }

        foreach (var property in model.PropertyInfos)
        {
            if (!model.FindProperties(property.Name).Contains(property))
                throw new EditorInvariantException(
                    $"FindProperties('{Safe(property.Name)}') does not return a property metadata object the model lists.");
        }

        foreach (var resolution in model.IdentifierResolutions)
        {
            var start = resolution.Occurrence.Span;
            var hit = model.FindResolutionAt(start.Start);
            if (hit is null)
                throw new EditorInvariantException(
                    $"FindResolutionAt returns nothing at the start {SourceSpanValidator.Describe(start)} of an " +
                    $"occurrence '{Safe(resolution.Occurrence.Name)}' the model itself recorded.");
        }
    }

    private static void ValidateSpan(string source, int[] lineWidths, SourceSpan span, string what)
    {
        var problem = SourceSpanValidator.Validate(span, lineWidths);
        if (problem is not null)
            throw new EditorInvariantException(
                $"The span of {what} is invalid for the {source.Length.ToString(CultureInfo.InvariantCulture)}-code-unit " +
                $"source: {SourceSpanValidator.Describe(span)} ({problem}).");
    }

    private static void CheckNoSynthetic(string name, string what)
    {
        if (IsSyntheticName(name))
            throw new EditorInvariantException(
                $"A synthetic/internal name '{Safe(name)}' leaked into {what}: only source-backed identifiers may surface.");
    }

    /// <summary>
    /// The source text under an occurrence's span must be exactly the reported name — proof the site
    /// is source-backed with an exact span and no invented text. The span is half-open, so the
    /// slice runs from the offset of its start to the offset of its exclusive end (which may be the
    /// source length). Skipped only where a carriage return inside the span region makes the offset
    /// mapping ambiguous, which never happens for an identifier token but is guarded against
    /// defensively.
    /// </summary>
    private static void CheckSlice(string source, SourceSpan span, string name, string what)
    {
        if (span.Start.Line != span.End.Line)
            return;

        var start = EditorCursor.OffsetAtLineColumn(source, span.Start.Line, span.Start.Column);
        var end = EditorCursor.OffsetAtLineColumn(source, span.End.Line, span.End.Column);
        if (start < 0 || end < 0 || end < start || end > source.Length)
            return;

        var slice = source[start..end];
        if (slice.Contains('\r', StringComparison.Ordinal))
            return;

        if (!string.Equals(slice, name, StringComparison.Ordinal))
            throw new EditorInvariantException(
                $"The source under a {what} span {SourceSpanValidator.Describe(span)} is '{Safe(slice)}' but the tooling " +
                $"reports the name '{Safe(name)}': the span and the reported identifier disagree.");
    }

    // ── Deterministic digest ─────────────────────────────────────────────────

    /// <summary>
    /// A full structural digest of a tooling request: the whole model plus the cursor query results.
    /// Two requests for the same source, cursor and mode must produce the identical digest.
    /// </summary>
    public static string Digest(EditorToolingResult result, int cursorLine, int cursorColumn, string lookupName)
    {
        var builder = new StringBuilder(1024);
        builder.Append("outcome:").Append(result.Outcome).Append('\n');
        builder.Append("diagnostics:").Append(result.Diagnostics.Count).Append('\n');

        var model = result.Model;
        builder.Append("occurrences:").Append(model.IdentifierOccurrences.Count).Append('\n');
        foreach (var occurrence in model.IdentifierOccurrences)
            builder.Append(' ').Append(occurrence.Kind).Append('|').Append(Span(occurrence.Span)).Append('|')
                   .Append(occurrence.Name).Append('\n');

        builder.Append("declarations:").Append(model.Declarations.Count).Append('\n');
        foreach (var declaration in model.Declarations)
            builder.Append(' ').Append(declaration.Kind).Append('|').Append(Span(declaration.Span)).Append('|')
                   .Append(declaration.Name).Append('\n');

        builder.Append("resolutions:").Append(model.IdentifierResolutions.Count).Append('\n');
        foreach (var resolution in model.IdentifierResolutions)
        {
            builder.Append(' ').Append(resolution.Classification).Append('|').Append(Span(resolution.Occurrence.Span))
                   .Append('|').Append(resolution.ResolvedDeclaration is { } d ? Span(d.Span) : "-")
                   .Append('|').Append(resolution.ResolvedProperty is { } p ? $"{p.Name}:{p.Shape}" : "-").Append('\n');
        }

        builder.Append("properties:").Append(model.PropertyInfos.Count).Append('\n');
        foreach (var property in model.PropertyInfos)
        {
            builder.Append(' ').Append(property.Name).Append('|').Append(property.Shape).Append('|')
                   .Append(property.IsPublic ? "public" : "private").Append('|').Append(property.Exposure).Append('|')
                   .Append(property.DisplaySignature).Append('|')
                   .Append(string.Join(',', property.Parameters.Select(parameter => $"{parameter.Kind}:{parameter.DisplayName}")))
                   .Append('\n');
        }

        var cursor = new SourcePosition(cursorLine, cursorColumn);
        var resolutionAt = model.FindResolutionAt(cursor);
        builder.Append("cursorResolution:")
               .Append(resolutionAt is null ? "none" : $"{resolutionAt.Classification}|{Span(resolutionAt.Occurrence.Span)}")
               .Append('\n');

        var propertyAt = model.FindPropertyAt(cursor);
        builder.Append("cursorProperty:").Append(propertyAt is null ? "none" : $"{propertyAt.Name}:{propertyAt.Shape}").Append('\n');

        builder.Append("lookupResolutions:").Append(model.FindResolutions(lookupName).Count).Append('\n');
        builder.Append("lookupDeclarations:").Append(model.FindDeclarations(lookupName).Count).Append('\n');
        builder.Append("lookupProperties:").Append(model.FindProperties(lookupName).Count).Append('\n');

        return builder.ToString();
    }

    private static string Span(SourceSpan span)
        => $"{span.Start.Line}:{span.Start.Column}-{span.End.Line}:{span.End.Column}";

    private static int CompareSpan(SourceSpan x, SourceSpan y)
    {
        var byStart = x.Start.CompareTo(y.Start);
        return byStart != 0 ? byStart : x.End.CompareTo(y.End);
    }

    /// <summary>Diagnostic/identifier text may contain an isolated surrogate; keep reports well-formed.</summary>
    private static string Safe(string text)
    {
        var builder = new StringBuilder(text.Length);
        foreach (var c in text) builder.Append(c is >= ' ' and <= '~' ? c : '?');
        return builder.ToString();
    }
}
