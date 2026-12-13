namespace KatLang;

/// <summary>
/// Unified public error type representing parse, evaluation, and display-rendering errors.
/// <see cref="Message"/> is the human-readable rendering; the supported host
/// classification channel is <see cref="Code"/> (with <see cref="InnermostEvalError"/>,
/// <see cref="Source"/> and <see cref="IsResourceLimit"/> for structured access), never message text.
/// </summary>
public sealed class KatLangError
{
    /// <summary>
    /// The human-readable, English error text. Presentation only: its wording may improve
    /// between KatLang versions, so classify errors through <see cref="Code"/> and locate
    /// them through <see cref="Span"/>, never by parsing this text. It is diagnostic data, not
    /// terminal-safe text: it can quote source text and string values verbatim, control
    /// characters and line breaks included, so write <see cref="ToTerminalSafeString"/> to a
    /// terminal or plain-text log instead.
    /// </summary>
    public string Message { get; }

    /// <summary>
    /// The error's location in the document whose result carries it — the half-open
    /// <see cref="SourceSpan"/> of the diagnostic or of the expression the evaluation error is
    /// positioned at (<see cref="EvalError.Span"/> after the attach-if-missing law) — or
    /// <see langword="null"/> for an error with no position in this document. Every span a
    /// result exposes belongs to that result's coordinate space: an error inside a loaded module
    /// is positioned at the local demand (the demanding expression, load site, or import site)
    /// or is unpositioned, never at a module-relative or fabricated coordinate.
    /// </summary>
    public SourceSpan? Span { get; }

    /// <summary>
    /// Stable machine-readable classification of this error's semantic family.
    /// For an evaluation error this is <see cref="EvalError.Code"/> of
    /// <see cref="Source"/> (contextual wrappers resolve to the underlying
    /// family); for a front-end error it mirrors the diagnostic's
    /// <see cref="DiagnosticCode"/>. Errors produced by KatLang itself never
    /// carry <see cref="KatLangErrorCode.Unspecified"/>; only an error
    /// projected from an externally constructed diagnostic with an unset code
    /// does.
    /// </summary>
    public KatLangErrorCode Code { get; }

    /// <summary>
    /// The original structured evaluation error this facade was projected from
    /// — the same <see cref="EvalError"/> instance, context wrappers included —
    /// including <see cref="EvalError.DisplayLengthLimitExceeded"/> for display refusal,
    /// or <c>null</c> for an error originating from a front-end
    /// <see cref="Diagnostic"/>, whose stable identity is still available
    /// through <see cref="Code"/>. This preserves the pre-existing public error
    /// hierarchy exactly; it does not add a deep-immutability guarantee to
    /// caller-supplied <see cref="IReadOnlyList{T}"/> payloads or reconstruct
    /// them with different backing identity. <see cref="InnermostEvalError"/> is the
    /// error beneath its <see cref="EvalError.WithContext"/> frames.
    /// </summary>
    public EvalError? Source { get; }

    /// <summary>
    /// The error beneath every <see cref="EvalError.WithContext"/> frame of <see cref="Source"/>: the
    /// failure's own structured payload, such as the <see cref="EvalError.LocalOnlyProperty"/> of a
    /// refused alias reuse with its <see cref="EvalError.LocalOnlyProperty.Reason"/>, without walking
    /// <see cref="EvalError.WithContext.Inner"/>.
    /// <list type="bullet">
    /// <item>When <see cref="Source"/> is a context frame, this is the original instance its innermost
    /// frame wraps (the same object a walk of <see cref="EvalError.WithContext.Inner"/> reaches, not a
    /// copy), never a context frame.</item>
    /// <item>When <see cref="Source"/> is not a context frame, this is <see cref="Source"/> itself. A
    /// display-length failure (<see cref="DisplayRendering.LimitError"/>) is such an error: both members are its
    /// <see cref="EvalError.DisplayLengthLimitExceeded"/>, whose <see cref="EvalError.DisplayLengthLimitExceeded.Limit"/>
    /// is the limit the rendering enforced.</item>
    /// <item><see langword="null"/> exactly when <see cref="Source"/> is <see langword="null"/>: an error projected
    /// from a front-end <see cref="Diagnostic"/>, such as every error of a <see cref="RunResult.ParseFailure"/>,
    /// has no evaluation payload. <see cref="Code"/> classifies it and <see cref="Span"/> locates it.</item>
    /// </list>
    /// <para>Use <see cref="Code"/> to classify; for an evaluation error it equals the
    /// <see cref="EvalError.Code"/> of the error this property returns. Use this property for the payload of that
    /// classification. Use <see cref="Source"/> for the complete error: the chain of context frames with their
    /// contexts and spans, which <see cref="Message"/> renders, and the value to compare or rebuild. Use
    /// <see cref="Span"/> for the location in the document. The innermost error's own <see cref="EvalError.Span"/>
    /// positions the failing operation when it has one, can be absent, and can differ from <see cref="Span"/>,
    /// which is <see cref="Source"/>'s span. The innermost error can be an instance of a variant internal to
    /// KatLang, as <see cref="Source"/> can, so a switch over it keeps a catch-all arm.</para>
    /// <para>It reads the error the outermost frame recorded when it was built, so every read takes constant
    /// work and constant stack space at any nesting depth, allocates nothing and returns the same instance.
    /// It changes nothing: <see cref="Source"/> keeps the original error with its complete context chain,
    /// and <see cref="Code"/>, <see cref="Span"/>, <see cref="Message"/> and <see cref="IsResourceLimit"/>
    /// are unchanged.</para>
    /// </summary>
    public EvalError? InnermostEvalError => Source?.UnwrapContext();

    private readonly Diagnostic? _diagnostic;

    /// <summary>
    /// True when this error is a host resource-limit outcome of evaluation or display rendering.
    /// Display overflow is reported by <see cref="DisplayRendering.LimitError"/> and does not
    /// turn a successful evaluation into a <see cref="RunResult.EvalFailure"/>.
    /// Delegates to the one authoritative classifier,
    /// <see cref="EvalError.IsResourceLimit"/>, so it resolves through
    /// contextual wrappers and never inspects message text. Source-processing refusals
    /// are not classified as resource limits: eager refusals are front-end diagnostics;
    /// refusals during deferred module materialization are evaluation-time load errors that
    /// stop the run but never become a non-match or an alternative success (Q-71). Host
    /// cancellation throws <see cref="OperationCanceledException"/> instead of
    /// producing an error value at all. An evaluation resource-limit failure is always the
    /// run's own outcome: evaluation reached the limit and stopped there, and no argument the
    /// program ignored could absorb it, so a run that succeeds never reached one.
    /// </summary>
    public bool IsResourceLimit => Source?.IsResourceLimit ?? false;

    private KatLangError(
        string message, SourceSpan? span, KatLangErrorCode code, EvalError? source, Diagnostic? diagnostic = null)
    {
        Message = message;
        Span = span;
        Code = code;
        Source = source;
        _diagnostic = diagnostic;
    }

    /// <summary>
    /// Projects a front-end <see cref="Diagnostic"/> (for example one of
    /// <see cref="ParseResult.Diagnostics"/>) onto the unified error facade: the same message
    /// and span, <see cref="Code"/> mirroring <see cref="Diagnostic.Code"/>, and
    /// <see cref="Source"/> <see langword="null"/>. This is how <see cref="RunResult.ParseFailure"/>
    /// errors are produced, so a host that parses with <see cref="Parser"/> can render its
    /// diagnostics exactly as a run would.
    /// </summary>
    /// <exception cref="ArgumentNullException"><paramref name="diag"/> is null.</exception>
    public static KatLangError FromDiagnostic(Diagnostic diag)
    {
        ArgumentNullException.ThrowIfNull(diag);
        return new(diag.Message, diag.Span, MapDiagnosticCode(diag.Code), source: null, diagnostic: diag);
    }

    /// <summary>
    /// Projects a structured evaluation error (for example the <see cref="EvalResult{T}.Error"/>
    /// of a direct <see cref="Evaluator"/> run) onto the unified error facade: the rendered
    /// message a run would report, its <see cref="EvalError.Span"/>, <see cref="Code"/> from
    /// <see cref="EvalError.Code"/>, and <see cref="Source"/> referencing
    /// <paramref name="error"/> itself.
    /// </summary>
    /// <exception cref="ArgumentNullException"><paramref name="error"/> is null.</exception>
    public static KatLangError FromEvalError(EvalError error)
        => FromRunEvalError(error, CancellationToken.None);

    /// <summary>
    /// <see cref="FromEvalError"/> on a run's outcome projection (<c>KatLangEngine.ProjectEvaluationOutcome</c>): the same
    /// error and message, with <paramref name="evaluationCancellationToken"/> — the run's evaluation token — observed before
    /// rendering, at each inferred note and after rendering, including cancellation during the final suggestion.
    /// </summary>
    internal static KatLangError FromRunEvalError(EvalError error, CancellationToken evaluationCancellationToken)
    {
        ArgumentNullException.ThrowIfNull(error);
        evaluationCancellationToken.ThrowIfCancellationRequested();
        var message = AppendOutputSpreadNotes(
            AppendInferredImplicitParameterNotes(FormatEvalError(error), error, renderFragment: null, evaluationCancellationToken),
            error);
        evaluationCancellationToken.ThrowIfCancellationRequested();
        return new(message, error.Span, error.Code, error);
    }

    /// <summary>
    /// Appends the notes of declaration-level output spreading (<see cref="EvalError.OutputSpreadNotes"/>) carried
    /// by the terminal error: one line per argument slot the front end spread because its callee is declared with
    /// <c>*</c>, naming the written call, the declaration and its line, and the way to pass the output as one value.
    /// </summary>
    private static string AppendOutputSpreadNotes(string message, EvalError error, Func<string, string>? renderFragment = null)
    {
        var terminal = error;
        while (terminal is EvalError.WithContext withContext)
            terminal = withContext.Inner;
        if (terminal.OutputSpreadNotes is not { Count: > 0 } notes)
            return message;

        var builder = new System.Text.StringBuilder(message);
        foreach (var note in notes)
            builder.Append('\n').Append(RenderFragment(FormatOutputSpreadNote(note), renderFragment));
        return builder.ToString();
    }

    private static string FormatOutputSpreadNote(OutputSpreadNote note)
    {
        var call = ExprNameRenderer.BoundName(note.CallText);
        var declaration = ExprNameRenderer.BoundName(note.DeclarationName);
        var supplies = note.SuppliedCount switch
        {
            null => "is spread into separate arguments",
            0 => "supplies no arguments",
            1 => "supplies 1 argument",
            var count => $"supplies {count.Value.ToString(System.Globalization.CultureInfo.InvariantCulture)} arguments",
        };
        var line = note.DeclarationLine is { } at
            ? $" (line {at.ToString(System.Globalization.CultureInfo.InvariantCulture)})"
            : "";
        return $"Note: `{call}` {supplies} here because `{declaration}` is declared with `*`{line}. "
            + $"To pass its output as one value, write `{{ {call} }}`.";
    }

    /// <summary>
    /// Presentation seam behind <see cref="ToTerminalSafeString"/>: render untrusted single-line
    /// fragments before the owning formatter inserts its structural line separators. The public
    /// message and original error are unchanged. Never infer trusted newlines from already
    /// joined text.
    /// </summary>
    internal string RenderDiagnostic(Func<string, string> renderFragment)
    {
        var message = Source is { } source
            ? AppendOutputSpreadNotes(
                AppendInferredImplicitParameterNotes(
                    FormatEvalError(source, renderFragment), source, renderFragment, CancellationToken.None),
                source,
                renderFragment)
            : _diagnostic is { } diagnostic ? diagnostic.RenderMessage(renderFragment) : renderFragment(Message);
        return Span is { } span ? $"[{span.Start.Line}:{span.Start.Column}] {message}" : message;
    }

    private static string RenderFragment(string text, Func<string, string>? renderFragment)
        => renderFragment is null ? text : renderFragment(text);

    private static string RenderLines(string first, string second, Func<string, string>? renderFragment)
        => RenderFragment(first, renderFragment) + "\n" + RenderFragment(second, renderFragment);

    /// <summary>
    /// Total mapping from front-end <see cref="DiagnosticCode"/> families to the
    /// facade <see cref="KatLangErrorCode"/>. The mapping is name-preserving:
    /// every declared diagnostic family has the same-named facade member
    /// (mechanically pinned by tests), and <see cref="DiagnosticCode.Unspecified"/>
    /// maps to <see cref="KatLangErrorCode.Unspecified"/>. An undeclared numeric
    /// value (an external cast) also maps to Unspecified — the compatibility
    /// state for host-created diagnostics. A declared future family without an
    /// explicit arm fails loudly instead of leaking Unspecified from a
    /// KatLang-produced diagnostic.
    /// </summary>
    internal static KatLangErrorCode MapDiagnosticCode(DiagnosticCode code)
        => code switch
        {
            DiagnosticCode.Unspecified => KatLangErrorCode.Unspecified,
            DiagnosticCode.UnexpectedCharacter => KatLangErrorCode.UnexpectedCharacter,
            DiagnosticCode.UnterminatedStringLiteral => KatLangErrorCode.UnterminatedStringLiteral,
            DiagnosticCode.NumberLiteralTooLarge => KatLangErrorCode.NumberLiteralTooLarge,
            DiagnosticCode.UnexpectedToken => KatLangErrorCode.UnexpectedToken,
            DiagnosticCode.UnsupportedSemicolon => KatLangErrorCode.UnsupportedSemicolon,
            DiagnosticCode.NestingTooDeep => KatLangErrorCode.NestingTooDeep,
            DiagnosticCode.ExpressionChainTooDeep => KatLangErrorCode.ExpressionChainTooDeep,
            DiagnosticCode.DuplicateProperty => KatLangErrorCode.DuplicateProperty,
            DiagnosticCode.DeclarationInParentheses => KatLangErrorCode.DeclarationInParentheses,
            DiagnosticCode.InvalidOpenDeclaration => KatLangErrorCode.InvalidOpenDeclaration,
            DiagnosticCode.InvalidOpenTargetList => KatLangErrorCode.InvalidOpenTargetList,
            DiagnosticCode.BadOpenForm => KatLangErrorCode.BadOpenForm,
            DiagnosticCode.DuplicateBranchPattern => KatLangErrorCode.DuplicateBranchPattern,
            DiagnosticCode.BranchArityMismatch => KatLangErrorCode.BranchArityMismatch,
            DiagnosticCode.BranchOutputArityMismatch => KatLangErrorCode.BranchOutputArityMismatch,
            DiagnosticCode.ClauseVisibilityMismatch => KatLangErrorCode.ClauseVisibilityMismatch,
            DiagnosticCode.InvalidGraceMarker => KatLangErrorCode.InvalidGraceMarker,
            DiagnosticCode.InvalidCollectMarker => KatLangErrorCode.InvalidCollectMarker,
            DiagnosticCode.InvalidCollectingBinding => KatLangErrorCode.InvalidCollectingBinding,
            DiagnosticCode.MisplacedSpread => KatLangErrorCode.MisplacedSpread,
            DiagnosticCode.ArityMismatch => KatLangErrorCode.ArityMismatch,
            DiagnosticCode.ExplicitParametersRequireOutput => KatLangErrorCode.ExplicitParametersRequireOutput,
            DiagnosticCode.UndeclaredIdentifier => KatLangErrorCode.UndeclaredIdentifier,
            DiagnosticCode.AstDepthLimitExceeded => KatLangErrorCode.AstDepthLimitExceeded,
            DiagnosticCode.AstCycleDetected => KatLangErrorCode.AstCycleDetected,
            DiagnosticCode.SourceLengthExceeded => KatLangErrorCode.SourceLengthExceeded,
            DiagnosticCode.AggregateSourceLengthExceeded => KatLangErrorCode.AggregateSourceLengthExceeded,
            DiagnosticCode.ModuleImportDepthExceeded => KatLangErrorCode.ModuleImportDepthExceeded,
            DiagnosticCode.ModuleCountExceeded => KatLangErrorCode.ModuleCountExceeded,
            DiagnosticCode.ModuleNestingTooDeep => KatLangErrorCode.ModuleNestingTooDeep,
            DiagnosticCode.ModuleElaborationStackExhausted => KatLangErrorCode.ModuleElaborationStackExhausted,
            DiagnosticCode.InvalidLoadDirective => KatLangErrorCode.InvalidLoadDirective,
            DiagnosticCode.InvalidLoadUrl => KatLangErrorCode.InvalidLoadUrl,
            DiagnosticCode.LoadCycle => KatLangErrorCode.LoadCycle,
            DiagnosticCode.LoadFetchFailed => KatLangErrorCode.LoadFetchFailed,
            DiagnosticCode.InvalidLoadedSource => KatLangErrorCode.InvalidLoadedSource,
            DiagnosticCode.LoadElaborationUnavailable => KatLangErrorCode.LoadElaborationUnavailable,
            DiagnosticCode.InternalError => KatLangErrorCode.InternalError,
            DiagnosticCode.ParameterPropertyCollision => KatLangErrorCode.ParameterPropertyCollision,
            DiagnosticCode.InvalidSpreadMarker => KatLangErrorCode.InvalidSpreadMarker,
            DiagnosticCode.UnseparatedSameLineItem => KatLangErrorCode.UnseparatedSameLineItem,
            DiagnosticCode.OpenTargetIsParameter => KatLangErrorCode.OpenTargetIsParameter,
            DiagnosticCode.InvalidNumberLiteral => KatLangErrorCode.InvalidNumberLiteral,
            DiagnosticCode.IllegalInOpen => KatLangErrorCode.IllegalInOpen,
            DiagnosticCode.UnresolvedOpenTarget => KatLangErrorCode.UnresolvedOpenTarget,
            DiagnosticCode.DiagnosticCountExceeded => KatLangErrorCode.DiagnosticCountExceeded,
            DiagnosticCode.SingletonSequencePattern => KatLangErrorCode.SingletonSequencePattern,
            DiagnosticCode.UnforwardableParameter => KatLangErrorCode.UnforwardableParameter,
            DiagnosticCode.UnliftableClauseFamily => KatLangErrorCode.UnliftableClauseFamily,
            DiagnosticCode.UnforwardableCallable => KatLangErrorCode.UnforwardableCallable,
            DiagnosticCode.AmbiguousOpen => KatLangErrorCode.AmbiguousOpen,
            DiagnosticCode.RetiredColonSelection => KatLangErrorCode.RetiredColonSelection,
            DiagnosticCode.InvalidMetaParameter => KatLangErrorCode.InvalidMetaParameter,
            DiagnosticCode.SelfDependentInferredParameters => KatLangErrorCode.SelfDependentInferredParameters,
            DiagnosticCode.StaticStructureLimitExceeded => KatLangErrorCode.StaticStructureLimitExceeded,
            DiagnosticCode.UnboundLoadReference => KatLangErrorCode.UnboundLoadReference,
            DiagnosticCode.UnsupportedDoubleQuotedString => KatLangErrorCode.UnsupportedDoubleQuotedString,
            DiagnosticCode.DetachedOutputSpreadMarker => KatLangErrorCode.DetachedOutputSpreadMarker,
            DiagnosticCode.RepeatedOutputSpreadMarker => KatLangErrorCode.RepeatedOutputSpreadMarker,
            DiagnosticCode.OutputSpreadMarkerOnAlias => KatLangErrorCode.OutputSpreadMarkerOnAlias,
            DiagnosticCode.MixedOutputSpreadMarkers => KatLangErrorCode.MixedOutputSpreadMarkers,
            DiagnosticCode.OutputSpreadMarkerOnDeconstructionTarget => KatLangErrorCode.OutputSpreadMarkerOnDeconstructionTarget,
            DiagnosticCode.OutputSpreadReferenceNeedsCall => KatLangErrorCode.OutputSpreadReferenceNeedsCall,
            DiagnosticCode.DeferredBranchForwardsEnclosingParameter => KatLangErrorCode.DeferredBranchForwardsEnclosingParameter,
            DiagnosticCode.UnreachableClauseAfterCatchAll => KatLangErrorCode.UnreachableClauseAfterCatchAll,
            DiagnosticCode.ReservedLoadBinding => KatLangErrorCode.ReservedLoadBinding,
            DiagnosticCode.LocalOnlyProperty => KatLangErrorCode.LocalOnlyProperty,
            _ when !Enum.IsDefined(code) => KatLangErrorCode.Unspecified,
            _ => throw new InvalidOperationException(
                $"Unhandled declared {nameof(DiagnosticCode)} family in {nameof(KatLangError)}: {code}. "
                + $"Map it to a {nameof(KatLangErrorCode)} family explicitly."),
        };

    /// <summary>
    /// Appends the diagnostic notes carried by an arity/unresolved-parameter
    /// error whose callee parameters were inferred from unresolved identifiers
    /// (see <see cref="ImplicitParameterProvenance"/>), so the rendered message
    /// identifies the original misspelled names, their source locations, and
    /// conservative near-miss suggestions instead of hiding them behind a
    /// generic count mismatch.
    /// <list type="bullet">
    /// <item>Unresolved-implicit-parameter failures already enumerate the
    /// inferred names, so only suggestions are appended — plus, for a name
    /// that was the misspelled member of a dot edge on a statically known
    /// receiver, the receiver-aware explanation (a single such name already
    /// carries it in the main message; see <see cref="FormatUnresolvedImplicitParams"/>).</item>
    /// <item>An arity mismatch with a rendered signature already displays the
    /// parameter names, so only informative notes — a suggestion, or a
    /// receiver-aware origin — are appended; the signatureless
    /// property/value-access phrasing hides the names entirely, so every note
    /// is rendered with its origin location.</item>
    /// <item>The rejected zero-argument demand of a bare formula read that a closed
    /// parameter list left unlifted (<see cref="EvalError.ArityMismatch.ForwardingGap"/>)
    /// first explains why the callee received no arguments and offers the explicit call
    /// (<see cref="FormatClosedListForwardingGap"/>); its notes follow, and only strong
    /// near-misses stay beside that explanation (<see cref="KeepsSuggestionBesideForwardingGap"/>).</item>
    /// </list>
    /// Suggestions are read under ONE <see cref="MessageSuggestionAllowance"/> for the message, in note order: a note
    /// past it is rendered exactly as a note without a suggestion, so the work is bounded per message and the text
    /// is the same for every rendering of the error. <paramref name="cancellationToken"/> is the run's evaluation
    /// token on the run's projection path, observed before each suggestion read, and none elsewhere.
    /// </summary>
    private static string AppendInferredImplicitParameterNotes(
        string message, EvalError error, Func<string, string>? renderFragment, CancellationToken cancellationToken)
    {
        var terminal = error;
        while (terminal is EvalError.WithContext withContext)
            terminal = withContext.Inner;

        var allowance = new MessageSuggestionAllowance();
        switch (terminal)
        {
            case EvalError.UnresolvedImplicitParams { InferredImplicitParameters: { Count: > 0 } notes } unresolved:
                {
                    var single = unresolved.ParamNames.Count == 1;
                    var shared = notes.Any(static note => note.CycleOrigin is not null);
                    HashSet<string>? suggested = null;
                    var builder = new System.Text.StringBuilder(message);
                    foreach (var note in notes)
                    {
                        cancellationToken.ThrowIfCancellationRequested();
                        if (note.CycleOrigin is { } cycle)
                        {
                            builder.Append('\n').Append(RenderFragment(FormatCycleOrigin(note.Name, cycle), renderFragment));
                            continue;
                        }

                        if ((!single || shared) && note.DotMemberOrigin is { } origin)
                        {
                            builder.Append('\n');
                            builder.Append(RenderFragment(FormatDotMemberFallbackInference(note.Name, origin.ReceiverDescription, note.Span), renderFragment));
                        }

                        if (allowance.SuggestedName(note) is not { } suggestion || !(suggested ??= []).Add($"{note.Name}\n{suggestion}"))
                            continue;

                        builder.Append('\n');
                        builder.Append(RenderFragment(single
                            ? $"Did you mean '{suggestion}'?"
                            : $"Did you mean '{suggestion}' instead of '{note.Name}'?", renderFragment));
                    }

                    return builder.ToString();
                }

            case EvalError.ArityMismatch arity when arity.ForwardingGap is not null || arity.InferredImplicitParameters is { Count: > 0 }:
                {
                    var signatureShown = arity.Signature is not null;
                    var gap = arity.ForwardingGap;
                    var builder = new System.Text.StringBuilder(message);

                    // The read's own explanation comes first: why the callee received zero arguments here, and the repair.
                    if (gap is not null)
                        builder.Append('\n').Append(RenderFragment(FormatClosedListForwardingGap(gap), renderFragment));

                    HashSet<string>? missingNames = null;
                    foreach (var note in arity.InferredImplicitParameters ?? [])
                    {
                        cancellationToken.ThrowIfCancellationRequested();
                        if (note.CycleOrigin is { } cycle)
                        {
                            builder.Append('\n').Append(RenderFragment(FormatCycleOrigin(note.Name, cycle), renderFragment));
                            continue;
                        }

                        // Charged exactly as without the explanation; beside it, only strong evidence is offered.
                        var suggestedName = allowance.Suggestion(note) is { } offered
                            && (gap is null || KeepsSuggestionBesideForwardingGap(offered, note, gap, ref missingNames))
                                ? offered.EligibleName
                                : null;
                        if (signatureShown && suggestedName is null && note.DotMemberOrigin is null)
                            continue;

                        builder.Append('\n');
                        builder.Append(RenderFragment(note.Span is { } noteSpan
                            ? $"An implicit parameter '{note.Name}' was inferred at [{noteSpan.Start.Line}:{noteSpan.Start.Column}]."
                            : $"An implicit parameter '{note.Name}' was inferred from an unresolved name.", renderFragment));
                        if (note.DotMemberOrigin is { } origin)
                        {
                            builder.Append('\n');
                            builder.Append(RenderFragment(FormatDotMemberFallbackInference(note.Name, origin.ReceiverDescription, at: null), renderFragment));
                        }

                        if (suggestedName is { } suggestion)
                            builder.Append('\n').Append(RenderFragment($"Did you mean '{suggestion}'?", renderFragment));
                    }

                    return builder.ToString();
                }

            default:
                return message;
        }
    }

    /// <summary>
    /// The first guidance of a bare formula read that a closed parameter list left without arguments
    /// (<see cref="ClosedListForwardingGap"/>): the read supplies nothing, ONLY the names nothing in scope could pass
    /// (in the callee's declaration order, rendered within the name bound), and the repair — an explicit call whose
    /// arguments the programmer chooses.
    /// </summary>
    private static string FormatClosedListForwardingGap(ClosedListForwardingGap gap)
    {
        var read = ExprNameRenderer.BoundName(gap.ReadName);
        var names = ImplicitArgumentResolver.FormatQuotedNameList(gap.MissingNames);
        var unavailable = gap.MissingNames.Count == 1
            ? $"There is no parameter named {names} in scope to pass to it."
            : $"There are no parameters named {names} in scope to pass to it.";
        return $"Reading '{read}' here supplies no arguments. {unavailable} Call '{read}' explicitly with the values you want to pass.";
    }

    /// <summary>
    /// Whether a near-miss stays beside the closed list's forwarding explanation, as secondary guidance: receiver-member
    /// evidence (a member of the statically known receiver the written dot edge missed) always does, and a bare lexical
    /// correction does only for a name nothing in scope supplies that it changes in case alone or by one edit, an
    /// adjacent transposition included (<see cref="NameSuggestion.IsOneEditLexicalCorrection"/>, the distance the
    /// selection already computed). A weaker lexical near-miss, or one for a name the scope does supply, would point
    /// away from the repair the explanation names.
    /// </summary>
    private static bool KeepsSuggestionBesideForwardingGap(
        NameSuggestion suggestion, ImplicitParameterProvenance note, ClosedListForwardingGap gap, ref HashSet<string>? missingNames)
    {
        if (suggestion.IsReceiverMember)
            return true;
        if (!suggestion.IsOneEditLexicalCorrection)
            return false;
        missingNames ??= new HashSet<string>(gap.MissingNames, StringComparer.Ordinal);
        return missingNames.Contains(note.Name);
    }

    /// <summary>
    /// The report of a shared cycle origin (R1): the recursive group and every source that supplies the name. The group and
    /// the sources are sets, printed in their canonical order; no one of them is singled out, and a long group is shortened.
    /// </summary>
    private static string FormatCycleOrigin(string name, ParameterCycleOrigin cycle)
    {
        const int Shown = 8;
        static string Listed(IReadOnlyList<string> items)
        {
            var quoted = items.Take(Shown).Select(static item => $"'{ExprNameRenderer.BoundName(item)}'");
            var more = items.Count - Shown;
            return more > 0 ? string.Join(", ", quoted) + $" and {more} more" : string.Join(", ", quoted);
        }

        var group = Listed(cycle.Members.Select(static member => member.Path).ToArray());
        if (cycle.Roots.Count == 0)
            return $"Parameter '{name}' is inferred around the recursive group {group}; no source declaration supplies it.";
        var sources = cycle.Roots.Take(Shown).Select(static root => root.Span is { } span
            ? $"'{ExprNameRenderer.BoundName(root.Provider)}' at [{span.Start.Line}:{span.Start.Column}]"
            : $"'{ExprNameRenderer.BoundName(root.Provider)}'");
        var others = cycle.Roots.Count - Shown;
        return $"Parameter '{name}' is inferred around the recursive group {group}; it comes from {string.Join(", ", sources)}"
            + (others > 0 ? $" and {others} more." : ".");
    }

    /// <summary>
    /// The message of <paramref name="error"/>: a tailored message when the error has one of the
    /// recognized shapes (<see cref="TryFormatRecognizedShape"/>), otherwise
    /// <c>{context}: {message of the inner error}</c> for a context frame and the variant's own
    /// message for every other error (<see cref="FormatUnframedEvalError"/>).
    ///
    /// <para>STACK-SAFE AND LINEAR. That definition is a recursion on the inner error, and it was
    /// written as one: a native call per context frame, the text joined again at every level, and
    /// three recognizers that search the whole remaining chain asked again at every level. A run's
    /// own chains are bounded by its depth limit, but a host can build a longer one (this is the
    /// formatter behind the public <see cref="FromEvalError"/>). The loop below produces the same
    /// text — the same fragments, rendered in the same order — in one builder. The chain-searching
    /// recognizers are asked ONCE, for the outermost error: each matches a chain exactly when some
    /// frame of it has the shape, so one that found nothing in the whole chain finds nothing in
    /// any inner part of it, and asking again below could never change the answer.</para>
    /// </summary>
    internal static string FormatEvalError(EvalError error, Func<string, string>? renderFragment = null)
    {
        if (TryFormatRecognizedShape(error, renderFragment, searchChain: true, out var recognized))
            return recognized;
        if (error is not EvalError.WithContext frame)
            return FormatUnframedEvalError(error, renderFragment);

        var builder = new System.Text.StringBuilder();
        while (true)
        {
            builder.Append(RenderFragment(frame.Context, renderFragment)).Append(": ");
            var inner = frame.Inner;
            if (TryFormatRecognizedShape(inner, renderFragment, searchChain: false, out recognized))
                return builder.Append(recognized).ToString();
            if (inner is not EvalError.WithContext next)
                return builder.Append(FormatUnframedEvalError(inner, renderFragment)).ToString();

            frame = next;
        }
    }

    /// <summary>
    /// The shapes with a tailored message, tried in ONE fixed order: an error, or a context frame
    /// around a particular inner error, that reads better as one sentence than as
    /// <c>{context}: {inner message}</c>. Most look at the error and its inner error only. Three
    /// search every frame of the chain (an assignment-deconstruction, a structural-pattern and a
    /// reduce-accumulator frame may sit below ordinary call and property frames) and are tried only
    /// when <paramref name="searchChain"/> is set; <see cref="FormatEvalError"/> sets it for the
    /// outermost error alone. The order is the order the formatter always tried them in, and a
    /// test restates the former per-frame recursion over this method to hold the loop to it.
    /// </summary>
    internal static bool TryFormatRecognizedShape(
        EvalError error, Func<string, string>? renderFragment, bool searchChain, out string message)
    {
        // The missing-output messages are two lines, rendered fragment by fragment by their own
        // builders; every other tailored message is one fragment, rendered here.
        if (TryFormatDotCallUnknownName(error, out var fragment)
            || TryFormatLocalOnlyProperty(error, out fragment))
        {
            message = RenderFragment(fragment, renderFragment);
            return true;
        }

        if (TryFormatMissingOutput(error, out message, renderFragment))
            return true;

        if (TryFormatLoopStateArityMismatch(error, out fragment)
            || (searchChain && TryFormatDeconstructionBindingMismatch(error, out fragment))
            || (searchChain && TryFormatStructuralPatternBindingMismatch(error, out fragment))
            || TryFormatArityMismatch(error, out fragment)
            || TryFormatUnresolvedImplicitParams(error, out fragment)
            || (searchChain && TryFormatReduceInitialAccumulator(error, out fragment))
            || TryFormatComputedDotCallee(error, out fragment))
        {
            message = RenderFragment(fragment, renderFragment);
            return true;
        }

        message = string.Empty;
        return false;
    }

    /// <summary>
    /// The own message of an error that is not a context frame (a frame is written by
    /// <see cref="FormatEvalError"/>, which never passes one).
    /// </summary>
    internal static string FormatUnframedEvalError(EvalError error, Func<string, string>? renderFragment)
    {
        string Text(string text) => RenderFragment(text, renderFragment);

        // Compiler-exhaustive over the closed EvalError hierarchy: a new variant
        // fails this build until it has a message, instead of silently rendering
        // through a catch-all as its record ToString().
        return error switch
        {
            EvalError.UnknownName e => Text($"Unknown name: {e.Name}"),
            EvalError.UnknownProperty e => Text($"Unknown property '{e.PropertyName}' on {e.ObjectDesc}"),
            EvalError.NotPublicProperty e => Text($"Property '{e.PropertyName}' on {e.ObjectDesc} is not public"),
            EvalError.LocalOnlyProperty e => Text(FormatLocalOnlyProperty(e)),
            EvalError.NotAnAlgorithm e => Text(FormatNotAnAlgorithm(e.Description)),
            EvalError.IllegalInOpen e => Text($"Illegal in open: {e.Reason}"),
            EvalError.BadOpenForm e => Text($"Bad open form: {e.Reason}"),
            EvalError.IllegalInEval e => Text($"Illegal in eval: {e.Reason}"),
            EvalError.DemandCycle => "Demand cycle: the argument depends on its own value while it is being evaluated.",
            EvalError.AmbiguousOpen e => Text($"Ambiguous open '{e.Name}': provided by {string.Join(", ", e.Providers)}"),
            EvalError.ArityMismatch e => Text(FormatArityMismatch(e)),
            EvalError.VariadicArityMismatch e => Text(FormatVariadicArityMismatch(e)),
            EvalError.BadArity => "Bad arity",
            EvalError.TypeMismatch e => Text($"Type mismatch: {e.Message}"),
            EvalError.BadIndex => "Bad index",
            EvalError.DivByZero => "Division by zero",
            EvalError.NoMatchingBranch e => Text($"No matching branch for '{e.AlgorithmName}'"),
            EvalError.BranchArityMismatch e =>
                Text($"All branches of conditional algorithm '{e.AlgorithmName}' must have the same top-level pattern arity. " +
                $"Expected {e.Expected} (from first branch), but a branch has arity {e.Actual}"),
            EvalError.BranchOutputArityMismatch e =>
                Text($"All branches of conditional algorithm '{e.AlgorithmName}' must have the same top-level output arity. " +
                $"Expected {e.Expected} (from first branch), but a branch has output arity {e.Actual}"),
            // Both are ordinarily caught by the front end (DiagnosticCode.DuplicateProperty /
            // DuplicateBranchPattern) and reach the evaluator only from host-built trees. A duplicate
            // property is refused at admission with the parser's own message.
            EvalError.DuplicateProperty e => Text($"Property '{e.Name}' is already defined."),
            EvalError.DuplicateBranchPattern => "Duplicate branch pattern",
            EvalError.ExplicitParametersRequireOutput => AlgorithmValidation.ExplicitParametersRequireOutputMessage,
            EvalError.MissingOutput => FormatGenericMissingOutput(renderFragment),
            EvalError.SpreadMissingOutput => FormatSpreadMissingOutput(renderFragment),
            EvalError.UnresolvedImplicitParams e => Text(FormatUnresolvedImplicitParams(e)),
            EvalError.EvaluationDepthExceeded e => $"Evaluation recursion limit of {e.Limit} was exceeded",
            EvalError.EvaluationLoopNestingExceeded e =>
                $"Evaluation loop nesting limit of {e.Limit} was exceeded: too many while/repeat loops are running at once",
            EvalError.EvaluationStepLimitExceeded e => $"Evaluation step limit of {e.Limit} was exceeded",
            EvalError.CollectionSizeLimitExceeded e =>
                $"Collection size limit of {e.Limit} items was exceeded; requested {e.Requested} items",
            EvalError.MaterializationLimitExceeded e =>
                $"Evaluation materialization limit of {e.Limit} items was exceeded",
            EvalError.StringSizeLimitExceeded e =>
                $"String size limit of {e.Limit} UTF-16 code units was exceeded; requested {e.Requested}",
            EvalError.StringMaterializationLimitExceeded e =>
                $"Evaluation string materialization limit of {e.Limit} UTF-16 code units was exceeded",
            EvalError.DisplayLengthLimitExceeded e =>
                $"Display output limit of {e.Limit} UTF-16 code units was exceeded",
            EvalError.EvaluationStackExhausted =>
                "Evaluation stopped to protect the host stack. "
                + "Reduce how deeply this program calls into itself, or configure a lower evaluation depth limit",
            // "Weighted units", not "nodes": the structural depth budget weighs
            // dot-call links at 3 and internal sequence joins at 0 on the evaluator
            // gates (see EvalError.AstDepthLimitExceeded), so the limit is not a
            // literal node count.
            EvalError.AstDepthLimitExceeded e =>
                $"Structural AST depth limit of {e.Limit} weighted units was exceeded: the program tree is nested too deeply to process safely. "
                + "This is separate from the runtime recursion limit on algorithm invocations. Split the program into smaller properties",
            EvalError.AstCycleDetected =>
                "The program tree contains a reference cycle, so it is not a valid KatLang program structure. "
                + "KatLang ASTs must be acyclic: shared subtrees are allowed, but no node may reach itself through its own children",
            EvalError.ModuleRegionMaterializationFailed e => FormatModuleRegionMaterializationFailed(e, renderFragment),
            EvalError.ObservationPending => throw EvalError.ObservationPending.Escaped(),
            EvalError.HostTermination => throw EvalError.HostTermination.Escaped(),
            // Written by FormatEvalError's loop; named here so that every future variant still
            // requires a message above.
            EvalError.WithContext => throw new System.Diagnostics.UnreachableException(),
        };
    }

    /// <summary>
    /// The demand-time module diagnostics of a selected conditional branch, worded exactly
    /// as the equivalent eager load reports them: the primary diagnostic's own message first,
    /// then any further error messages on their own lines.
    /// </summary>
    private static string FormatModuleRegionMaterializationFailed(
        EvalError.ModuleRegionMaterializationFailed error, Func<string, string>? renderFragment)
    {
        var primary = error.Primary;
        var lines = new List<string> { RenderMessage(primary) };
        foreach (var diagnostic in error.Diagnostics)
        {
            if (!ReferenceEquals(diagnostic, primary) && diagnostic.Severity == DiagnosticSeverity.Error)
                lines.Add(RenderMessage(diagnostic));
        }

        return string.Join(Environment.NewLine, lines);

        string RenderMessage(Diagnostic diagnostic)
            => renderFragment is null ? diagnostic.Message : diagnostic.RenderMessage(renderFragment);
    }

    private static bool TryGetTextContext(EvalError error, out string context, out EvalError inner)
    {
        if (error is EvalError.WithContext { ErrorContext: TextErrorContext(var message), Inner: var nestedInner })
        {
            context = message;
            inner = nestedInner;
            return true;
        }

        context = string.Empty;
        inner = null!;
        return false;
    }

    // The tailored local-only message replaces the one frame directly around the refusal: a call, dot-call or
    // text frame there describes the very access the message names. A PROPERTY frame (structured, or its legacy
    // prose) is kept: it names a property the message does not, so the chain renders as
    // "while evaluating property P: Property 'L' on ... is local-only ...". (Until the owner decision of 2026-12-12,
    // option B, Evaluator.FrameDetachedInputRefusal added that frame for the exported property whose detached
    // evaluation the read was refused in.)
    private static bool TryFormatLocalOnlyProperty(EvalError error, out string message)
    {
        message = string.Empty;

        if (error is EvalError.LocalOnlyProperty direct)
        {
            message = FormatLocalOnlyProperty(direct);
            return true;
        }

        if (error is EvalError.WithContext { Inner: EvalError.LocalOnlyProperty contextual } frame && !IsPropertyFrame(frame))
        {
            message = FormatLocalOnlyProperty(contextual);
            return true;
        }

        return false;
    }

    private static bool IsPropertyFrame(EvalError.WithContext frame)
        => frame.ErrorContext is PropertyEvaluationContext
            || frame.ErrorContext is TextErrorContext(var text) && TryParsePropertyContext(text, out _);

    private static bool TryFormatDotCallUnknownName(EvalError error, out string message)
    {
        message = string.Empty;

        if (error is EvalError.WithContext { ErrorContext: DotCallContext dotContext, Inner: EvalError.UnknownName(var missingName) }
            && string.Equals(dotContext.PropertyName, missingName, StringComparison.Ordinal))
        {
            message = FormatDotCallUnknownName(dotContext.PropertyName, dotContext.ReceiverDescription);
            return true;
        }

        // Legacy host prose compatibility: the same semantic shape recognized
        // from a text context, rendered through the SAME builder.
        if (!TryGetTextContext(error, out var context, out var inner)
            || inner is not EvalError.UnknownName(var legacyMissingName)
            || !TryParseDotCallContext(context, out var receiverDesc, out var propertyName)
            || !string.Equals(propertyName, legacyMissingName, StringComparison.Ordinal))
            return false;

        message = FormatDotCallUnknownName(propertyName, receiverDesc);
        return true;
    }

    private static bool TryFormatMissingOutput(
        EvalError error, out string message, Func<string, string>? renderFragment = null)
    {
        message = string.Empty;

        if (error is EvalError.MissingOutput)
        {
            message = FormatGenericMissingOutput(renderFragment);
            return true;
        }

        if (error is EvalError.WithContext { ErrorContext: PropertyEvaluationContext propertyContext, Inner: EvalError.MissingOutput })
        {
            message = FormatPropertyMissingOutput(propertyContext.PropertyName, renderFragment);
            return true;
        }

        if (error is EvalError.WithContext { ErrorContext: ParameterEvaluationContext parameterContext, Inner: EvalError.MissingOutput })
        {
            message = FormatParameterMissingOutput(parameterContext.ParameterName, renderFragment);
            return true;
        }

        if (error is EvalError.WithContext { ErrorContext: ArgumentEvaluationContext argumentContext, Inner: EvalError.MissingOutput })
        {
            message = FormatArgumentMissingOutput(argumentContext.ArgumentDescription, renderFragment);
            return true;
        }

        if (error is EvalError.WithContext { ErrorContext: ProgramEvaluationContext, Inner: EvalError.MissingOutput })
        {
            message = FormatProgramMissingOutput();
            return true;
        }

        // A call or member frame names its callee or member as output-less only when the missing
        // output is that subject's OWN (Evaluator.IsOwnForBlame); a nested one (`F(x) = { } + x`)
        // is someone else's and falls through to the ordinary context rendering
        // ("while evaluating call to F: Algorithm has no defined output.").
        if (error is EvalError.WithContext { ErrorContext: CallContext callContext, Inner: EvalError.MissingOutput callMissing }
            && Evaluator.IsOwnForBlame(callMissing))
        {
            message = FormatCallMissingOutput(callContext.CalleeDescription, renderFragment);
            return true;
        }

        if (error is EvalError.WithContext { ErrorContext: DotCallContext dotCallContext, Inner: EvalError.MissingOutput missing }
            && (IsStringIntrinsicMissingOutput(dotCallContext.PropertyName, missing.IsSelectedMemberOutput) || Evaluator.IsOwnForBlame(missing)))
        {
            message = FormatDotCallMissingOutput(dotCallContext.ReceiverDescription, dotCallContext.PropertyName, missing.IsSelectedMemberOutput, renderFragment);
            return true;
        }

        // Legacy host prose compatibility: each recognized text context maps to
        // the structured shape above and renders through that shape's builder.
        // The prose carries no blame provenance, so these arms apply neither the
        // IsOwnForBlame gate nor IsSelectedMemberOutput: a host-wrapped nested
        // missing output still names the subject, and a selected member named
        // `string` renders as the intrinsic (pinned by KatLangErrorLegacyContextTests;
        // deliberate, see structured-error-codes-2026-08.md).
        if (!TryGetTextContext(error, out var context, out var inner)
            || inner is not EvalError.MissingOutput)
            return false;

        if (TryParsePropertyContext(context, out var propertyName))
        {
            message = FormatPropertyMissingOutput(propertyName, renderFragment);
            return true;
        }

        if (TryParseCallContext(context, out var calleeDesc))
        {
            message = FormatCallMissingOutput(calleeDesc, renderFragment);
            return true;
        }

        if (TryParseDotCallContext(context, out var receiverDesc, out var dotPropertyName))
        {
            message = FormatDotCallMissingOutput(receiverDesc, dotPropertyName, isSelectedMemberOutput: false, renderFragment);
            return true;
        }

        return false;
    }

    private static bool TryFormatArityMismatch(EvalError error, out string message)
    {
        message = string.Empty;

        if (error is EvalError.WithContext { ErrorContext: PropertyEvaluationContext propertyContext, Inner: EvalError.ArityMismatch propertyArity })
        {
            message = FormatPropertyArityMismatch(propertyArity, propertyContext.PropertyName);
            return true;
        }

        if (error is EvalError.WithContext { ErrorContext: CallContext callContext, Inner: EvalError.ArityMismatch callArity })
        {
            message = FormatCallArityMismatch(callArity, callContext.CalleeDescription);
            return true;
        }

        if (error is EvalError.WithContext { ErrorContext: DotCallContext dotCallContext, Inner: EvalError.ArityMismatch dotCallArity })
        {
            message = FormatDotCallArityMismatch(dotCallArity, dotCallContext.ReceiverDescription, dotCallContext.PropertyName);
            return true;
        }

        // Legacy host prose compatibility: each recognized text context maps to
        // the structured shape above and renders through that shape's builder.
        // (A former `Builtin '...'` arm that echoed the context verbatim had no
        // producer — builtin arity is a parser diagnostic — and was removed.)
        if (!TryGetTextContext(error, out var context, out var inner)
            || inner is not EvalError.ArityMismatch legacyArity)
            return false;

        if (TryParsePropertyContext(context, out var propertyName))
        {
            message = FormatPropertyArityMismatch(legacyArity, propertyName);
            return true;
        }

        if (TryParseCallContext(context, out var calleeDesc))
        {
            message = FormatCallArityMismatch(legacyArity, calleeDesc);
            return true;
        }

        if (TryParseDotCallContext(context, out var receiverDesc, out var dotPropertyName))
        {
            message = FormatDotCallArityMismatch(legacyArity, receiverDesc, dotPropertyName);
            return true;
        }

        return false;
    }

    private static bool TryFormatUnresolvedImplicitParams(EvalError error, out string message)
    {
        message = string.Empty;

        if (error is not EvalError.WithContext { ErrorContext: ImplicitParameterContext context, Inner: EvalError.UnresolvedImplicitParams inner })
            return false;

        message = FormatUnresolvedImplicitParams(inner, context.ProvidedArgumentCount);
        return true;
    }

    private static bool TryFormatReduceInitialAccumulator(EvalError error, out string message)
    {
        if (FindReduceInitialAccumulatorContext(error) is { } context)
        {
            message = FormatReduceInitialAccumulator(context.RequiredParameterNames);
            return true;
        }

        message = string.Empty;
        return false;
    }

    private static ReduceInitialAccumulatorContext? FindReduceInitialAccumulatorContext(EvalError error)
    {
        while (error is EvalError.WithContext context)
        {
            if (context.ErrorContext is ReduceInitialAccumulatorContext reduceContext
                && context.Inner is EvalError.BadArity)
            {
                return reduceContext;
            }

            error = context.Inner;
        }

        return null;
    }

    /// <summary>
    /// Phrase an assignment-deconstruction binding failure against the WRITTEN
    /// pattern (<c>a, *rest, z = RHS</c>) instead of the synthetic inline
    /// helper the parser elaborated the assignment into. The context may be
    /// nested under ordinary call/property evaluation contexts, so the chain
    /// is searched.
    /// </summary>
    private static bool TryFormatDeconstructionBindingMismatch(EvalError error, out string message)
    {
        var current = error;
        while (current is EvalError.WithContext context)
        {
            if (context.ErrorContext is DeconstructionBindingContext deconstruction
                && context.Inner is EvalError.ArityMismatch mismatch)
            {
                var pattern = string.Join(", ", deconstruction.TargetDisplayNames);
                var expectation = deconstruction.HasCollectingTarget
                    ? $"at least {FormatCount(mismatch.Expected, "value")}"
                    : FormatCount(mismatch.Expected, "value");
                message = $"Assignment pattern `{pattern}` expects {expectation} from the right-hand side, but it supplied {FormatCount(mismatch.Actual, "value")}.";
                return true;
            }

            current = context.Inner;
        }

        message = string.Empty;
        return false;
    }

    /// <summary>
    /// Phrase a nested structural pattern's arity failure against the WRITTEN pattern
    /// (<c>F((b, c))</c> receiving a three-element sequence, <c>F([b, c])</c> a three-element
    /// list) instead of the enclosing call's argument count. The context may be nested under
    /// ordinary call/dot-call/property contexts, so the chain is searched.
    /// </summary>
    private static bool TryFormatStructuralPatternBindingMismatch(EvalError error, out string message)
    {
        var current = error;
        while (current is EvalError.WithContext context)
        {
            var (kind, display, hasCollecting) = context.ErrorContext switch
            {
                SequenceValueParameterBindingContext sequence => ("Sequence", sequence.PatternDisplayName, sequence.HasCollectingItem),
                ListValueParameterBindingContext list => ("List", list.PatternDisplayName, list.HasCollectingItem),
                _ => ((string?)null, "", false),
            };
            if (kind is not null && context.Inner is EvalError.ArityMismatch mismatch)
            {
                var expectation = hasCollecting
                    ? $"at least {FormatCount(mismatch.Expected, "element")}"
                    : FormatCount(mismatch.Expected, "element");
                message = $"{kind} pattern `{display}` expects {expectation}, but received {FormatCount(mismatch.Actual, "element")}.";
                return true;
            }

            current = context.Inner;
        }

        message = string.Empty;
        return false;
    }

    private static bool TryFormatLoopStateArityMismatch(EvalError error, out string message)
    {
        if (error is EvalError.WithContext { ErrorContext: LoopStateBindingContext context, Inner: EvalError.ArityMismatch loopMismatch })
        {
            message = FormatLoopStateArityMismatch(context, loopMismatch);
            return true;
        }

        if (error is EvalError.WithContext { ErrorContext: VariadicLoopStateBindingContext variadicContext, Inner: EvalError.ArityMismatch })
        {
            message = FormatVariadicLoopStateArityMismatch(variadicContext);
            return true;
        }

        message = string.Empty;
        return false;
    }

    private static bool TryParseCallContext(string context, out string calleeDesc)
    {
        const string prefix = "while evaluating call to ";
        if (context.StartsWith(prefix, StringComparison.Ordinal))
        {
            calleeDesc = context[prefix.Length..];
            return true;
        }

        calleeDesc = string.Empty;
        return false;
    }

    private static bool TryParsePropertyContext(string context, out string propertyName)
    {
        const string prefix = "while evaluating property ";
        if (context.StartsWith(prefix, StringComparison.Ordinal))
        {
            propertyName = context[prefix.Length..];
            return true;
        }

        propertyName = string.Empty;
        return false;
    }

    private static bool TryParseDotCallContext(string context, out string receiverDesc, out string propertyName)
    {
        receiverDesc = string.Empty;
        propertyName = string.Empty;

        const string prefix = "while evaluating dotCall .";
        if (!context.StartsWith(prefix, StringComparison.Ordinal))
            return false;

        var delimiterIndex = context.IndexOf(" of ", prefix.Length, StringComparison.Ordinal);
        if (delimiterIndex < 0)
            return false;

        propertyName = context[prefix.Length..delimiterIndex];
        receiverDesc = context[(delimiterIndex + " of ".Length)..];
        return true;
    }

    // ── Per-shape message builders ──────────────────────────────────────────
    // ONE builder per semantic error shape. The structured-context branches and
    // the legacy host-prose compatibility branches above both funnel through
    // these, so the two construction paths can never spell one shape
    // differently (pinned by KatLangErrorLegacyContextTests); which shape a
    // frame is recognized as may still differ where the structured arm reads
    // provenance the prose lacks (missing-output blame). Recognition of a
    // legacy prose context yields the shape's PAYLOAD (names, descriptions) and
    // nothing else: a builder never re-parses a message.

    /// <summary>
    /// The ONE spelling of "this receiver has no such member", shared by the
    /// runtime failure of an extension call whose callee does not exist
    /// (<see cref="FormatDotCallUnknownName"/>, where the fallback found no callable
    /// either — a runtime receiver that may have declared the member), the
    /// receiver-aware provenance of an inferred implicit parameter
    /// (<see cref="FormatDotMemberFallbackInference"/>, where the fallback name was
    /// promoted instead), and the front end's closed-body report of a MUST-selected
    /// fallback name (Q-75 F-A; <c>ParameterDetector</c>). All describe the same
    /// dot-edge fact; they differ only in what the lexical fallback then did.
    /// </summary>
    internal static string FormatDotMemberNotFound(string propertyName, string receiverDesc)
        => $"Property '{propertyName}' was not found on `{receiverDesc}`";

    private static string FormatDotCallUnknownName(string propertyName, string receiverDesc)
        => $"{FormatDotMemberNotFound(propertyName, receiverDesc)}, and no visible algorithm or property named '{propertyName}' can be used with `{receiverDesc}` as the first argument.";

    /// <summary>
    /// The receiver-aware explanation of an implicit parameter that came from a
    /// missing member on a statically known receiver: the member is absent, so
    /// the dot edge's lexical fallback was the selected resolution, and its
    /// callable name is what the front end promoted (the promotion itself is
    /// stated by the surrounding message). <paramref name="at"/> names the member
    /// token when the error's own position does not already point there.
    /// </summary>
    private static string FormatDotMemberFallbackInference(string memberName, string receiverDesc, SourceSpan? at)
    {
        var location = at is { } span ? $" at [{span.Start.Line}:{span.Start.Column}]" : string.Empty;
        return $"{FormatDotMemberNotFound(memberName, receiverDesc)}{location}, so the dotted call fell back to a lexical callable named '{memberName}'.";
    }

    /// <summary>
    /// The <c>string</c> intrinsic renders receiver-only because it is a dot-only
    /// value conversion whose missing output is its RECEIVER's (no <c>.string</c>
    /// property reference). A declared member named <c>string</c> is selected like any
    /// member (Q-17 S-C): its own missing output is marked
    /// (<see cref="EvalError.MissingOutput.IsSelectedMemberOutput"/>) and names the member
    /// reference like every other member's.
    /// </summary>
    private static string FormatDotCallMissingOutput(
        string receiverDesc, string propertyName, bool isSelectedMemberOutput, Func<string, string>? renderFragment)
        => IsStringIntrinsicMissingOutput(propertyName, isSelectedMemberOutput)
            ? FormatReferenceMissingOutput(receiverDesc, renderFragment)
            : FormatReferenceMissingOutput($"{receiverDesc}.{propertyName}", renderFragment);

    /// <summary>
    /// The dot frame is the <c>.string</c> intrinsic's, whose missing output is its RECEIVER's:
    /// it reaches the frame nested by design (Q-36 nests intrinsic receivers), so this half keeps
    /// naming the receiver whatever the origin. A selected member read is marked
    /// (<see cref="EvalError.MissingOutput.IsSelectedMemberOutput"/>) for own and nested outcomes;
    /// explicit member invocations mark their unclaimed nested failures too. Historical own-case
    /// invocation wording is unchanged.
    /// </summary>
    private static bool IsStringIntrinsicMissingOutput(string propertyName, bool isSelectedMemberOutput)
        => !isSelectedMemberOutput && string.Equals(propertyName, "string", StringComparison.Ordinal);

    private static string FormatPropertyArityMismatch(EvalError.ArityMismatch arity, string propertyName)
        => FormatArityMismatch(arity, propertyName, preferPropertyName: true);

    /// <summary>
    /// Signature first, exactly as the dot-call arm: a builtin value demand inside a call
    /// (`F(v) = v + sum`) carries the Lean-aligned placeholder <c>Expected = 0</c> beside
    /// its real signature, and rendering the raw pair read "Expected 0 parameters, but was
    /// called with 0 arguments". A located error without a signature keeps the generic text.
    /// </summary>
    private static string FormatCallArityMismatch(EvalError.ArityMismatch arity, string calleeDesc)
        => arity.Signature is not null
            ? FormatArityMismatch(arity)
            : arity.Span is null
                ? FormatArityMismatch(arity, calleeDesc, preferPropertyName: IsSimpleIdentifier(calleeDesc))
                : FormatGenericArityMismatch(arity.Expected, arity.Actual);

    /// <summary>
    /// Signature first: builtin arity errors deliberately carry the Lean-aligned
    /// placeholder <c>Expected = 0</c> beside their real signature, so rendering
    /// raw <c>Expected</c> would claim "expects 0 parameters". Signatureless
    /// structural property errors keep the receiver-specific fallback.
    /// </summary>
    private static string FormatDotCallArityMismatch(EvalError.ArityMismatch arity, string receiverDesc, string propertyName)
        => arity.Signature is not null
            ? FormatArityMismatch(arity)
            : arity.Span is null
                ? $"Property '{propertyName}' on `{receiverDesc}` expects {FormatCount(arity.Expected, "parameter")}, but was called with {FormatCount(arity.Actual, "argument")}."
                : FormatGenericArityMismatch(arity.Expected, arity.Actual);

    private static string FormatNamedArityMismatch(string calleeDesc, int expected, int actual, bool preferPropertyName)
    {
        var subject = preferPropertyName
            ? $"Property '{calleeDesc}'"
            : $"Algorithm `{calleeDesc}`";
        return $"{subject} expects {FormatCount(expected, "parameter")}, but was called with {FormatCount(actual, "argument")}.";
    }

    private static string FormatArityMismatch(EvalError.ArityMismatch arity)
        => arity.Signature is { } signature
            ? CallableSignatureDiagnostics.FormatBadArity(signature, arity.Actual)
            : FormatGenericArityMismatch(arity.Expected, arity.Actual);

    private static string FormatArityMismatch(EvalError.ArityMismatch arity, string calleeDesc, bool preferPropertyName)
        => arity.Signature is { } signature
            ? CallableSignatureDiagnostics.FormatBadArity(signature, arity.Actual)
            : FormatNamedArityMismatch(calleeDesc, arity.Expected, arity.Actual, preferPropertyName);

    /// <summary>
    /// The STRUCTURED not-callable descriptions the evaluators share with Lean are rendered in
    /// KatLang terms — the payload is unchanged, only its presentation: a parameter
    /// (<c>param(name)</c>), a number (<c>num(value)</c>), and the ROLE of an invoking builtin
    /// slot (Q-06: "map transform", "filter predicate", "reduce reducer", "repeat step",
    /// "while step" — the closed set <see cref="Evaluator.InvokingSlotRoles"/> owns). Every other
    /// description names the expression shape as before.
    /// </summary>
    private static string FormatNotAnAlgorithm(string description)
    {
        if (description.StartsWith("param(", StringComparison.Ordinal) && description.EndsWith(')'))
        {
            var name = description[6..^1];
            return $"Parameter '{name}' is not callable here: it is bound to a value, not to an algorithm. Pass an algorithm for '{name}', or read it as a value.";
        }

        // An invoking builtin slot — a callback or a loop step — whose argument has no CALLABLE
        // identity (Q-06): named by its role, never as a callable with zero parameters.
        if (Evaluator.InvokingSlotRoles.Contains(description))
            return $"The {description} is not callable: the argument supplied for it is a value, not an algorithm. Pass an algorithm: a named algorithm, a builtin, or a block {{ ... }}.";

        if (description.StartsWith("num(", StringComparison.Ordinal) && description.EndsWith(')'))
            return $"The number {description[4..^1]} is not callable.";

        // A META parameter (user-defined or a builtin's, such as `while(meta step)`) whose supplied
        // argument is not a call computation (CR-2): the binder refused it before evaluating anything.
        if (string.Equals(description, Evaluator.InvocationRefusalDescription, StringComparison.Ordinal))
            return InvocationRefusalMessage;

        if (string.Equals(description, Evaluator.MetaRefusalDescription, StringComparison.Ordinal))
            return MetaRefusalMessage;

        // A dot expression in callee position that carries no callable identity (DOT-09, Q-18).
        // With its call frame the callee is named (TryFormatComputedDotCallee).
        if (string.Equals(description, Evaluator.ComputedDotCalleeDescription, StringComparison.Ordinal))
            return $"A computed dot value is not callable: {ComputedDotCalleeReason}";

        return $"Not an algorithm: {description}";
    }

    /// <summary>The rendering of META's refusal (CR-2, META-S3-4), shared by every META parameter.</summary>
    internal const string MetaRefusalMessage
        = "A meta parameter needs a supplied call computation: a written invocation with an argument list, such as `Step(0)`, `Box.Step(0)` or `x.F(1)`. The argument supplied for it is not one (a value, a property read, a bare callable or member path such as `Box.Step`, an existing call reference, and a computed callee are not captured).";

    /// <summary>
    /// The rendering of the D-1A refusal (META-S3-4): a captured invocation whose written form selects a
    /// non-callable intrinsic has no callable to invoke, project or supply.
    /// </summary>
    internal const string InvocationRefusalMessage
        = "The captured expression is not a callable invocation: its written form selects a value operation such as `x.string()`, `R.Invoke()` or `R.Arguments(...)`, which has no algorithm to invoke, project or supply arguments to.";

    private const string ComputedDotCalleeReason
        = "a dot expression can be called only when it names a member that its receiver declares (such as `Lib.F`); otherwise it evaluates to a value.";

    /// <summary>
    /// A call whose callee is a computed dot value (DOT-09, Q-18 C-B3): named by the call frame,
    /// e.g. "`5.Inc` is a computed value, not a callable: …".
    /// </summary>
    private static bool TryFormatComputedDotCallee(EvalError error, out string message)
    {
        if (error is EvalError.WithContext
            {
                ErrorContext: CallContext callContext,
                Inner: EvalError.NotAnAlgorithm { Description: Evaluator.ComputedDotCalleeDescription },
            })
        {
            message = $"`{callContext.CalleeDescription}` is a computed value, not a callable: {ComputedDotCalleeReason}";
            return true;
        }

        message = string.Empty;
        return false;
    }

    private static string FormatPropertyMissingOutput(string propertyName, Func<string, string>? renderFragment)
        => RenderLines($"Property '{propertyName}' has no defined output.",
            $"Add an output expression to '{propertyName}', or use `()` if the empty sequence value was intended. To use one of its properties, write `{propertyName}.X`.", renderFragment);

    /// <summary>
    /// The argument bound to a parameter had no output when the parameter was read for
    /// its value: blame the argument, never the callee (whose own call context still
    /// encloses this message).
    /// </summary>
    private static string FormatParameterMissingOutput(string parameterName, Func<string, string>? renderFragment)
        => RenderLines($"Parameter '{parameterName}' has no defined output: the argument bound to it is an algorithm without an output expression.",
            "Add an output expression to that argument, or use `()` if the empty sequence value was intended.", renderFragment);

    /// <summary>
    /// A WRITTEN argument that had to supply a value and produced none. It names the
    /// argument the reader has to change — never the callee, and never the argumentless
    /// spelling of the call: <c>count({ })</c> is not <c>count()</c>.
    /// </summary>
    private static string FormatArgumentMissingOutput(string argumentDescription, Func<string, string>? renderFragment)
        => RenderLines($"The argument `{argumentDescription}` has no defined output.",
            "Add an output expression to that argument, or use `()` if the empty sequence value was intended.", renderFragment);

    private static string FormatParameterList(IReadOnlyList<string> names)
        => names.Count == 1
            ? $"parameter '{names[0]}'"
            : $"parameters {string.Join(", ", names.Select(static name => $"'{name}'"))}";

    /// <summary>
    /// Since the owner decision of 2026-12-12 (option B) the evaluator judges no retained cell's reuse and gives
    /// neither alias reason; an error a host builds with one still renders as follows.
    /// A retained alias reuse refusal states the failed reuse. <c>Evaluator.AliasCellInputs.Refusal</c>
    /// describes the source of the recorded input as <c>an enclosing call</c>; the payload does not identify
    /// a particular call or parameter. The refusal of an alias with a property of its own has the reason
    /// <see cref="LocalOnlyPropertyReason.NamedAliasReuse"/> and names the alias with its declared exposure,
    /// exported or local-only, which describes the declaration, not the refusal. The refusal of an alias with
    /// no owning property has the reason <see cref="LocalOnlyPropertyReason.UnnamedAliasReuse"/>, and its name
    /// and exposure are placeholders, so its explanation renders only the description. The reason alone
    /// selects either explanation: the same names and exposure without it (a direct access to a local-only
    /// member, a host-built conditional member, or an error built from those fields alone) keep the
    /// explanation of their exposure.
    /// </summary>
    internal static string FormatLocalOnlyProperty(EvalError.LocalOnlyProperty error)
    {
        var (objectDesc, propertyName, exposure) = error;
        if (error.Reason == LocalOnlyPropertyReason.UnnamedAliasReuse)
            return $"Cannot reuse the binding of an unnamed alias here because it depends on an input from {objectDesc}.";
        if (error.Reason == LocalOnlyPropertyReason.NamedAliasReuse)
            return $"Cannot reuse the binding of {(exposure == PropertyExposure.Exported ? "exported" : "local-only")} alias '{propertyName}' here because it depends on an input from {objectDesc}.";
        return exposure switch
        {
            PropertyExposure.LocalOnlyCapturedAncestorParameters when error.RequiredParameters is { Count: > 0 } requiredParameters =>
                $"Property '{propertyName}' on `{objectDesc}` is local-only because it depends on {FormatParameterList(requiredParameters)}, and a required owner activation is unavailable in this lexical context.",
            PropertyExposure.LocalOnlyCapturedAncestorParameters =>
                $"Property '{propertyName}' on `{objectDesc}` is local-only because it depends on parameter(s) owned by the enclosing algorithm.",
            PropertyExposure.LocalOnlyConditionalAlgorithm =>
                $"Property '{propertyName}' on `{objectDesc}` is local-only because properties defined inside conditional algorithms are not publicly visible.",
            PropertyExposure.Exported =>
                $"Cannot reuse the binding of exported property '{propertyName}' here because it depends on an input from {objectDesc}.",
            _ => $"Property '{propertyName}' on `{objectDesc}` is local-only.",
        };
    }

    private static string FormatReferenceMissingOutput(string referenceDesc, Func<string, string>? renderFragment)
        => IsSimpleIdentifier(referenceDesc)
            ? FormatPropertyMissingOutput(referenceDesc, renderFragment)
            : RenderLines($"The value `{referenceDesc}` has no defined output.",
                "Add an output expression, or use `()` if the empty sequence value was intended. To use one of its properties, access it explicitly.", renderFragment);

    private static string FormatCallMissingOutput(string calleeDesc, Func<string, string>? renderFragment)
        => RenderLines($"Cannot call '{calleeDesc}' because it has no defined output.",
            "Add an output expression, or use `()` if the empty sequence value was intended. To call one of its properties, use property access instead.", renderFragment);

    private static string FormatGenericMissingOutput(Func<string, string>? renderFragment)
        => RenderLines("Algorithm has no defined output.",
            "Add an output expression, or use `()` if the empty sequence value was intended.", renderFragment);

    private static string FormatProgramMissingOutput()
        => RunResult.NoProgramOutput.DefaultMessage;

    private static string FormatSpreadMissingOutput(Func<string, string>? renderFragment)
        => RenderLines("Cannot spread because the spread operand has no defined output.",
            "Use `()*` if you intended to spread zero items.", renderFragment);

    private static string FormatGenericArityMismatch(int expected, int actual)
        => $"Expected {FormatCount(expected, "parameter")}, but was called with {FormatCount(actual, "argument")}.";

    private static string FormatVariadicArityMismatch(EvalError.VariadicArityMismatch error)
        => error.Signature is { } signature
            ? $"Callable `{signature.DisplayText}` expects at least {FormatCount(error.ExpectedMinimum, "item")}, but received {FormatCount(error.Actual, "item")}."
            : $"Property `{error.CalleeName}` expects at least {FormatCount(error.ExpectedMinimum, "item")}, but received {FormatCount(error.Actual, "item")}.";

    private static string FormatLoopStateArityMismatch(LoopStateBindingContext context, EvalError.ArityMismatch mismatch)
    {
        // The inner mismatch's Expected is the numeric source of truth (the
        // binder-computed top-level state-slot count); the context's names are
        // the matching top-level parameter display labels, so a patterned step
        // `Step((x, y))` reports ONE state value for the ONE pattern "(x, y)".
        // When the counts differ (a top-level collecting pattern's underflow
        // reports only the fixed slots as expected), omit the numeric parameter
        // count so the displayed count and displayed list never disagree.
        var expected = mismatch.Expected;
        var names = context.StepParameterNames;
        var actualStateValues = FormatCount(context.ActualStateValueCount, "state value");

        // NO parameter label (X-23): the binder found no parameter of the step to bind a
        // state value to. The payload cannot say why — a zero-parameter algorithm, a callable
        // whose parameters the loop's state binding does not bind (a clause family, a
        // builtin, an alias of either), and a value that is not a callable at all produce
        // this same structured error — so the message states only that binding fact. It never
        // claims the step "has no parameters" (false for a family or a builtin) and never
        // describes a value as a zero-parameter step, and it says nothing about which
        // callables may be loop steps.
        if (names.Count == 0)
        {
            var pronoun = context.ActualStateValueCount == 1 ? "it" : "them";
            return $"`{context.LoopName}` cannot bind the current loop state to its step: the current loop state has {actualStateValues}, but the loop found no step parameter to bind {pronoun} to. Loop state values are bound positionally to the step's parameters. {NestedLoopStepHint}";
        }

        var parameterDetail = names.Count == expected
            ? $"for {FormatCount(names.Count, "parameter")} {FormatQuotedList(names)}"
            : $"for parameters {FormatQuotedList(names)}";

        return $"`{context.LoopName}` step expects {FormatCount(expected, "state value")} {parameterDetail}, but the current loop state has {actualStateValues}. Loop state values are bound positionally to the step's parameters. {NestedLoopStepHint}";
    }

    private const string NestedLoopStepHint =
        "If this is a nested step with inferred parameters, remember that names already bound by an enclosing algorithm are captured, not added as step parameters; use a distinct state-slot name such as `candidate` when threading an outer value through the loop state.";

    private static string FormatVariadicLoopStateArityMismatch(VariadicLoopStateBindingContext context)
        => $"`{context.LoopName}` variadic step expects at least {FormatCount(context.ExpectedMinimumStateValueCount, "state value")} for fixed parameter(s) {FormatQuotedList(context.StepParameterNames)}, but the current loop state has {FormatCount(context.ActualStateValueCount, "state value")}. A collecting loop parameter collects the remaining state values as an exact list with `*name`; ordinary parameters still bind one state value each.";

    private static string FormatReduceInitialAccumulator(IReadOnlyList<string> requiredParameterNames)
    {
        var parameterDetail = requiredParameterNames.Count == 0
            ? "The last argument cannot be evaluated as the starting accumulator."
            : $"The last argument is an algorithm that still needs {FormatQuotedList(requiredParameterNames)}, so it cannot be evaluated as the starting accumulator.";

        return $"`reduce` is `reduce(collection, reducer, initial)`: the last argument must be an initial accumulator value. {parameterDetail} If that algorithm is the reducer, add an initial accumulator after it, for example `reduce(..., reducer, 0)`.";
    }

    private static string FormatCount(int count, string singularNoun)
        => count == 1 ? $"1 {singularNoun}" : $"{count} {singularNoun}s";

    private static string FormatQuotedList(IReadOnlyList<string> values)
        => values.Count switch
        {
            0 => string.Empty,
            1 => $"'{values[0]}'",
            2 => $"'{values[0]}' and '{values[1]}'",
            _ => string.Join(", ", values.Take(values.Count - 1).Select(value => $"'{value}'")) + $", and '{values[^1]}'",
        };

    /// <summary>
    /// Display heuristic: whether a callee/reference DESCRIPTION reads as one bare
    /// name (so a diagnostic may say "Property 'X'") rather than as a rendered
    /// expression. Shape-only via the lexer's one identifier character policy —
    /// deliberately no keyword exclusion, because a host-built AST may legally
    /// name a property with a keyword spelling and its description should still
    /// render as that name.
    /// </summary>
    private static bool IsSimpleIdentifier(string value)
        => !string.IsNullOrEmpty(value) && Lexer.IsIdentifierShaped(value);

    /// <summary>
    /// When the ONE unresolved parameter was the misspelled member of a dot edge
    /// on a statically known receiver, the message leads with that receiver-aware
    /// fact (the member is absent, the dotted call fell back to a lexical
    /// callable of that name) before the ordinary promotion/arity sentences, in
    /// the order the reader needs them. Several unresolved names keep the
    /// enumerating message and get their receiver-aware notes appended per name
    /// (<see cref="AppendInferredImplicitParameterNotes"/>).
    ///
    /// <para>An EMPTY name list has no identifier to blame and no count to expect: it is a
    /// host-built root or block that requires a supplied argument but binds no name for it — a
    /// clause family without a zero-arity clause, or a nameless pattern such as <c>()</c> (Lean
    /// <c>runResultM</c> and the written-block arm of <c>zeroArgumentDemandError?</c> report
    /// <c>unresolvedImplicitParams []</c> for the same trees). It gets its own sentence, so the
    /// facade stays total.</para>
    /// </summary>
    private static string FormatUnresolvedImplicitParams(EvalError.UnresolvedImplicitParams e, int providedArgumentCount = 0)
    {
        var count = e.ParamNames.Count;
        if (count == 0)
        {
            var provided = providedArgumentCount == 0
                ? "No arguments were provided"
                : $"Only {providedArgumentCount} {(providedArgumentCount == 1 ? "argument was" : "arguments were")} provided";
            return $"The algorithm being evaluated requires supplied arguments, but it names no implicit parameter for them. {provided}, so the program cannot be executed.";
        }

        var dotMemberNote = count == 1 ? SingleDotMemberOriginNote(e) : null;
        var nameVerb = count == 1 ? "does" : "do";
        var resolutionTarget = count == 1
            ? "a property or other visible name"
            : "properties or other visible names";
        var interpretation = count == 1 ? "an implicit parameter" : "implicit parameters";
        var callerSentence = count == 1 ? "Its value is provided by the caller." : "Their values are provided by the caller.";
        var argWord = count == 1 ? "argument" : "arguments";
        var subject = count == 1
            ? dotMemberNote is null ? $"Identifier '{e.ParamNames[0]}'" : "That name"
            : "Identifiers " + string.Join(", ", e.ParamNames.Take(count - 1).Select(n => $"'{n}'")) + $" and '{e.ParamNames[^1]}'";
        var preface = dotMemberNote is null
            ? string.Empty
            : FormatDotMemberFallbackInference(dotMemberNote.Name, dotMemberNote.DotMemberOrigin!.ReceiverDescription, at: null) + " ";
        var missingArgumentSentence = providedArgumentCount == 0
            ? $"No {(count == 1 ? "argument was" : "arguments were")} provided"
            : $"Only {providedArgumentCount} {(providedArgumentCount == 1 ? "argument was" : "arguments were")} provided";
        return $"{preface}{subject} {nameVerb} not resolve to {resolutionTarget} here, so KatLang interprets {(count == 1 ? "it" : "them")} as {interpretation}. {callerSentence} {missingArgumentSentence}, so the program cannot be executed (expected {count} {argWord}, got {providedArgumentCount}).";
    }

    /// <summary>
    /// The provenance note of a single-parameter unresolved-implicit-parameter
    /// error whose parameter came from a missing member on a statically known
    /// receiver; <c>null</c> when the parameter has no such origin.
    /// </summary>
    private static ImplicitParameterProvenance? SingleDotMemberOriginNote(EvalError.UnresolvedImplicitParams e)
    {
        if (e.ParamNames.Count != 1 || e.InferredImplicitParameters is not { } notes
            || notes.Any(static note => note.CycleOrigin is not null))
            return null;

        foreach (var note in notes)
        {
            if (note.DotMemberOrigin is not null && string.Equals(note.Name, e.ParamNames[0], StringComparison.Ordinal))
                return note;
        }

        return null;
    }

    /// <summary>
    /// Renders <c>[line:column] message</c> — the start coordinate of <see cref="Span"/> — or the
    /// bare message for an unpositioned error.
    /// </summary>
    public override string ToString()
        => Span is { } span ? $"[{span.Start.Line}:{span.Start.Column}] {Message}" : Message;

    /// <summary>
    /// Renders this error for a terminal or a plain-text log: the same <c>[line:column]</c>
    /// prefix, wording and line structure as <see cref="ToString"/>, but every source-controlled
    /// fragment — quoted source text, names, string values, host and downloader messages, and
    /// all of the text of a diagnostic constructed outside KatLang — is escaped BEFORE KatLang
    /// joins the fragments with its own explanatory line breaks. In those fragments every
    /// control character (C0 such as ESC, BEL, CR and LF; DEL; C1 such as the 8-bit CSI and OSC
    /// introducers), every format character (bidirectional embeddings, overrides and isolates,
    /// zero-width characters, the byte-order mark, supplementary ones as both code units), the
    /// line and paragraph separators U+2028 and U+2029, and every unpaired surrogate is shown as
    /// a visible <c>\uXXXX</c> escape (uppercase hexadecimal); all other text — letters of any
    /// script, valid supplementary characters, punctuation and the backslash — is kept as is.
    /// A line break in the result is therefore always KatLang's own, so a program cannot forge
    /// a further diagnostic line or send a terminal control sequence.
    /// <para>This is presentation only and is stable: <see cref="Message"/>, <see cref="ToString"/>,
    /// <see cref="Code"/>, <see cref="Span"/> and <see cref="Source"/> are unchanged and keep the
    /// original text, and nothing is cached. Text that needs no escaping renders exactly like
    /// <see cref="ToString"/>; an escape expands one UTF-16 code unit to six, so the result is
    /// at most six times as long. It is not an escaping for HTML, JSON or other markup: a
    /// graphical or structured host applies its own output context's escaping to
    /// <see cref="Message"/>. KatLang's CLI writes its diagnostics with this rendering.</para>
    /// </summary>
    public string ToTerminalSafeString() => RenderDiagnostic(Rendering.TerminalSafeText.EscapeLine);
}

/// <summary>
/// Exception thrown by the numeric convenience entry points
/// (<see cref="KatLangEngine.EvaluateToAtoms"/> and <see cref="KatLangEngine.EvaluateToAtomsAsync"/>)
/// when the program does not succeed. The primary entry points never throw it: they return the
/// same errors as a <see cref="RunResult"/> variant.
/// </summary>
public sealed class KatLangException : Exception
{
    /// <summary>
    /// The structured errors of the failed program, in reporting order; never empty for an
    /// exception thrown by KatLang. <see cref="Exception.Message"/> is their newline-joined
    /// <see cref="KatLangError.ToString"/> rendering.
    /// </summary>
    public IReadOnlyList<KatLangError> Errors { get; }

    /// <summary>
    /// Creates the exception over a snapshot of <paramref name="errors"/>, so later changes
    /// to the caller's collection change neither <see cref="Errors"/> nor the message.
    /// </summary>
    /// <exception cref="ArgumentNullException"><paramref name="errors"/> is null.</exception>
    /// <exception cref="ArgumentException"><paramref name="errors"/> contains a null element.</exception>
    public KatLangException(IReadOnlyList<KatLangError> errors)
        : this(Snapshot(errors))
    {
    }

    private KatLangException(KatLangError[] errors)
        : base(string.Join(Environment.NewLine, errors.Select(e => e.ToString())))
    {
        Errors = SafeReadOnlyCollection.Over(errors);
    }

    private static KatLangError[] Snapshot(IReadOnlyList<KatLangError> errors)
    {
        ArgumentNullException.ThrowIfNull(errors);
        var snapshot = SafeReadOnlyCollection.CopyHostInput(errors);
        foreach (var error in snapshot)
        {
            if (error is null)
                throw new ArgumentException("The error list contains a null element.", nameof(errors));
        }

        return snapshot;
    }
}
