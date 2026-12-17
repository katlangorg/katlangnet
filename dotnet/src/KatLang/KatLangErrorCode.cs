namespace KatLang;

/// <summary>
/// Stable machine-readable classification of a <see cref="KatLangError"/> — the
/// unified public error facade covering both front-end (parse/elaboration)
/// failures and evaluation failures. This is the supported host classification
/// API: <see cref="KatLangError.Message"/> stays human-readable presentation and
/// is never the classification channel.
///
/// <para><b>Two origins, one vocabulary.</b> An error projected from a front-end
/// <see cref="Diagnostic"/> carries the same-named code as the diagnostic's
/// <see cref="DiagnosticCode"/> (and <see cref="KatLangError.Source"/> is
/// <c>null</c>); an error projected from an <see cref="EvalError"/> carries the
/// code of its underlying error family, resolved through any
/// <see cref="EvalError.WithContext"/> wrappers (and <see cref="KatLangError.Source"/>
/// preserves the original structured error). Families that exist in both phases
/// (for example <see cref="BadOpenForm"/>, <see cref="ArityMismatch"/>, and
/// <see cref="DuplicateProperty"/>)
/// share one member.</para>
///
/// <para><b>Granularity.</b> One code covers one host-facing semantic family.
/// A few internal error variants that are one family deliberately share a code
/// — <see cref="EvalError.ArityMismatch"/>, <see cref="EvalError.VariadicArityMismatch"/>,
/// and <see cref="EvalError.BadArity"/> all classify as <see cref="ArityMismatch"/> —
/// while remaining distinguishable through <see cref="KatLangError.Source"/>.</para>
///
/// <para><b>Resource limits.</b> Each evaluation resource-limit family keeps its
/// own code so hosts can report which limit was hit; the family-level check is
/// <see cref="KatLangError.IsResourceLimit"/> / <see cref="EvalError.IsResourceLimit"/>,
/// not a code comparison. Cancellation has no code: a cancelled run throws
/// <see cref="OperationCanceledException"/> and is never represented as an error
/// value.</para>
///
/// <para><b>Stability.</b> Names and numeric values are stable public contract:
/// existing members are never renumbered, renamed, or removed; new families are
/// appended with new values. Hosts may persist the numeric values.</para>
/// </summary>
public enum KatLangErrorCode
{
    /// <summary>
    /// No structured identity. Reached only by compatibility paths — a
    /// <see cref="KatLangError"/> projected from an externally constructed
    /// <see cref="Diagnostic"/> whose code was left unset. Errors produced by
    /// KatLang itself never use it.
    /// </summary>
    Unspecified = 0,

    // ── Evaluation: names, properties, and structure ────────────────────────

    /// <summary>A name could not be resolved in any scope (<see cref="EvalError.UnknownName"/>).</summary>
    UnknownName = 1,

    /// <summary>A property was not found on the target algorithm (<see cref="EvalError.UnknownProperty"/>).</summary>
    UnknownProperty = 2,

    /// <summary>A property exists but is not public (<see cref="EvalError.NotPublicProperty"/>).</summary>
    NotPublicProperty = 3,

    /// <summary>A property exists but is local-only and cannot be accessed structurally (<see cref="EvalError.LocalOnlyProperty"/>), or a written read can never pass its owner's access check where it is written and is refused before anything runs (<see cref="DiagnosticCode.LocalOnlyProperty"/>). For an evaluation error, <see cref="EvalError.LocalOnlyProperty.Exposure"/> and any <see cref="EvalError.LocalOnlyProperty.RequiredParameters"/> explain the refusal.</summary>
    LocalOnlyProperty = 4,

    /// <summary>
    /// A position that INVOKES its argument received no callable identity
    /// (<see cref="EvalError.NotAnAlgorithm"/>): a callee, a user higher-order parameter, a
    /// builtin callback (the <c>map</c> transform, the <c>filter</c> predicate, the
    /// <c>reduce</c> reducer) or a <c>while</c>/<c>repeat</c> step holds a value. Decided when
    /// the invocation is needed, by callable projection only — the value is never evaluated to
    /// find out (Q-06). A real callable whose parameters cannot bind the supply is
    /// <see cref="ArityMismatch"/> instead.
    /// </summary>
    NotAnAlgorithm = 5,

    /// <summary>A semantic restriction in an open expression was violated (<see cref="EvalError.IllegalInOpen"/>).</summary>
    IllegalInOpen = 6,

    /// <summary>
    /// A syntactic form is not allowed in open position
    /// (<see cref="EvalError.BadOpenForm"/> / <see cref="DiagnosticCode.BadOpenForm"/>).
    /// </summary>
    BadOpenForm = 7,

    /// <summary>
    /// A general value-domain failure (<see cref="EvalError.IllegalInEval"/>): a value of the
    /// accepted kind that the operation cannot use — an empty collection for <c>min</c>,
    /// <c>max</c> or <c>avg</c>, a fractional or negative count, a non-whole bound, an inverted
    /// random interval, <c>0 ^ -1</c> (Q-27; a zero divisor is <see cref="DivisionByZero"/>) — or
    /// an expression form that a host-built tree may not evaluate.
    /// </summary>
    IllegalInEval = 8,

    /// <summary>
    /// A name resolves through <c>open</c> to two or more different providers at the same open
    /// level: a written occurrence is rejected by the front end
    /// (<see cref="DiagnosticCode.AmbiguousOpen"/>), and a lookup only evaluation decides fails at
    /// run time (<see cref="EvalError.AmbiguousOpen"/>).
    /// </summary>
    AmbiguousOpen = 9,

    // ── Arity, types, and operations ────────────────────────────────────────

    /// <summary>
    /// Supply or output CARDINALITY: the supplied items do not fit the callable or binder's
    /// interface — parameter count vs argument count, a variadic callable's fixed-parameter
    /// minimum, a clause family's heads, a loop step's state, a structural pattern's length, a
    /// deconstruction's item count — an operation received the wrong number of emitted slots (a
    /// <c>while</c> step without its flag), or the
    /// occurrences of a repeated parameter name received unequal values (NEED-04). Never a value
    /// kind (<see cref="TypeMismatch"/>), a domain (<see cref="IllegalInEval"/>) or a missing
    /// callable (<see cref="NotAnAlgorithm"/>) failure (Q-27). Variants:
    /// <see cref="EvalError.ArityMismatch"/>, <see cref="EvalError.VariadicArityMismatch"/>,
    /// <see cref="EvalError.BadArity"/>, plus <see cref="DiagnosticCode.ArityMismatch"/>, which no
    /// front-end path produces since SYN-05 — see that member.
    /// </summary>
    ArityMismatch = 10,

    /// <summary>
    /// A present VALUE of a kind the operation does not accept (<see cref="EvalError.TypeMismatch"/>):
    /// a string, Boolean, sequence or list where a number is required (an operand, a selector, a
    /// bound or count, a Math argument, a numeric collection element), a non-Boolean condition,
    /// or a structural pattern given a value of the other kind (Q-27).
    /// </summary>
    TypeMismatch = 11,

    /// <summary>
    /// A selection names no position (<see cref="EvalError.BadIndex"/>): an index out of range,
    /// negative or not whole, or <c>first</c>/<c>last</c> of an empty collection, which are
    /// selections (SEQ-04, Q-27). It never means merely that a container is empty: the empty
    /// <c>min</c>/<c>max</c>/<c>avg</c> select nothing and are <see cref="IllegalInEval"/>.
    /// </summary>
    BadIndex = 12,

    /// <summary>Division or modulo by a zero-valued divisor (<see cref="EvalError.DivByZero"/>).</summary>
    DivisionByZero = 13,

    /// <summary>No branch pattern of a conditional algorithm matched the call arguments (<see cref="EvalError.NoMatchingBranch"/>).</summary>
    NoMatchingBranch = 14,

    /// <summary>Conditional algorithm branches disagree on top-level pattern arity (<see cref="EvalError.BranchArityMismatch"/>).</summary>
    BranchArityMismatch = 15,

    /// <summary>Conditional algorithm branches disagree on top-level output arity (<see cref="EvalError.BranchOutputArityMismatch"/>).</summary>
    BranchOutputArityMismatch = 16,

    /// <summary>The same property name is defined more than once (<see cref="EvalError.DuplicateProperty"/>).</summary>
    DuplicateProperty = 17,

    /// <summary>A conditional algorithm has match-equivalent branch patterns (<see cref="EvalError.DuplicateBranchPattern"/>).</summary>
    DuplicateBranchPattern = 18,

    /// <summary>An algorithm has parameters, written or inferred, but defines no output (<see cref="EvalError.ExplicitParametersRequireOutput"/>).</summary>
    ExplicitParametersRequireOutput = 19,

    /// <summary>A forced user-defined algorithm value does not define an output (<see cref="EvalError.MissingOutput"/>).</summary>
    MissingOutput = 20,

    /// <summary>A spread operand did not produce output (<see cref="EvalError.SpreadMissingOutput"/>).</summary>
    SpreadMissingOutput = 21,

    /// <summary>The top-level program has unresolved implicit parameters (<see cref="EvalError.UnresolvedImplicitParams"/>).</summary>
    UnresolvedImplicitParams = 22,

    // ── Evaluation resource limits (see KatLangError.IsResourceLimit) ───────

    /// <summary>The runtime invocation-depth limit was exceeded (<see cref="EvalError.EvaluationDepthExceeded"/>).</summary>
    EvaluationDepthExceeded = 23,

    /// <summary>The evaluation step budget was exhausted (<see cref="EvalError.EvaluationStepLimitExceeded"/>).</summary>
    EvaluationStepLimitExceeded = 24,

    /// <summary>One collection would exceed the per-collection item limit (<see cref="EvalError.CollectionSizeLimitExceeded"/>).</summary>
    CollectionSizeLimitExceeded = 25,

    /// <summary>The run's cumulative materialized item budget was exhausted (<see cref="EvalError.MaterializationLimitExceeded"/>).</summary>
    MaterializationLimitExceeded = 26,

    /// <summary>One string value would exceed the per-string length limit (<see cref="EvalError.StringSizeLimitExceeded"/>).</summary>
    StringSizeLimitExceeded = 27,

    /// <summary>The run's cumulative string materialization budget was exhausted (<see cref="EvalError.StringMaterializationLimitExceeded"/>).</summary>
    StringMaterializationLimitExceeded = 28,

    /// <summary>Rendering to display text would exceed the rendered-output limit (<see cref="EvalError.DisplayLengthLimitExceeded"/>).</summary>
    DisplayLengthLimitExceeded = 29,

    /// <summary>Evaluation stopped to protect the host stack (<see cref="EvalError.EvaluationStackExhausted"/>).</summary>
    EvaluationStackExhausted = 30,

    // ── Program structure (both phases) ─────────────────────────────────────

    /// <summary>
    /// The program tree's weighted structural depth exceeds the safe processing
    /// limit (<see cref="EvalError.AstDepthLimitExceeded"/> /
    /// <see cref="DiagnosticCode.AstDepthLimitExceeded"/>). An evaluation-phase
    /// occurrence classifies as a resource limit; the front-end phase does not.
    /// </summary>
    AstDepthLimitExceeded = 31,

    /// <summary>
    /// The program tree contains a reference cycle and is not a valid KatLang
    /// program structure (<see cref="EvalError.AstCycleDetected"/> /
    /// <see cref="DiagnosticCode.AstCycleDetected"/>). Malformed host input,
    /// never a resource limit.
    /// </summary>
    AstCycleDetected = 32,

    // ── Front end: lexical (see DiagnosticCode) ─────────────────────────────

    /// <summary>Front-end <see cref="DiagnosticCode.UnexpectedCharacter"/>.</summary>
    UnexpectedCharacter = 33,

    /// <summary>Front-end <see cref="DiagnosticCode.UnterminatedStringLiteral"/>.</summary>
    UnterminatedStringLiteral = 34,

    /// <summary>Front-end <see cref="DiagnosticCode.NumberLiteralTooLarge"/>.</summary>
    NumberLiteralTooLarge = 35,

    // ── Front end: syntax and declarations (see DiagnosticCode) ─────────────

    /// <summary>Front-end <see cref="DiagnosticCode.UnexpectedToken"/>.</summary>
    UnexpectedToken = 36,

    /// <summary>Front-end <see cref="DiagnosticCode.UnsupportedSemicolon"/>.</summary>
    UnsupportedSemicolon = 37,

    /// <summary>Front-end <see cref="DiagnosticCode.NestingTooDeep"/>.</summary>
    NestingTooDeep = 38,

    /// <summary>Front-end <see cref="DiagnosticCode.ExpressionChainTooDeep"/>.</summary>
    ExpressionChainTooDeep = 39,

    /// <summary>Front-end <see cref="DiagnosticCode.DeclarationInParentheses"/>.</summary>
    DeclarationInParentheses = 40,

    /// <summary>Front-end <see cref="DiagnosticCode.InvalidOpenDeclaration"/>.</summary>
    InvalidOpenDeclaration = 41,

    /// <summary>Front-end <see cref="DiagnosticCode.InvalidOpenTargetList"/>.</summary>
    InvalidOpenTargetList = 42,

    /// <summary>Front-end <see cref="DiagnosticCode.ClauseVisibilityMismatch"/>.</summary>
    ClauseVisibilityMismatch = 43,

    /// <summary>Front-end <see cref="DiagnosticCode.InvalidGraceMarker"/>.</summary>
    InvalidGraceMarker = 44,

    /// <summary>Front-end <see cref="DiagnosticCode.InvalidCollectMarker"/>.</summary>
    InvalidCollectMarker = 45,

    /// <summary>Front-end <see cref="DiagnosticCode.InvalidCollectingBinding"/>.</summary>
    InvalidCollectingBinding = 46,

    /// <summary>Front-end <see cref="DiagnosticCode.MisplacedSpread"/>.</summary>
    MisplacedSpread = 47,

    /// <summary>Front-end <see cref="DiagnosticCode.UndeclaredIdentifier"/>.</summary>
    UndeclaredIdentifier = 48,

    // ── Front end: source-processing limits (see DiagnosticCode) ────────────

    /// <summary>Front-end <see cref="DiagnosticCode.SourceLengthExceeded"/>.</summary>
    SourceLengthExceeded = 49,

    /// <summary>Front-end <see cref="DiagnosticCode.AggregateSourceLengthExceeded"/>.</summary>
    AggregateSourceLengthExceeded = 50,

    /// <summary>Front-end <see cref="DiagnosticCode.ModuleImportDepthExceeded"/>.</summary>
    ModuleImportDepthExceeded = 51,

    /// <summary>Front-end <see cref="DiagnosticCode.ModuleCountExceeded"/>.</summary>
    ModuleCountExceeded = 52,

    /// <summary>Front-end <see cref="DiagnosticCode.ModuleNestingTooDeep"/>.</summary>
    ModuleNestingTooDeep = 53,

    /// <summary>Front-end <see cref="DiagnosticCode.ModuleElaborationStackExhausted"/>.</summary>
    ModuleElaborationStackExhausted = 54,

    // ── Front end: module loading (see DiagnosticCode) ──────────────────────

    /// <summary>Front-end <see cref="DiagnosticCode.InvalidLoadDirective"/>.</summary>
    InvalidLoadDirective = 55,

    /// <summary>Front-end <see cref="DiagnosticCode.InvalidLoadUrl"/>.</summary>
    InvalidLoadUrl = 56,

    /// <summary>Front-end <see cref="DiagnosticCode.LoadCycle"/>.</summary>
    LoadCycle = 57,

    /// <summary>Front-end <see cref="DiagnosticCode.LoadFetchFailed"/>.</summary>
    LoadFetchFailed = 58,

    /// <summary>Front-end <see cref="DiagnosticCode.InvalidLoadedSource"/>.</summary>
    InvalidLoadedSource = 59,

    /// <summary>Front-end <see cref="DiagnosticCode.LoadElaborationUnavailable"/>.</summary>
    LoadElaborationUnavailable = 60,

    /// <summary>Front-end <see cref="DiagnosticCode.InternalError"/>.</summary>
    InternalError = 61,

    /// <summary>Front-end <see cref="DiagnosticCode.ParameterPropertyCollision"/>.</summary>
    ParameterPropertyCollision = 62,

    /// <summary>Front-end <see cref="DiagnosticCode.InvalidSpreadMarker"/>.</summary>
    InvalidSpreadMarker = 63,

    /// <summary>Front-end <see cref="DiagnosticCode.UnseparatedSameLineItem"/>.</summary>
    UnseparatedSameLineItem = 64,

    /// <summary>Front-end <see cref="DiagnosticCode.OpenTargetIsParameter"/>.</summary>
    OpenTargetIsParameter = 65,

    /// <summary>Front-end <see cref="DiagnosticCode.InvalidNumberLiteral"/>.</summary>
    InvalidNumberLiteral = 66,

    /// <summary>Front-end <see cref="DiagnosticCode.UnresolvedOpenTarget"/>.</summary>
    UnresolvedOpenTarget = 67,

    /// <summary>
    /// Front-end <see cref="DiagnosticCode.DiagnosticCountExceeded"/>: the error list is
    /// incomplete because the operation reported more diagnostics than
    /// <see cref="SourceProcessingLimits.MaxDiagnosticCount"/> allows one list to keep.
    /// </summary>
    DiagnosticCountExceeded = 68,

    // 69 is permanently unused (a removed family).

    /// <summary>Front-end <see cref="DiagnosticCode.SingletonSequencePattern"/>.</summary>
    SingletonSequencePattern = 70,

    /// <summary>Front-end <see cref="DiagnosticCode.UnforwardableParameter"/>.</summary>
    UnforwardableParameter = 71,

    /// <summary>Front-end <see cref="DiagnosticCode.UnliftableClauseFamily"/>.</summary>
    UnliftableClauseFamily = 72,

    /// <summary>Front-end <see cref="DiagnosticCode.UnforwardableCallable"/>.</summary>
    UnforwardableCallable = 73,

    /// <summary>A supplied computation depends on its own in-progress VALUE demand.</summary>
    DemandCycle = 74,

    // 75-79 were the double-quoted string and interpolation codes (STR-02), removed with those
    // features (STR-03, November 2026). The values are retired, never reused.

    /// <summary>Front-end <see cref="DiagnosticCode.RetiredColonSelection"/>.</summary>
    RetiredColonSelection = 80,

    /// <summary>Front-end <see cref="DiagnosticCode.InvalidMetaParameter"/>.</summary>
    InvalidMetaParameter = 81,

    /// <summary>Front-end <see cref="DiagnosticCode.SelfDependentInferredParameters"/>.</summary>
    SelfDependentInferredParameters = 82,

    /// <summary>Front-end <see cref="DiagnosticCode.StaticStructureLimitExceeded"/>.</summary>
    StaticStructureLimitExceeded = 83,

    /// <summary>Front-end <see cref="DiagnosticCode.UnboundLoadReference"/>.</summary>
    UnboundLoadReference = 84,

    /// <summary>Front-end <see cref="DiagnosticCode.UnsupportedDoubleQuotedString"/>.</summary>
    UnsupportedDoubleQuotedString = 85,

    /// <summary>Front-end <see cref="DiagnosticCode.DetachedOutputSpreadMarker"/>.</summary>
    DetachedOutputSpreadMarker = 86,

    /// <summary>Front-end <see cref="DiagnosticCode.RepeatedOutputSpreadMarker"/>.</summary>
    RepeatedOutputSpreadMarker = 87,

    /// <summary>Front-end <see cref="DiagnosticCode.OutputSpreadMarkerOnAlias"/>.</summary>
    OutputSpreadMarkerOnAlias = 88,

    /// <summary>Front-end <see cref="DiagnosticCode.MixedOutputSpreadMarkers"/>.</summary>
    MixedOutputSpreadMarkers = 89,

    /// <summary>Front-end <see cref="DiagnosticCode.OutputSpreadMarkerOnDeconstructionTarget"/>.</summary>
    OutputSpreadMarkerOnDeconstructionTarget = 90,

    /// <summary>Front-end <see cref="DiagnosticCode.OutputSpreadReferenceNeedsCall"/>.</summary>
    OutputSpreadReferenceNeedsCall = 91,

    /// <summary>Front-end <see cref="DiagnosticCode.DeferredBranchForwardsEnclosingParameter"/>, reported when the branch is selected.</summary>
    DeferredBranchForwardsEnclosingParameter = 92,

    /// <summary>
    /// Front-end <see cref="DiagnosticCode.UnreachableClauseAfterCatchAll"/>: a warning, so it never
    /// appears among the errors of a <see cref="RunResult.ParseFailure"/>. A host meets it by projecting
    /// a warning of <see cref="ParseResult.Diagnostics"/> with <see cref="KatLangError.FromDiagnostic"/>.
    /// </summary>
    UnreachableClauseAfterCatchAll = 93,

    /// <summary>Front-end <see cref="DiagnosticCode.ReservedLoadBinding"/>.</summary>
    ReservedLoadBinding = 94,

    /// <summary>
    /// The limit on simultaneously running <c>while</c>/<c>repeat</c> loops was exceeded
    /// (<see cref="EvalError.EvaluationLoopNestingExceeded"/>). An evaluation resource limit
    /// (see <see cref="KatLangError.IsResourceLimit"/>), numbered after the families that
    /// existed when it was added.
    /// </summary>
    EvaluationLoopNestingExceeded = 95,

    /// <summary>
    /// Front-end <see cref="DiagnosticCode.DeconstructionCountMismatch"/>: a warning, so like
    /// <see cref="UnreachableClauseAfterCatchAll"/> it never appears among the errors of a
    /// <see cref="RunResult.ParseFailure"/>. Reading a target of such an assignment fails with
    /// <see cref="ArityMismatch"/>, not with this code.
    /// </summary>
    DeconstructionCountMismatch = 96,
}
