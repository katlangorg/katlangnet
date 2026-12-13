using System.Runtime.CompilerServices;
using System.Text;

namespace KatLang;

/// <summary>
/// Structured evaluation error.
/// Corresponds to <c>Error</c> in the Lean specification.
/// <code>
/// inductive Error where
///   | unknownName      : Ident → Error
///   | unknownProperty  : String → Ident → Error
///   | notPublicProperty : String → Ident → Error
///   | localOnlyProperty : String → Ident → PropExposure → (reason : LocalOnlyReason := .exposure) → Error
///   | notAnAlgorithm   : String → Error
///   | illegalInOpen     : String → Error
///   | badOpenForm       : String → Error
///   | illegalInEval     : String → Error
///   | ambiguousOpen     : Ident → List String → Error
///   | arityMismatch     : Nat → Nat → Error
///   | badArity          : Error
///   | typeMismatch      : String → Error
///   | badIndex          : Error
///   | divByZero         : Error
///   | noMatchingBranch  : Ident → Error
///   | branchArityMismatch : Ident → Nat → Nat → Error
///   | branchOutputArityMismatch : Ident → Nat → Nat → Error
///   | duplicateProperty : Ident → Error
///   | duplicateBranchPattern : Error
///   | explicitParamsRequireOutput : Error
///   | missingOutput      : Error
///   | spreadMissingOutput : Error
///   | unresolvedImplicitParams : List Ident → Error
///   | withContext        : String → Error → Error
/// </code>
/// C# carries structured <see cref="ErrorContext"/> values in <see cref="WithContext"/>
/// while preserving Lean's user-visible context wording where needed.
///
/// <para>A C# <c>closed</c> hierarchy, like the Lean inductive: the nested records
/// declared here are its only variants and no other assembly can derive from it.
/// Inside this assembly a switch EXPRESSION naming every variant is
/// compiler-exhaustive with no catch-all arm, so adding a variant fails the build
/// at every such classifier (<see cref="Code"/>, the message formatter) until the
/// new case is decided. One variant
/// (<see cref="ModuleRegionMaterializationFailed"/>) is internal, so a switch
/// written OUTSIDE this assembly still needs a catch-all; hosts classify through
/// <see cref="Code"/> and <see cref="KatLangError"/> rather than by enumerating
/// variants.</para>
/// </summary>
public closed record EvalError
{
    /// <summary>Source location of the expression that caused this error.</summary>
    public SourceSpan? Span { get; init; }

    private readonly RuntimeStateSlot<bool> _isProjectionFailure;

    /// <summary>
    /// Provenance (META-S3-0b, NEED-06): this error is the completed outcome of a RUNTIME
    /// CALLABLE projection — a computation that FAILED to obtain an identity — never the
    /// successful absence of one. It is set at exactly one place, the CALLABLE single flight's
    /// completion (<c>NeedCell</c>), and read only by the absence classifiers
    /// (<c>Evaluator.IsLiftableError</c>, <c>Evaluator.IsAbsentIdentity</c>), so a runtime
    /// <see cref="NotAnAlgorithm"/> or <see cref="IllegalInEval"/> keeps its kind, span and
    /// context instead of becoming "no identity". C#-side metadata with no Lean counterpart
    /// (Lean's projection is already typed), carried in an equality-transparent slot that every
    /// <c>with</c> copy keeps; kind, payload, message, code and equality are unchanged.
    /// </summary>
    internal bool IsProjectionFailure
    {
        get => _isProjectionFailure.Value;
        init => _isProjectionFailure = new(value);
    }

    private readonly RuntimeStateSlot<IReadOnlyList<OutputSpreadNote>?> _outputSpreadNotes;

    /// <summary>
    /// Declaration-level output spreading (diagnostics only): the argument slots of the failing call that the
    /// FRONT END spread because their callee is declared with <c>*</c> (<c>Expr.SequenceSpread.InsertedFor</c>),
    /// when this error is that call's OWN cardinality failure or META refusal. The rendered message appends one
    /// note per slot (<c>KatLangError</c>), so a program whose calls changed meaning through a marker says why.
    /// C#-side presentation metadata with no Lean counterpart, carried in an equality-transparent slot that every
    /// <c>with</c> copy keeps; kind, payload, code and equality are unchanged. Null on every other error.
    /// </summary>
    internal IReadOnlyList<OutputSpreadNote>? OutputSpreadNotes
    {
        get => _outputSpreadNotes.Value;
        init => _outputSpreadNotes = new(value);
    }

    private EvalError() { }

    /// <summary>
    /// True for every host resource-limit outcome: runtime or weighted structural
    /// depth, loop nesting, steps, stack headroom, collection size and cumulative items, string size
    /// and cumulative string units, and display. A structural reference cycle is
    /// malformed host input, not a resource limit. Host cancellation is not an error
    /// value at all — a cancelled run throws <see cref="OperationCanceledException"/>
    /// and never produces an <see cref="EvalError"/> — so it is outside this
    /// classification. The check resolves through <see cref="WithContext"/> wrappers (the
    /// terminal the outermost frame recorded, read in constant work at any depth),
    /// and this is the one authoritative resource-limit classifier
    /// (<see cref="KatLangError.IsResourceLimit"/> delegates here); it never inspects
    /// message text.
    /// These stop accumulating call/property context on the way out: the limit is a
    /// property of the RUN, not of any one call on the chain,
    /// so the innermost span is preserved and a depth failure does not report one identical
    /// context frame per active invocation. For the same reason every such failure that
    /// evaluation actually reaches is TERMINAL for the run: evaluation never defers or
    /// absorbs it (a demanded cell keeps it as its terminal completion and the run budget
    /// retains it), so nothing is evaluated after it and a successful run never reached one.
    /// </summary>
    public bool IsResourceLimit => IsResourceLimitKind(UnwrapContext());

    // The classification of an error that is no context frame (see IsResourceLimit).
    private static bool IsResourceLimitKind(EvalError terminal) => terminal switch
    {
        EvaluationDepthExceeded
            or EvaluationLoopNestingExceeded
            or AstDepthLimitExceeded
            or EvaluationStepLimitExceeded
            or EvaluationStackExhausted
            or CollectionSizeLimitExceeded
            or MaterializationLimitExceeded
            or StringSizeLimitExceeded
            or StringMaterializationLimitExceeded
            or DisplayLengthLimitExceeded => true,
        // A host-built frame around a null inner error: the failure this property always had
        // there, when it read the inner error's own classification.
        null => throw new NullReferenceException(),
        _ => false,
    };

    /// <summary>
    /// Whether this is (or wraps) the run's <see cref="HostTermination"/> marker: the value an
    /// asynchronous twin run carries in place of a host exception or host cancellation. Internal,
    /// like the marker; no host ever reads it.
    /// </summary>
    internal bool IsHostTermination => UnwrapContext() is HostTermination;

    /// <summary>
    /// THE EVALUATOR'S ONE "TERMINAL FOR THE RUN" TEST: a resource limit
    /// (<see cref="IsResourceLimit"/>) or the run's host-termination marker
    /// (<see cref="IsHostTermination"/>). Neither is ever deferred, absorbed, turned into a branch
    /// non-match or another failure, or given call, property or item context on the way out. Every
    /// evaluator site that asks "may this failure be treated as an ordinary one" asks this, never
    /// <see cref="IsResourceLimit"/> alone, which stays the public classification of a failure a
    /// host can receive.
    /// </summary>
    internal bool IsTerminalForRun
    {
        get
        {
            // The outermost frame's recorded terminal, as IsResourceLimit reads it: this is asked
            // once per frame an ordinary failure leaves, so it must not walk the chain.
            var terminal = UnwrapContext();
            return terminal is HostTermination || IsResourceLimitKind(terminal);
        }
    }

    /// <summary>
    /// The error below every <see cref="WithContext"/> frame: the terminal the outermost frame
    /// RECORDED when it was built (<see cref="WithContext"/>), read in constant work and constant stack
    /// at any depth. Null only for a host-built frame whose inner error is null. Every classification of
    /// a chain decides on it — <see cref="IsResourceLimit"/>, <see cref="IsHostTermination"/>,
    /// <see cref="IsTerminalForRun"/>, <see cref="Code"/> and the evaluator's Q-36 readers
    /// (<c>Evaluator.IsOwnMissingOutputError</c>, <c>Evaluator.NestMissingOutput</c>): they are asked
    /// once per level a failure leaves, and a run's own chain grows with its nesting, which the async
    /// route does not bound by the stack, so walking the chain for each answer made unwinding a deep
    /// failure quadratic in its depth.
    /// </summary>
    internal EvalError UnwrapContext() => this is WithContext frame ? frame.RecordedTerminal! : this;

    /// <summary>
    /// Stable machine-readable classification of this error's semantic family —
    /// the one authoritative mapping from the concrete <see cref="EvalError"/>
    /// variants to the public <see cref="KatLangErrorCode"/> facade. Contextual
    /// <see cref="WithContext"/> wrappers resolve to their innermost error's
    /// family, so common classification never requires unwrapping. The three
    /// arity-shape variants (<see cref="ArityMismatch"/>,
    /// <see cref="VariadicArityMismatch"/>, <see cref="BadArity"/>) deliberately
    /// share <see cref="KatLangErrorCode.ArityMismatch"/> — one host-facing
    /// family, distinguishable through the structured error itself. Every other
    /// variant maps one-to-one. The mapping is compiler-exhaustive over the
    /// closed hierarchy: an unmapped future variant fails the build here instead
    /// of silently inheriting <see cref="KatLangErrorCode.Unspecified"/> or
    /// reaching a runtime fallback. Context wrappers are unwrapped through the
    /// terminal the outermost frame recorded, so classification is stack-safe and
    /// constant work even for deep host-built errors.
    /// </summary>
    public KatLangErrorCode Code
    {
        get
        {
            return UnwrapContext() switch
            {
                // Unwrapping has eliminated this variant; name it explicitly so
                // every future terminal variant still requires a mapping below.
                WithContext => throw new System.Diagnostics.UnreachableException(),
                UnknownName => KatLangErrorCode.UnknownName,
                UnknownProperty => KatLangErrorCode.UnknownProperty,
                NotPublicProperty => KatLangErrorCode.NotPublicProperty,
                LocalOnlyProperty => KatLangErrorCode.LocalOnlyProperty,
                NotAnAlgorithm => KatLangErrorCode.NotAnAlgorithm,
                IllegalInOpen => KatLangErrorCode.IllegalInOpen,
                BadOpenForm => KatLangErrorCode.BadOpenForm,
                IllegalInEval => KatLangErrorCode.IllegalInEval,
                DemandCycle => KatLangErrorCode.DemandCycle,
                AmbiguousOpen => KatLangErrorCode.AmbiguousOpen,
                ArityMismatch => KatLangErrorCode.ArityMismatch,
                VariadicArityMismatch => KatLangErrorCode.ArityMismatch,
                BadArity => KatLangErrorCode.ArityMismatch,
                TypeMismatch => KatLangErrorCode.TypeMismatch,
                BadIndex => KatLangErrorCode.BadIndex,
                DivByZero => KatLangErrorCode.DivisionByZero,
                NoMatchingBranch => KatLangErrorCode.NoMatchingBranch,
                BranchArityMismatch => KatLangErrorCode.BranchArityMismatch,
                BranchOutputArityMismatch => KatLangErrorCode.BranchOutputArityMismatch,
                DuplicateProperty => KatLangErrorCode.DuplicateProperty,
                DuplicateBranchPattern => KatLangErrorCode.DuplicateBranchPattern,
                ExplicitParametersRequireOutput => KatLangErrorCode.ExplicitParametersRequireOutput,
                MissingOutput => KatLangErrorCode.MissingOutput,
                SpreadMissingOutput => KatLangErrorCode.SpreadMissingOutput,
                UnresolvedImplicitParams => KatLangErrorCode.UnresolvedImplicitParams,
                EvaluationDepthExceeded => KatLangErrorCode.EvaluationDepthExceeded,
                EvaluationLoopNestingExceeded => KatLangErrorCode.EvaluationLoopNestingExceeded,
                EvaluationStepLimitExceeded => KatLangErrorCode.EvaluationStepLimitExceeded,
                CollectionSizeLimitExceeded => KatLangErrorCode.CollectionSizeLimitExceeded,
                MaterializationLimitExceeded => KatLangErrorCode.MaterializationLimitExceeded,
                StringSizeLimitExceeded => KatLangErrorCode.StringSizeLimitExceeded,
                StringMaterializationLimitExceeded => KatLangErrorCode.StringMaterializationLimitExceeded,
                DisplayLengthLimitExceeded => KatLangErrorCode.DisplayLengthLimitExceeded,
                EvaluationStackExhausted => KatLangErrorCode.EvaluationStackExhausted,
                AstDepthLimitExceeded => KatLangErrorCode.AstDepthLimitExceeded,
                AstCycleDetected => KatLangErrorCode.AstCycleDetected,
                ModuleRegionMaterializationFailed e => KatLangError.MapDiagnosticCode(e.Primary.Code),
                ObservationPending => throw ObservationPending.Escaped(),
                HostTermination => throw HostTermination.Escaped(),
            };
        }
    }

    /// <summary>Name could not be resolved in any scope.</summary>
    public sealed record UnknownName(string Name) : EvalError
    {
        private readonly RuntimeStateSlot<long> _detachedOwnerSerial;

        /// <summary>
        /// INERT since the owner decision of 2026-12-12 (option B): zero on every refusal, since no activation is
        /// detached. As it was defined:
        /// Diagnostic-only: for the refusal of a captured parameter whose lexical owner's activation is
        /// DETACHED (EXPORTED-DETACHED; <c>Evaluator.UnboundParameter</c>), the serial of that activation —
        /// the enclosing call whose input the name is; zero for every other unknown name. The detached
        /// evaluation of an exported property, or of an exported runtime alias's row, reads it on its failure
        /// path only, to name the property when the refused activation is one of its own enclosing calls
        /// (<c>Evaluator.FrameDetachedInputRefusal</c>). Never rendered: a serial is a runtime identity,
        /// and the report names the call by its declaration. C#-side metadata with no Lean counterpart —
        /// the structured kind and payload are unchanged — carried in an equality-transparent slot like the
        /// other diagnostic slots, so the span-attaching and context-wrapping copies keep it while record
        /// equality, hashing and text ignore it.
        /// </summary>
        internal long DetachedOwnerSerial
        {
            get => _detachedOwnerSerial.Value;
            init => _detachedOwnerSerial = new(value);
        }
    }

    /// <summary>Property not found on the target algorithm.</summary>
    public sealed record UnknownProperty(string ObjectDesc, string PropertyName) : EvalError;

    /// <summary>Property exists but is not public (e.g. private property accessed via open path).</summary>
    public sealed record NotPublicProperty(string ObjectDesc, string PropertyName) : EvalError;

    /// <summary>
    /// Property exists but is local-only and the access site lies outside an owner of what it
    /// captures (structural dot access, an <c>open</c> path step, or an <c>open</c>-provided name),
    /// or is declared only inside a conditional family's branches. Until the owner decision of 2026-12-12
    /// (option B) it also refused a detached reader's reuse of a retained runtime-alias binding cell, naming the
    /// alias with its own declared exposure and the <see cref="Reason"/>
    /// <see cref="LocalOnlyPropertyReason.NamedAliasReuse"/>, or, for an alias with no property of its own,
    /// the placeholder name <c>alias</c>, exposure <see cref="PropertyExposure.LocalOnlyConditionalAlgorithm"/>
    /// and <see cref="LocalOnlyPropertyReason.UnnamedAliasReuse"/>; the evaluator makes neither refusal now.
    /// Lean: <c>localOnlyProperty</c> with its <c>LocalOnlyReason</c>.
    /// </summary>
    public sealed record LocalOnlyProperty(string ObjectDesc, string PropertyName, PropertyExposure Exposure) : EvalError
    {
        /// <summary>
        /// Why the refusal was made where <see cref="Exposure"/> does not say (Lean <c>LocalOnlyReason</c>):
        /// <see cref="LocalOnlyPropertyReason.NamedAliasReuse"/> for the reuse refusal of an alias with a
        /// property of its own and <see cref="LocalOnlyPropertyReason.UnnamedAliasReuse"/> for an alias with
        /// none, both set only where the evaluator refused that reuse — which it no longer does since the owner
        /// decision of 2026-12-12 (option B), so every refusal it makes has
        /// <see cref="LocalOnlyPropertyReason.Exposure"/>. An error constructed from the other
        /// fields alone has <see cref="LocalOnlyPropertyReason.Exposure"/>, whatever its names and exposure.
        /// Part of the error's equality, so a copy keeps it and a reconstruction sets it.
        /// </summary>
        public LocalOnlyPropertyReason Reason { get; init; }

        /// <summary>
        /// For <see cref="PropertyExposure.LocalOnlyCapturedAncestorParameters"/>: the required
        /// ancestor-owned parameter names the refused member captures
        /// (<see cref="Property.RequiredAncestorParameters"/>); null when not reported.
        /// Compared by content, so equal refusals of equal declarations are equal errors.
        /// </summary>
        public IReadOnlyList<string>? RequiredParameters { get; init; }

        private readonly RuntimeStateSlot<long> _detachedOwnerSerial;

        /// <summary>
        /// INERT since the owner decision of 2026-12-12 (option B): zero on every refusal. As it was defined:
        /// Diagnostic-only, as <see cref="UnknownName.DetachedOwnerSerial"/>: for a refusal a DETACHED activation
        /// caused (EXPORTED-DETACHED), the serial of that activation — the enclosing call whose input was refused:
        /// the key of a refused local-only read (<c>Evaluator.DetachedLocalOnlyRead</c>, and the retained cell's
        /// refused input read in <c>Evaluator.AnnotatedLocalOnlyRead</c>), the required owner of a refused member
        /// access (<c>Evaluator.AccessOwnersUsable</c>, <c>AliasCellInputs.AdmitMemberAccess</c>) and the recorded
        /// input a refused reuse of a retained alias's binding depends on (<c>AliasCellInputs.Admit</c>). Zero for
        /// every other refusal: a member declared only in branches, and an access no detached activation refused.
        /// The detached evaluation of an exported
        /// property, or of an exported runtime alias's row, reads it on its failure path only, to name the property
        /// when the refused activation is one of its own enclosing calls (<c>Evaluator.FrameDetachedInputRefusal</c>).
        /// Never rendered and never compared: C#-side metadata with no Lean counterpart, carried in an
        /// equality-transparent slot that the hand-written equality, hashing and text above leave out, while the
        /// span-attaching and context-wrapping copies keep it.
        /// </summary>
        internal long DetachedOwnerSerial
        {
            get => _detachedOwnerSerial.Value;
            init => _detachedOwnerSerial = new(value);
        }

        /// <summary>Formats required names by content, independently of their collection representation.</summary>
        public override string ToString()
            => $"LocalOnlyProperty {{ Span = {Span}, IsResourceLimit = {IsResourceLimit}, Code = {Code}, ObjectDesc = {ObjectDesc}, PropertyName = {PropertyName}, Exposure = {Exposure}, RequiredParameters = {(RequiredParameters is null ? "" : "[" + ExprNameRenderer.BoundedJoin(RequiredParameters, ", ") + "]")}, Reason = {Reason} }}";

        public bool Equals(LocalOnlyProperty? other)
            => other is not null
                && EqualityContract == other.EqualityContract
                && Span == other.Span
                && ObjectDesc == other.ObjectDesc
                && PropertyName == other.PropertyName
                && Exposure == other.Exposure
                && Reason == other.Reason
                && (RequiredParameters is null
                    ? other.RequiredParameters is null
                    : other.RequiredParameters is not null
                        && RequiredParameters.SequenceEqual(other.RequiredParameters, StringComparer.Ordinal));

        public override int GetHashCode()
            => HashCode.Combine(
                Span,
                ObjectDesc,
                PropertyName,
                Exposure,
                Reason,
                RequiredParameters is null ? 0 : RequiredParameters.Count);
    }

    /// <summary>
    /// A position that invokes its argument received no callable identity: a callee, a user
    /// higher-order parameter, a builtin callback or a loop step holds a value (Q-06). The
    /// description names the parameter (<c>param(f)</c>), the number, the builtin slot's role
    /// ("map transform", "repeat step", ...) or the expression shape.
    /// </summary>
    public sealed record NotAnAlgorithm(string Description) : EvalError;

    /// <summary>Semantic restriction in an open expression (e.g. builtin not allowed).</summary>
    public sealed record IllegalInOpen(string Reason) : EvalError;

    /// <summary>Syntactic form not allowed in open position.</summary>
    public sealed record BadOpenForm(string Reason) : EvalError;

    /// <summary>
    /// A value of an accepted kind outside the operation's domain (an empty collection for
    /// <c>min</c>/<c>max</c>/<c>avg</c>, a fractional or negative count, <c>0 ^ -1</c>, ...; Q-27),
    /// or an expression form a host-built tree may not evaluate (e.g. a surviving Grace node).
    /// </summary>
    public sealed record IllegalInEval(string Reason) : EvalError;

    /// <summary>A supplied computation depends on its own in-progress VALUE demand.</summary>
    public sealed record DemandCycle() : EvalError;

    /// <summary>Multiple opens provide the same name publicly.</summary>
    public sealed record AmbiguousOpen(string Name, IReadOnlyList<string> Providers) : EvalError;

    /// <summary>Parameter count does not match argument count (with counts).</summary>
    public sealed record ArityMismatch(int Expected, int Actual) : EvalError
    {
        private readonly RuntimeStateSlot<IReadOnlyList<ImplicitParameterProvenance>?> _inferredImplicitParameters;

        internal CallableSignature? Signature { get; init; }

        /// <summary>
        /// Diagnostic-only provenance of the callee's implicit parameters that
        /// were inferred from unresolved identifiers (name, original source
        /// occurrence, optional near-miss suggestion); <c>null</c> when the
        /// callee has none. Like <see cref="Signature"/>, this is C#-side
        /// diagnostic metadata with no Lean counterpart — the structured error
        /// kind and its Lean-modeled payload are unchanged. The list is one
        /// snapshot of the callee's notes taken when the error is built; it is
        /// carried in an equality-transparent slot, so the span-attaching and
        /// context-wrapping <c>with</c> copies on the way out keep it while
        /// record equality, hashing, and printing ignore it.
        /// </summary>
        internal IReadOnlyList<ImplicitParameterProvenance>? InferredImplicitParameters
        {
            get => _inferredImplicitParameters.Value;
            init => _inferredImplicitParameters = new(value);
        }

        private readonly RuntimeStateSlot<ClosedListForwardingGap?> _forwardingGap;

        /// <summary>
        /// Diagnostic-only: on the rejected zero-argument value demand of a written bare reference that a closed
        /// parameter list left unlifted, that occurrence's own <see cref="Expr.Resolve.ForwardingGap"/> — the names
        /// nothing in scope could pass to the callee — so the rendered message explains why the callee received zero
        /// arguments (<see cref="KatLangError"/>). <c>null</c> on every other error. C#-side presentation metadata with
        /// no Lean counterpart, in an equality-transparent slot like <see cref="InferredImplicitParameters"/>: kind,
        /// payload, code, span and equality are unchanged.
        /// </summary>
        internal ClosedListForwardingGap? ForwardingGap
        {
            get => _forwardingGap.Value;
            init => _forwardingGap = new(value);
        }
    }

    /// <summary>A variadic callable did not receive enough items for its fixed parameters.</summary>
    public sealed record VariadicArityMismatch(string CalleeName, int ExpectedMinimum, int Actual) : EvalError
    {
        internal CallableSignature? Signature { get; init; }
    }

    /// <summary>
    /// A supply or output cardinality failure without a count payload: an unpacking or shape
    /// count, an emitted-slot count, or NEED-04's unequal values for a repeated parameter name —
    /// never a value-kind or domain failure (Q-27).
    /// </summary>
    public sealed record BadArity() : EvalError;

    /// <summary>A present value of a kind the operation does not accept (e.g. a string, Boolean, sequence or list where a number is expected; Q-27).</summary>
    public sealed record TypeMismatch(string Message) : EvalError;

    /// <summary>A selection names no position: an index out of range, negative or not whole, or <c>first</c>/<c>last</c> of an empty collection (SEQ-04, Q-27).</summary>
    public sealed record BadIndex() : EvalError;

    /// <summary>Division or modulo by zero.</summary>
    public sealed record DivByZero() : EvalError;

    /// <summary>Conditional algorithm: no branch pattern matched the call arguments.</summary>
    public sealed record NoMatchingBranch(string AlgorithmName) : EvalError;

    /// <summary>Conditional algorithm: branch top-level arity mismatch.</summary>
    public sealed record BranchArityMismatch(string AlgorithmName, int Expected, int Actual) : EvalError;

    /// <summary>Conditional algorithm: branch top-level output arity mismatch.</summary>
    public sealed record BranchOutputArityMismatch(string AlgorithmName, int Expected, int Actual) : EvalError;

    /// <summary>Algorithm defines the same property name more than once.</summary>
    public sealed record DuplicateProperty(string Name) : EvalError;

    /// <summary>Conditional algorithm has match-equivalent branch patterns.</summary>
    public sealed record DuplicateBranchPattern() : EvalError;

    /// <summary>Explicit algorithm parameters require an algorithm output.</summary>
    public sealed record ExplicitParametersRequireOutput() : EvalError;

    /// <summary>Forced user-defined algorithm value does not define an output.</summary>
    public sealed record MissingOutput() : EvalError
    {
        private readonly RuntimeStateSlot<bool> _isSelectedMemberOutput;

        /// <summary>
        /// Diagnostic-only: this missing output came from a SELECTED STRUCTURAL MEMBER — the
        /// zero-argument member read <c>R.n</c> (DOT-01), or an explicit member invocation's
        /// unclaimed nested failure — never its receiver's. A dot context
        /// alone cannot tell a member named <c>string</c> (selected like any member, Q-17 S-C)
        /// from the <c>.string</c> intrinsic, which demands its RECEIVER's value and so blames the
        /// receiver; the renderer reads this to name the member reference. Like the other
        /// diagnostic slots, C#-side metadata with no Lean counterpart — the structured kind is
        /// unchanged — carried in an equality-transparent slot, so the span-attaching and
        /// context-wrapping <c>with</c> copies keep it while record equality ignores it.
        /// </summary>
        internal bool IsSelectedMemberOutput
        {
            get => _isSelectedMemberOutput.Value;
            init => _isSelectedMemberOutput = new(value);
        }

        private readonly RuntimeStateSlot<bool> _isNested;

        /// <summary>
        /// WHOSE missing output this is (X-29 / Q-36, decided 2026-10-24) — Lean
        /// <c>MissingOutputOrigin</c>: <c>false</c> (<c>own</c>) when it was raised by the output
        /// check of the computation being demanded, <c>true</c> (<c>nested</c>) once it has left a
        /// SUBORDINATE computation of another one (an output row, an operator or constructor
        /// operand, a builtin's argument or callback, an argument the binder inspects, a dot
        /// intrinsic's receiver; <c>Evaluator.NestMissingOutput</c>). It belongs to the completed
        /// failure, so every memo (a property's cached outcome, a need cell's completed outcome)
        /// keeps it for every consumer. The spread is the one DECISION that reads it: an operand's
        /// own missing output is <see cref="SpreadMissingOutput"/>, a nested one is preserved.
        /// Diagnostics read it too (2026-11-08): a report names a binding or callee as output-less
        /// only when the missing output is that subject's own (<c>Evaluator.IsOwnForBlame</c>); a
        /// nested one keeps the innermost generic report at its own span. The public category is
        /// <see cref="KatLangErrorCode.MissingOutput"/> either way; carried in an
        /// equality-transparent slot, so the span-attaching and context-wrapping copies keep it
        /// while record equality ignores it.
        /// </summary>
        internal bool IsNested
        {
            get => _isNested.Value;
            init => _isNested = new(value);
        }

        private readonly RuntimeStateSlot<bool> _keepsOwnBlame;

        /// <summary>
        /// Diagnostic-only (2026-11-08): this NESTED missing output still counts as OWN for blame
        /// (<c>Evaluator.IsOwnForBlame</c>), because it was nested only AFTER the subject it belongs
        /// to was identified: either it was nested while it sat directly under that subject's
        /// context frame (<c>F() + 1</c> with an output-less <c>F</c>: the call frame still claims
        /// it), or it was nested only by a transparent layer whose subject the next frame names: the
        /// deconstruction plumbing (the written right-hand side's own missing output reaching a
        /// target's read, so <c>x, y = { }</c> keeps rendering exactly as <c>x = { }</c>, F3), or a
        /// structural carrier crossed by a VALUE read of its terminal (<c>A = { P }</c>, M4★). It
        /// never changes <see cref="IsNested"/>, so no spread decision moves. C#-side metadata with
        /// no Lean counterpart (Lean has neither call-frame rendering nor deconstruction, and frames a
        /// carrier's terminal binding before nesting it), carried in an equality-transparent slot like
        /// the other diagnostic slots.
        /// </summary>
        internal bool KeepsOwnBlame
        {
            get => _keepsOwnBlame.Value;
            init => _keepsOwnBlame = new(value);
        }
    }

    /// <summary>Spread operand did not produce output.</summary>
    public sealed record SpreadMissingOutput() : EvalError;

    /// <summary>
    /// Unresolved implicit parameters: nothing supplies them. For a program root, whose inferred inputs
    /// have no caller, <see cref="ParamNames"/> are the inputs of the first output row that requires one,
    /// reported when evaluation reaches that row (Q-42), or the root's whole signature when no output row
    /// requires one (a host-built root included), reported before any row. A written block read as a
    /// value reports its own inferred parameters.
    /// </summary>
    public sealed record UnresolvedImplicitParams(IReadOnlyList<string> ParamNames) : EvalError
    {
        private readonly RuntimeStateSlot<IReadOnlyList<ImplicitParameterProvenance>?> _inferredImplicitParameters;

        /// <summary>
        /// Diagnostic-only provenance for the subset of <see cref="ParamNames"/>
        /// that carry inferred-origin metadata (source occurrence and optional
        /// near-miss suggestion); <c>null</c> when none do (e.g. host-built
        /// parameter lists). No Lean counterpart — the structured error kind
        /// and its Lean-modeled payload are unchanged. Carried in an
        /// equality-transparent slot exactly like
        /// <see cref="ArityMismatch.InferredImplicitParameters"/>.
        /// </summary>
        internal IReadOnlyList<ImplicitParameterProvenance>? InferredImplicitParameters
        {
            get => _inferredImplicitParameters.Value;
            init => _inferredImplicitParameters = new(value);
        }
    }

    /// <summary>
    /// Evaluation reached the deterministic limit on simultaneously active dynamic
    /// algorithm invocations (<see cref="EvaluationLimits.MaxDepth"/>, bounded by
    /// <see cref="EvaluationLimits.MaxSupportedDepth"/>). Host-runtime resource policy,
    /// not a property of the KatLang program: an in-budget program is unaffected.
    /// </summary>
    public sealed record EvaluationDepthExceeded(int Limit) : EvalError;

    /// <summary>
    /// Evaluation would have started one <c>while</c>/<c>repeat</c> loop more than may run at
    /// once (<see cref="EvaluationLimits.MaxLoopNesting"/>, <see cref="EvaluationLimits.DefaultMaxLoopNesting"/>
    /// when unset, bounded by <see cref="EvaluationLimits.MaxSupportedLoopNesting"/>).
    /// <paramref name="Limit"/> is the limit actually enforced: that many loops had started
    /// running and had yet to finish when the next one was refused. The refused loop runs
    /// nothing — no round, no step invocation — and charges nothing. Host-runtime resource
    /// policy, not a property of the KatLang program: a program that stays within the limit is
    /// unaffected. Distinct from <see cref="EvaluationDepthExceeded"/>, which bounds active
    /// algorithm invocations: a running loop charges no depth.
    /// </summary>
    public sealed record EvaluationLoopNestingExceeded(int Limit) : EvalError;

    /// <summary>
    /// Evaluation reached the deterministic step budget
    /// (<see cref="EvaluationLimits.MaxSteps"/>). One step is charged per dynamic
    /// algorithm invocation and per loop iteration.
    /// </summary>
    public sealed record EvaluationStepLimitExceeded(long Limit) : EvalError;

    /// <summary>
    /// A single collection would have exceeded the item-slot limit for one materialized
    /// sequence or exact list (<see cref="EvaluationLimits.MaxCollectionItems"/>, bounded
    /// by <see cref="EvaluationLimits.MaxSupportedCollectionItems"/>). Reported BEFORE the
    /// collection is allocated. Payload is machine-independent: item counts, never bytes.
    /// <see cref="RunResult.Success.TryGetHostAtoms"/> reports this error when the requested
    /// projection exceeds the same limit. The success remains usable. The error has no source
    /// span, <c>Requested</c> is the first excess item (limit + 1), and a <see cref="WithContext"/>
    /// frame names the projection. <see cref="KatLangEngine.EvaluateToAtoms"/> and
    /// <see cref="KatLangEngine.EvaluateToAtomsAsync"/> throw the same refusal in a
    /// <see cref="KatLangException"/>. The low-level <c>Evaluator.RunFlat</c> and
    /// <c>Evaluator.RunFlatAsync</c> entry points return the bare limit error.
    /// Also reported, with the supply's full size as <c>Requested</c>, when a TRANSIENT item supply
    /// (a call's arguments, a selection's selectors, a loop step's rows) would retain more
    /// items after spread expansion than the same limit; the expansion is never built.
    /// </summary>
    public sealed record CollectionSizeLimitExceeded(int Limit, long Requested) : EvalError;

    /// <summary>
    /// The run's cumulative materialized item-slot budget
    /// (<see cref="EvaluationLimits.MaxMaterializedItems"/>) was exhausted. Counts slots
    /// CREATED across the run; it is not a live-memory measure.
    /// </summary>
    public sealed record MaterializationLimitExceeded(long Limit) : EvalError;

    /// <summary>
    /// One language string value would have exceeded the per-string length limit
    /// (<see cref="EvaluationLimits.MaxStringLength"/>, bounded by
    /// <see cref="EvaluationLimits.MaxSupportedStringLength"/>). Reported BEFORE the string
    /// is created. Lengths are UTF-16 code units, never bytes: CLR string representation
    /// and per-object overhead vary.
    /// </summary>
    public sealed record StringSizeLimitExceeded(int Limit, long Requested) : EvalError;

    /// <summary>
    /// The run's cumulative language-string budget
    /// (<see cref="EvaluationLimits.MaxMaterializedStringChars"/>) was exhausted. Counts
    /// UTF-16 code units CREATED across the run; it is not a live-memory measure.
    /// </summary>
    public sealed record StringMaterializationLimitExceeded(long Limit) : EvalError;

    /// <summary>
    /// Rendering a value or error to display text would have exceeded the rendered-output
    /// limit (<see cref="EvaluationLimits.MaxDisplayLength"/>, bounded by
    /// <see cref="EvaluationLimits.MaxSupportedDisplayLength"/>). This is a property of the
    /// RENDERING, not of the value: the structured result is unaffected and remains
    /// available through <see cref="KatLangEngine.Run(string, RunOptions)"/>. It is never
    /// placed in a <see cref="RunResult"/> failure list; rendering surfaces report it
    /// structurally through <see cref="DisplayRendering.LimitError"/>.
    /// </summary>
    public sealed record DisplayLengthLimitExceeded(int Limit) : EvalError;

    /// <summary>
    /// Evaluation stopped because host stack headroom ran out before the deterministic
    /// depth limit was reached. This is the machine-dependent backstop that keeps
    /// stack-expensive evaluation shapes from terminating the process; it carries no
    /// machine-specific payload precisely because the boundary is not a semantic fact.
    /// Whether and where it fires depends on the host — the thread and its stack size, the
    /// build, the runtime and its JIT state, the platform, and the evaluation route — but
    /// never on which <see cref="EvaluationLimits"/> are configured; only this error kind is
    /// part of the language contract, never a depth at which it occurs.
    /// </summary>
    public sealed record EvaluationStackExhausted() : EvalError;

    /// <summary>
    /// The pre-evaluation structural safety preflight rejected the program tree because
    /// its WEIGHTED STRUCTURAL DEPTH exceeds <paramref name="Limit"/>
    /// (<see cref="EvaluationLimits.MaxAstDepth"/>, bounded by
    /// <see cref="EvaluationLimits.MaxSupportedAstDepth"/>). The metric is a
    /// consumer-faithful structural depth budget over the longest
    /// parent-to-descendant path, NOT a literal node count: most nodes cost one unit,
    /// but on the evaluator gates a dot-call link costs THREE units (its resolution
    /// machinery consumes several stack frames per link) and the internal
    /// sequence-join kinds cost ZERO (every consumer walks their spines iteratively),
    /// so a ~100-link dot-call chain reaches a limit of 300 units. Reported BEFORE any
    /// recursive validation, optimization, or evaluation touches the tree, because a
    /// tree this deep can otherwise terminate the process with an unhandleable
    /// <see cref="StackOverflowException"/>. Successfully elaborated public parse
    /// results stay within the hard ceiling; this error remains reachable through
    /// host-constructed ASTs, raw syntax trees between the parser's larger raw gate
    /// and this evaluation gate, and configured lower limits. Distinct from
    /// <see cref="EvaluationDepthExceeded"/>, which bounds
    /// RUNTIME algorithm recursion of an accepted program.
    /// </summary>
    public sealed record AstDepthLimitExceeded(int Limit) : EvalError;

    /// <summary>
    /// The pre-evaluation structural safety preflight found a reference cycle in the
    /// program tree: some node reaches itself again through its own children. A cyclic
    /// graph is not a valid KatLang program (recursive walkers would never terminate),
    /// and is only constructible by mutating the caller-owned collections behind a
    /// host-built AST after construction — the parser cannot produce one. Shared
    /// ACYCLIC subtrees are legal and are not reported as cycles.
    /// </summary>
    public sealed record AstCycleDetected() : EvalError;

    /// <summary>
    /// [HOST] B2c — materializing the deferred module region of a SELECTED conditional
    /// branch failed: the branch's own module dependencies (loaded only on selection) or the
    /// body's demand-time elaboration produced front-end error diagnostics. They are the
    /// very diagnostics the equivalent eager load would have produced — same
    /// <see cref="DiagnosticCode"/>, same branch-local source span, same module identity —
    /// surfaced at selection time instead of parse time. Internal by design: hosts observe
    /// it through <see cref="KatLangError"/>, whose code and span come from
    /// <see cref="Primary"/>. No Lean counterpart: Lean's input model has no external modules
    /// and no demand timing.
    /// </summary>
    internal sealed record ModuleRegionMaterializationFailed(IReadOnlyList<Diagnostic> Diagnostics) : EvalError
    {
        /// <summary>The first error diagnostic: the facade's code and span source.</summary>
        public Diagnostic Primary
        {
            get
            {
                foreach (var diagnostic in Diagnostics)
                {
                    if (diagnostic.Severity == DiagnosticSeverity.Error)
                        return diagnostic;
                }

                return Diagnostics[0];
            }
        }

        internal static ModuleRegionMaterializationFailed From(IReadOnlyList<Diagnostic> diagnostics)
        {
            if (diagnostics.Count == 0)
            {
                throw new InvalidOperationException(
                    "Internal error: a deferred module region failed to materialize without reporting a diagnostic.");
            }

            var error = new ModuleRegionMaterializationFailed(diagnostics);
            return error with { Span = error.Primary.Span };
        }
    }

    /// <summary>
    /// The answer of a NON-INITIATING observation (META-S3-0b) that reached a computation with no
    /// observable outcome yet — a VALUE that is not complete or a runtime CALLABLE projection that
    /// is not published — which the observation must not start. It exists only inside an
    /// observation scope (<c>NeedCell.ObservationScope</c>): the scope's owner discards the
    /// resolver's result whenever the scope recorded a pending operation, so the marker never
    /// reaches a cell memo, a host, a diagnostic or a report. Not a KatLang error category.
    /// </summary>
    internal sealed record ObservationPending : EvalError
    {
        internal static ObservationPending Instance { get; } = new();

        internal static System.Diagnostics.UnreachableException Escaped()
            => new("META-S3-0b: a non-initiating observation's pending marker escaped its observation scope.");
    }

    /// <summary>
    /// THE RUN'S HOST-TERMINATION MARKER (November 2026; C# execution control of the asynchronous
    /// twin route, with no Lean counterpart and no language, API or observable-outcome change). A
    /// run ended by its host — a host operation's exception, a faulted host awaitable, or host
    /// cancellation — ends with that EXCEPTION, the same object, at the public entry point. Inside
    /// an asynchronous twin run that exception is not thrown through the evaluator's
    /// <c>async</c> frames: every such frame freezes and restores the exception's growing stack
    /// trace, so one host failure cost time and memory quadratic in the evaluation depth. The run's
    /// budget retains the exception once (<c>EvaluationBudget.RetainHostTermination</c>) and this
    /// marker travels upward as an ordinary failed result instead; the run's entry point rethrows
    /// the retained exception with its dispatch information
    /// (<c>EvaluationBudget.RethrowHostTermination</c>).
    ///
    /// <para>The marker exists only inside that boundary and is TERMINAL for the run
    /// (<see cref="IsTerminalForRun"/>): every budget chokepoint answers with it from then on, so
    /// nothing is evaluated after it, no consumer absorbs it, and whatever value or failure the
    /// root would otherwise return is replaced by the retained exception. It carries nothing: one
    /// shared instance, and a copy only where a span was attached on the way out. It is not a
    /// KatLang error category, so classifying or rendering it fails loud.</para>
    /// </summary>
    internal sealed record HostTermination : EvalError
    {
        internal static HostTermination Marker { get; } = new();

        internal static System.Diagnostics.UnreachableException Escaped()
            => new("The run's host-termination marker escaped the asynchronous run boundary that rethrows its exception.");
    }

    /// <summary>Contextual wrapper attaching structured context to an inner error.</summary>
    public sealed record WithContext : EvalError
    {
        public ErrorContext ErrorContext { get; }

        // THE CHAIN'S TERMINAL, RECORDED WHEN THE FRAME IS BUILT (November 2026; C# implementation
        // only, no semantic, API or equality change). The error below every frame of this chain — what
        // UnwrapContext formerly found by walking it — is written by Inner's init accessor from the inner
        // frame's own record (or the inner error itself), so it costs one read per frame built and every
        // classification of the chain reads it here, never walking. A frame owns its inner chain and both
        // are immutable, so the record can never go stale: the constructor, WithInner (the Q-36 rebuilds,
        // `with { Inner = ... }`) and every other copy either set Inner through the accessor or copy the
        // frame with its Inner and its record together (`with { Span = ... }`). It sits in an
        // equality-transparent runtime slot, declared before Inner, exactly as a synthesized record would
        // compare and hash it (FrameEquals, FrameHash).
        private readonly RuntimeStateSlot<EvalError?> _terminal;

        /// <summary>The error this frame gives context to.</summary>
        public EvalError Inner
        {
            get
            {
                // TEST SEAM: counts the context-chain reads of an activated flow (one static load otherwise).
                if (Evaluation.ContextChainReadTestSeam.IsActive)
                    Evaluation.ContextChainReadTestSeam.NoteRead();
                return field;
            }
            private init
            {
                field = value;
                _terminal = new(value?.UnwrapContext());
            }
        }

        /// <summary>
        /// The error below every frame of this chain, recorded when this frame was built
        /// (<see cref="UnwrapContext"/>); null only below a host-built frame whose inner error is null.
        /// </summary>
        internal EvalError? RecordedTerminal => _terminal.Value;

        public string Context => ErrorContext.ToString();

        /// <summary>The same frame (its span and every runtime slot) around <paramref name="inner"/>.</summary>
        internal WithContext WithInner(EvalError inner) => this with { Inner = inner };

        public WithContext(ErrorContext errorContext, EvalError inner)
        {
            ErrorContext = errorContext;
            Inner = inner;
        }

        public WithContext(string context, EvalError inner)
            : this(new TextErrorContext(context), inner)
        {
        }

        public void Deconstruct(out ErrorContext errorContext, out EvalError inner)
        {
            errorContext = ErrorContext;
            inner = Inner;
        }

        // ── Native record members without recursion on Inner ────────────────────────────────
        // Synthesized record equality, hashing and text follow Inner once per frame on the caller's
        // stack. Host-built chains and failures from deeply nested async loop steps can exceed that
        // stack. The three members below are the synthesized ones written as loops:
        // the same fields through the same default comparers in the same order, the same hash
        // value and the same text. The recorded terminal is one of those fields: a transparent
        // runtime slot, equal to every other and hashing to zero at its position, as the compiler
        // folds a slot. A frame has ONE inner error, so the chain is a list — no shared
        // paths to memoize, unlike the AST records of RecordGraphEquality. Only reflection can make
        // a frame its own inner error; such a chain has no answer here (formerly a stack overflow).

        /// <summary>Record equality, as synthesized, without recursion on <see cref="Inner"/>.</summary>
        public bool Equals(WithContext? other)
        {
            var left = this;
            var right = other;
            while (!ReferenceEquals(left, right))
            {
                if (right is null || !left.FrameEquals(right))
                    return false;

                // The default comparer over the two inner errors: it calls this member again only
                // when both are frames, which is the one case continued here instead.
                if (left.Inner is not WithContext nextLeft || right.Inner is not WithContext nextRight)
                    return RecordGraphEquality.FieldEquals(left.Inner, right.Inner);

                (left, right) = (nextLeft, nextRight);
            }

            return true;
        }

        /// <summary>
        /// The fields declared before <see cref="Inner"/>: the base record's part, then the context and
        /// the recorded terminal's transparent slot.
        /// </summary>
        private bool FrameEquals(WithContext other)
            => base.Equals(other)
                && RecordGraphEquality.FieldEquals(ErrorContext, other.ErrorContext)
                && RecordGraphEquality.FieldEquals(_terminal, other._terminal);

        /// <inheritdoc />
        public override int GetHashCode()
        {
            // Inner is the LAST field, so the synthesized hash is `frame part + Inner's hash`:
            // the sum over the chain needs no continuation and no stack.
            var hash = 0;
            EvalError? inner = this;
            while (inner is WithContext frame)
            {
                hash = unchecked(hash + frame.FrameHash());
                inner = frame.Inner;
            }

            return unchecked(hash + EqualityComparer<EvalError>.Default.GetHashCode(inner!));
        }

        /// <summary>The synthesized hash of this frame with a zero inner hash folded in at <see cref="Inner"/>'s position.</summary>
        private int FrameHash() => RecordGraphEquality.CombineChild(
            RecordGraphEquality.Combine(RecordGraphEquality.Combine(base.GetHashCode(), ErrorContext), _terminal), 0);

        /// <summary>
        /// The synthesized member list — <c>Span</c>, <c>IsResourceLimit</c>, <c>Code</c>,
        /// <c>ErrorContext</c>, <c>Inner</c>, <c>Context</c> — with nested frames written into the
        /// same builder instead of through one <c>ToString</c> per frame.
        /// </summary>
        protected override bool PrintMembers(StringBuilder builder)
        {
            // Formatting a context can invoke a caller-owned collection that re-enters
            // ToString. Keep the stack check the generated base PrintMembers provided.
            RuntimeHelpers.EnsureSufficientExecutionStack();

            // Both inherited classifications are the terminal error's, for every frame alike:
            // read once, from the recorded terminal, they keep the text linear in the chain.
            var terminal = UnwrapContext();
            var isResourceLimit = terminal.IsResourceLimit.ToString();
            var code = terminal.Code.ToString();
            Stack<WithContext>? parents = null;
            var frame = this;
            while (true)
            {
                builder.Append("Span = ").Append(frame.Span)
                    .Append(", IsResourceLimit = ").Append(isResourceLimit)
                    .Append(", Code = ").Append(code)
                    .Append(", ErrorContext = ").Append(frame.ErrorContext)
                    .Append(", Inner = ");

                if (frame.Inner is not WithContext child)
                    break;

                (parents ??= new()).Push(frame);
                // What the nested frame's synthesized ToString writes around its members.
                builder.Append(nameof(WithContext)).Append(" { ");
                frame = child;
            }

            builder.Append(frame.Inner).Append(", Context = ").Append(frame.Context);
            while (parents is not null && parents.TryPop(out var parent))
                builder.Append(" }, Context = ").Append(parent.Context);
            return true;
        }
    }
}

/// <summary>
/// Why an <see cref="EvalError.LocalOnlyProperty"/> refusal was made where its
/// <see cref="EvalError.LocalOnlyProperty.Exposure"/> does not say (Lean <c>LocalOnlyReason</c>; owner
/// decisions of 2026-12-04 and 2026-12-07). The error code stays <see cref="KatLangErrorCode.LocalOnlyProperty"/>
/// for every reason, so a host that classifies by code alone handles each the same way.
/// </summary>
public enum LocalOnlyPropertyReason
{
    /// <summary>
    /// The refusal's exposure, with its required parameter names, states the reason. Every refusal the
    /// evaluator makes has it since the owner decision of 2026-12-12 (option B), which deleted the two alias
    /// reuse refusals below, and so does an error constructed without a reason: nothing assigns another
    /// reason from an error's names, exposure or message.
    /// </summary>
    Exposure = 0,

    /// <summary>
    /// NO LONGER GIVEN since the owner decision of 2026-12-12 (option B): no reuse is refused. Kept in the
    /// enum until it is removed. As it was given:
    /// A detached reader may not reuse the retained binding of an alias that has no property of its
    /// own (an inline alias block), because the binding depends on an input from an enclosing call
    /// (ledger R-1). Such an alias has no name or exposure to report, so the refusal carries the
    /// placeholder name <c>alias</c> and exposure <see cref="PropertyExposure.LocalOnlyConditionalAlgorithm"/>,
    /// which identify no declaration. A conditional family's member can have the same fields; its
    /// refusal has the <see cref="Exposure"/> reason.
    /// </summary>
    UnnamedAliasReuse = 1,

    /// <summary>
    /// NO LONGER GIVEN since the owner decision of 2026-12-12 (option B): no reuse is refused. Kept in the
    /// enum until it is removed. As it was given:
    /// A detached reader may not reuse the retained binding of an alias that is a property of its
    /// declaring scope, because the binding depends on an input from an enclosing call (ledger R-1;
    /// owner decision of 2026-12-07). The refusal carries the alias's actual name and its declared
    /// exposure, <see cref="PropertyExposure.Exported"/> or local-only, with its required parameter
    /// names. That exposure describes the declaration and does not explain the refusal: an exported alias is
    /// refused too. Direct access to a local-only member is no reuse and keeps the
    /// <see cref="Exposure"/> reason.
    /// </summary>
    NamedAliasReuse = 2,
}
