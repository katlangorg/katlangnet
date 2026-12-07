using KatLang.Evaluation;
using KatLang.Optimizations.Sequences;

namespace KatLang;

/// <summary>
/// <b>THE CALLABLE PROJECTION OF A CALL REFERENCE: <c>R.Algorithm</c> (META-S3-1)</b> (authoritative Lean:
/// the <c>"Algorithm"</c> arms of <c>evalDotCallCounted</c>, <c>resolveCalleeAlg</c>'s link arm,
/// <c>NeedPlan.calleeCell</c>, <c>NeedLink</c>, <c>linkValue</c> and <c>projectNeedWrittenAt</c>; rules:
/// <c>docs/design/language-rules/call-by-need.md</c> § Callable projection, CR-13..CR-16).
///
/// <para><b>The callee cell (CR-13).</b> Every invocation plan has at most one canonical callee cell
/// (<see cref="InvocationPlan.CalleeCell"/>): its ROUTE's callee (META-S3-4: the written callee, the
/// argumentless member path, the <c>.Algorithm</c> link, or an extension's lexical fallback) supplied in the
/// plan's captured caller context through the ONE supply-cell constructor (<see cref="SupplyCell"/>) — so a
/// parameter callee transports its existing cell (NEED-01). A name callee gets a cell over that name, with
/// a runtime projection when its resolution may need one. It is established lazily, after the route, and compare-and-set retained once a transport
/// succeeds (a refused transport goes back to its own operation and is never retained); once the route is
/// established, establishing it evaluates, prepares, demands and projects nothing (establishing the route itself
/// may demand a runtime-projection receiver, D-4).</para>
///
/// <para><b>The intrinsic (CR-14).</b> On a structural miss an edge spelled <c>Algorithm</c> reads its
/// receiver exactly as <c>Invoke</c> and <c>Arguments</c> do and requires a call reference of the
/// current run (<see cref="DecodeAlgorithmReceiver"/>). Bare, it is the callee cell's VALUE; with an
/// argument list, a fresh ordinary call of the callee cell's CALLABLE with exactly those arguments; in
/// callee position (<c>(R.Algorithm)(x)</c>) the same fresh call.</para>
///
/// <para><b>The link (CR-15).</b> A SUPPLIED <c>X.Algorithm</c> is one link cell
/// (<see cref="LinkSuspension"/>) whose receiver <c>X</c> is one lazily established receiver cell
/// shared by the link's VALUE and its CALLABLE: each channel demands that receiver's VALUE once,
/// decodes the same reference and delegates to the same callee cell's corresponding channel. The
/// link's CALLABLE is a RUNTIME projection (a node of the run's wait-for graph, S3-0a) resolved
/// asynchronously through the one adapter (<see cref="ResolveAsync{TState,T}"/>, S3-0b).</para>
///
/// <para><b>Qualified inertia (CR-16).</b> Obtaining and projecting <c>R.Algorithm</c> evaluates the
/// receiver and whatever the callee route demands, but never executes the plan's captured invocation,
/// prepares or reads its original argument supply, reads or writes the plan owner's VALUE, or changes
/// the reference.</para>
/// </summary>
public static partial class Evaluator
{
    /// <summary>The description of a captured callee that has no CALLABLE identity (NEED-06 absence).</summary>
    internal const string CapturedCalleeDescription = "captured callee";

    /// <summary><c>x.Algorithm</c> whose receiver VALUE is not a call reference.</summary>
    internal static string AlgorithmRequiresCallReferenceMessage(Result value)
        => $"`Algorithm` requires a call reference, got {DescribeOperand(value)}";

    /// <summary>
    /// The written link of a supplied <c>X.Algorithm</c> (CR-15): the ordinary written-argument
    /// suspension plus the link's ONE receiver cell, established lazily and compare-and-set retained
    /// once a transport succeeds (<see cref="Receiver"/>; Lean: the cell's <c>receiver</c> memo). A
    /// discarded candidate of a racing establishment is an unattached cell nothing ever demands.
    /// </summary>
    internal sealed class LinkSuspension(EvalCtx caller, ValEnv values) : ExpressionSuspension(caller, values)
    {
        private NeedCell? _receiver;
        private NeedCell? _projectedCallee;

        // CACHE-PUB-1: preserve the canonical callee selected by the CALLABLE route. Publication
        // eligibility reads this retained edge without repeating receiver work or demanding VALUE.
        // Lean reads the same edge through NeedPlan.linkedPlanIn? and NeedCell.callee.
        internal NeedCell? ProjectedCallee => Volatile.Read(ref _projectedCallee);

        internal NeedCell RecordProjectedCallee(NeedCell callee)
            => Interlocked.CompareExchange(ref _projectedCallee, callee, null) ?? callee;

        /// <summary>
        /// META-S3-4 (D-3): the link is a planned invocation's <c>.Algorithm</c> callee, whose receiver must keep
        /// the ordinary INVOCATION receiver evaluator (<see cref="EvalAlgorithmReceiver"/>): supplying the
        /// receiver as a new VALUE expression would add a dispatch checkpoint the ordinary invocation does not
        /// charge. A parameter receiver is still that parameter's own cell.
        /// </summary>
        internal bool InvocationReceiver { get; init; }

        /// <summary>
        /// The link's ONE receiver cell (CR-15; Lean <c>NeedLink.receiverCell</c>), established by the first
        /// channel that obtains it and compare-and-set retained. Only a SUCCESSFULLY obtained transport is
        /// published (owner decision of 2026-12-06; Lean records the receiver only after
        /// <c>supplyReceiver</c> succeeds): a REFUSED transport — an UNAVAILABLE parameter receiver
        /// (EXPORTED-DETACHED, <see cref="NeedCell.Refusal"/>) — goes back to this caller alone and is never
        /// installed, so a later establishment on the same link supplies again and transports the
        /// parameter's original cell once it is available. The first published cell wins and is never
        /// replaced; a racing refusal neither occupies the slot nor displaces it.
        /// </summary>
        internal NeedCell Receiver(Expr.DotCall edge)
            => Volatile.Read(ref _receiver) ?? PublishReceiver(NewReceiver(edge));

        /// <summary>
        /// Publishes a successfully obtained receiver transport (first writer wins) and returns the
        /// established cell: <paramref name="candidate"/>, or the cell another channel published first. A
        /// REFUSED candidate (<see cref="NeedCell.Refusal"/>) is returned to its own caller unpublished: it
        /// neither occupies the slot nor displaces a published cell.
        /// </summary>
        internal NeedCell PublishReceiver(NeedCell candidate)
            => candidate.Refusal is not null
                ? candidate
                : Interlocked.CompareExchange(ref _receiver, candidate, null) ?? candidate;

        private NeedCell NewReceiver(Expr.DotCall edge)
        {
            if (InvocationReceiver && edge.Target is not Expr.Param)
            {
                var suspension = new InvocationReceiverSuspension(edge, Caller, Values);
                // A planned invocation's own receiver computation, registered for a run that observes its consumed open
                // selections (ledger R-1, OpenSelectionSite.InvocationReceiver): observation only.
                Caller.Observations?.OpenSelections?.NoteInvocationReceiver(suspension);
                return new NeedCell(edge.Target, suspension, Caller.Budget, runtimeProjection: false, Caller.Budget.CancellationToken);
            }

            var receiver = SupplyCell(edge.Target, Caller, Values, retained: true);
            // A supplied link's own receiver computation, registered for a run that observes its consumed open selections
            // (ledger R-1, OpenSelectionSite.LinkReceiverCallee and OpenSelectionSite.ReceiverHead): observation only.
            if (!InvocationReceiver && edge.Target is not Expr.Param && Caller.Observations?.OpenSelections is { } observer)
                observer.NoteLinkReceiver(receiver);
            return receiver;
        }

        // Test observation only: whether the receiver cell has been established.
        internal bool HasReceiver => Volatile.Read(ref _receiver) is not null;
    }

    /// <summary>
    /// The canonical callee cell of <paramref name="plan"/> (CR-13; route known): the route's callee supplied
    /// in the captured caller context — for the <c>.Algorithm</c> route, the link <c>t.Algorithm</c> itself, a
    /// runtime projection whose receiver keeps the invocation receiver evaluator (D-3). Lean:
    /// <c>NeedPlan.calleeCell</c>.
    /// </summary>
    internal static NeedCell CalleeCellOf(InvocationPlan plan)
        => plan.Route.Kind == PlanRouteKind.AlgorithmIntrinsic
            ? new NeedCell(plan.CalleeExpression, new LinkSuspension(plan.Caller, plan.Values) { InvocationReceiver = true },
                plan.Caller.Budget, runtimeProjection: true, plan.Caller.Budget.CancellationToken)
            : SupplyCell(plan.CalleeExpression, plan.Caller, plan.Values, retained: true);

    /// <summary>
    /// The receiver cell of a planned <c>.Algorithm</c> invocation (META-S3-4, D-3): its first VALUE demand
    /// is the ORDINARY invocation receiver read (<see cref="EvalAlgorithmReceiver"/>) — the same charges,
    /// provenance and failures as evaluating <c>t.Algorithm(args)</c> — retained once for the plan.
    /// </summary>
    internal sealed class InvocationReceiverSuspension(Expr.DotCall edge, EvalCtx caller, ValEnv values)
        : ExpressionSuspension(caller, values)
    {
        internal Expr.DotCall Edge { get; } = edge;
    }

    // Keep the receiver-specific context copies outside the recursive suspended-VALUE frame. One operand, as in the
    // twin, which awaits it once: an observed run only chooses which read to use.
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult> EvalInvocationReceiver(InvocationReceiverSuspension receiver)
    {
        var value = (receiver.Caller.Observations?.OpenSelections is null
            ? EvalAlgorithmReceiver(receiver.Edge, receiver.Caller, receiver.Values)
            : EvalAlgorithmReceiverObserved(receiver));
        return value.IsError ? value.Error : EvalResult<CountedResult>.Ok(new CountedResult(value.Value, value.Value.ValueCount()));
    }

    /// <summary>MIRROR OF <see cref="EvalInvocationReceiver"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalInvocationReceiverAsync(InvocationReceiverSuspension receiver)
    {
        var value = await (receiver.Caller.Observations?.OpenSelections is null
            ? EvalAlgorithmReceiverAsync(receiver.Edge, receiver.Caller, receiver.Values)
            : EvalAlgorithmReceiverObservedAsync(receiver)).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        return value.IsError ? value.Error : EvalResult<CountedResult>.Ok(new CountedResult(value.Value, value.Value.ValueCount()));
    }

    /// <summary>
    /// The receiver read of a planned <c>.Algorithm</c> invocation's receiver cell in a run that observes its consumed
    /// <c>open</c> selections (<see cref="OpenSelectionObservations"/>): THE ONE invocation receiver read
    /// (<see cref="EvalAlgorithmReceiver"/>), unchanged. For a registered receiver
    /// (<see cref="OpenSelectionObservations.NoteInvocationReceiver"/>) the read runs inside a FLOW attribution scope
    /// (<see cref="OpenSelectionObservations.AttributeFlow"/>): a call of a written name has no receiver identity
    /// (<see cref="ResolveDotReceiver"/> looks nothing up), so the read's first consuming step is the callee law of that
    /// call (<see cref="EvalCallCountedExpr"/> → <see cref="ResolveCallee"/> → <see cref="LookupLexicalNoted"/>) in this
    /// very context; a written name is looked up for its identity and again for its value
    /// (<see cref="EvalDotStringReceiverAlgOutput"/>), both in this context; a dotted call is read through its memberless
    /// dot carrier (<see cref="ResolveDotCallAlgorithm"/>), whose row looks the call's head up one push below. Those
    /// consumptions are attributed to the receiver (<see cref="OpenSelectionSite.InvocationReceiver"/>,
    /// ledger R-1; the site the host-parent differential compares with the Lean receiver cell's
    /// <c>EvalBody.invocationReceiverValue</c>). The flow scope is keyed by the context, not the thread, because the
    /// async twin may resume elsewhere before the lookup. Observation only, and never inlined.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<Result> EvalAlgorithmReceiverObserved(InvocationReceiverSuspension receiver)
    {
        using var attribution = AttributeInvocationReceiver(receiver);
        return EvalAlgorithmReceiver(receiver.Edge, receiver.Caller, receiver.Values);
    }

    /// <summary>MIRROR OF <see cref="EvalAlgorithmReceiverObserved"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<Result>> EvalAlgorithmReceiverObservedAsync(InvocationReceiverSuspension receiver)
    {
        using var attribution = AttributeInvocationReceiver(receiver);
        return await EvalAlgorithmReceiverAsync(receiver.Edge, receiver.Caller, receiver.Values).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
    }

    // The flow attribution of a registered planned invocation's receiver (OpenSelectionObservations.InvocationReceiverHead: a call of a
    // written name, a written name, whose identity and value read both consume, or a dotted call from a written head, whose head is
    // looked up inside its dot carrier, one push below the receiver's context), or null.
    private static OpenSelectionObservations.AttributionScope? AttributeInvocationReceiver(InvocationReceiverSuspension receiver)
    {
        var observations = receiver.Caller.Observations!;
        var observer = observations.OpenSelections!;
        if (OpenSelectionObservations.InvocationReceiverHead(receiver.Edge.Target) is not var (name, lookups, throughCarrier)
            || observer.InvocationReceiverOrdinal(receiver) is not { } ordinal)
            return null;
        return observer.AttributeFlow(new OpenSelectionObservations.AttributedLookup(
            OpenSelectionSite.InvocationReceiver, observations.OpenProviderLevelCount, observations.OpenLevelReuseCount, ordinal),
            name, receiver.Caller.CallStack, lookups, throughCarrier);
    }

    /// <summary>
    /// Whether a supplied argumentless dot edge's CALLABLE may be a RUNTIME projection — one that can
    /// demand a VALUE or project another cell (NEED-06): an edge spelled <c>Algorithm</c> whose
    /// intrinsic route is not statically excluded, and a parameter-rooted path in a run that already
    /// has runtime projections. A statically selected member keeps the ordinary identity-only route;
    /// this reads the front end's existing structural verdict, never resolves or projects a receiver.
    /// A path
    /// whose head parameter's cell is a runtime projection can only be formed after that cell, whose
    /// construction marked the run, so every other path stays identity-only and allocation-free.
    /// </summary>
    private static bool IsRuntimeProjectionSource(Expr.DotCall edge, EvaluationBudget budget)
        => (edge.UsesDotAlgorithmIntrinsic() && edge.EffectiveMissSelection() != LexicalFallbackSelection.Never)
            || (budget.HasRuntimeProjections && HasParameterHead(edge));

    private static bool HasParameterHead(Expr.DotCall edge)
    {
        Expr head = edge.Target;
        while (head is Expr.DotCall { Args: null } inner) head = inner.Target;
        return head is Expr.Param;
    }

    /// <summary>
    /// Decodes the receiver VALUE of <c>.Algorithm</c> into its invocation plan: a call reference of
    /// THIS run (the one ownership helper), never an argument view (CR-14). Lean: <c>decodeCallRef</c>.
    /// </summary>
    internal static EvalResult<InvocationPlan> DecodeAlgorithmReceiver(Result value, EvalCtx ctx)
    {
        if (value is not Result.CallReference { IsArgumentView: false } reference)
            return new EvalError.TypeMismatch(AlgorithmRequiresCallReferenceMessage(value));
        if (CheckCallReferenceOwnership(reference, ctx) is { } rejected)
            return rejected;
        return EvalResult<InvocationPlan>.Ok(reference.Plan);
    }

    /// <summary>
    /// The route fact of an argumentless edge spelled <c>Algorithm</c>, decided member-first exactly as
    /// <see cref="EvalDotCallCounted"/> decides it: <c>true</c> on a structural miss (a value receiver
    /// included) — the intrinsic — and <c>false</c> when the receiver declares <c>Algorithm</c> (a member,
    /// or a branch-only member whose error the ordinary route reports). Identity navigation only; a
    /// receiver navigation failure is the route's error. An alias step's route decision navigates the
    /// receiver on its chase's own stack, within the chase's STRUCTURE context — a structure chase's own
    /// steps, empty for an invocation or VALUE chase (<see cref="AliasChaseMachine.NavigateRoute"/>; Lean
    /// <c>aliasRouteIsIntrinsicWith</c>, <c>aliasStructureContext</c>) — and decides through the same
    /// <see cref="IsAlgorithmIntrinsicEdge"/>. Lean: <c>algorithmIntrinsicRoute</c>.
    /// </summary>
    private static EvalResult<bool> IsAlgorithmIntrinsicRoute(Expr.DotCall edge, EvalCtx ctx)
    {
        ctx.Budget.NoteAliasChaseVisit();
        var receiver = ResolveDotReceiver(edge.Target, ctx, out _);
        if (receiver.IsError && !IsAbsentIdentity(receiver.Error))
            return receiver.Error;
        return EvalResult<bool>.Ok(IsAlgorithmIntrinsicEdge(edge, receiver.IsError ? null : receiver.Value, ctx));
    }

    // The ONE dot-edge decision (META-S3-4) of an edge spelled `Algorithm` over its navigated receiver (null
    // = a value receiver): the intrinsic exactly on its miss; a declared member, an inaccessible member or a
    // branch-only member is the ordinary callee, whose own route reports it. A CLASSIFICATION, not a
    // consumption (ledger R-1, owner decision 2026-12-04): the same lookup, access check and route selection
    // decide, and an admitted member is NOT recorded on the retained cell whose computation asks — the
    // ordinary route that consumes it records the access (`ResolveDotReceiver`, the alias chase's static
    // step). Lean: `algorithmIntrinsicRoute` / `aliasRouteIsIntrinsicWith` drop `selectDotEdge`'s evidence.
    private static bool IsAlgorithmIntrinsicEdge(Expr.DotCall edge, Algorithm? receiver, EvalCtx ctx)
        => SelectDotEdge(edge, receiver, ctx, out var route, out _, noteAdmission: false) is null
            && route == DotEdgeRoute.AlgorithmIntrinsic;

    // A bare VALUE read of the callee cell, after which the run's continuation is observed again (a cell
    // demand never absorbs a terminal run, as for an argument-view selection).
    private static EvalResult<CountedResult> CalleeValue(EvalResult<CountedResult> value, EvalCtx ctx)
        => value.IsError ? value : ctx.Budget.CheckContinuation() is { } terminal ? terminal : ReCountValueBoundary(value);

    // The CALLABLE of a decoded callee cell, or the captured callee's absence report.
    private static EvalResult<Algorithm> RequireCapturedCallee(EvalResult<Algorithm?> projected, SourceSpan? span)
        => projected.IsError ? projected.Error
            : projected.Value is { } algorithm ? EvalResult<Algorithm>.Ok(algorithm)
            : new EvalError.NotAnAlgorithm(CapturedCalleeDescription) { Span = span };

    // ── The intrinsic on the dot route (direct VALUE and fresh call) ────────────────────────────────────

    /// <summary>
    /// <c>R.Algorithm</c> / <c>R.Algorithm(args)</c> on a structural miss of an algorithm receiver: the
    /// receiver (<see cref="EvalDotReferenceIntrinsicReceiver"/>), then the plan's callee cell — bare,
    /// its VALUE (CR-14 b); with a written list, a fresh call of its CALLABLE (CR-14 c). Out of line so the
    /// recursive dot frame keeps its size. Lean: the <c>"Algorithm"</c> arm of <c>evalDotCallCounted</c>.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult> EvalDotAlgorithmIntrinsicCounted(
        Expr.DotCall dotCall, Algorithm targetAlg, bool receiverIsStructuralMember, EvalCtx ctx, ValEnv valEnv)
    {
        var receiver = EvalDotReferenceIntrinsicReceiver(dotCall, targetAlg, receiverIsStructuralMember, ctx, valEnv);
        return receiver.IsError ? receiver.Error : ApplyAlgorithmIntrinsic(dotCall, dotCall.Args, receiver.Value, ctx, valEnv);
    }

    /// <summary>
    /// <c>x.Algorithm</c> / <c>x.Algorithm(args)</c> whose receiver declares no member (a value receiver, a
    /// call result): the receiver's ordinary value, then <see cref="ApplyAlgorithmIntrinsic"/>. Lean: the
    /// <c>"Algorithm"</c> arm of the value-receiver branch of <c>evalDotCallCounted</c>.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult> EvalDotAlgorithmValueReceiverCounted(Expr.DotCall dotCall, EvalCtx ctx, ValEnv valEnv)
    {
        var receiver = NestMissingOutput(Eval(dotCall.Target, ctx, valEnv));
        return receiver.IsError ? receiver.Error : ApplyAlgorithmIntrinsic(dotCall, dotCall.Args, receiver.Value, ctx, valEnv);
    }

    /// <summary>
    /// The intrinsic over its receiver's VALUE: decode, then the plan's callee cell — its VALUE when
    /// <paramref name="args"/> is <c>null</c>, otherwise the fresh ordinary call of its CALLABLE with
    /// exactly <paramref name="args"/> (named by the plan's written callee for dispatch diagnostics).
    /// Lean: <c>algorithmOfValue</c>.
    /// </summary>
    private static EvalResult<CountedResult> ApplyAlgorithmIntrinsic(
        Expr.DotCall edge, OutputBundle? args, Result receiver, EvalCtx ctx, ValEnv valEnv)
    {
        var plan = DecodeAlgorithmReceiver(receiver, ctx);
        if (plan.IsError) return plan.Error;
        var calleeCell = PlanCalleeCell(plan.Value);
        if (calleeCell.IsError) return calleeCell.Error;
        var callee = calleeCell.Value;
        if (args is null)
            return CalleeValue(callee.Demand(), ctx);
        var callable = RequireCapturedCallee(callee.ProjectCallable(), edge.Span);
        if (callable.IsError) return callable.Error;
        // CACHE-PUB-1: the fresh call's origin is the captured plan's canonical callee cell.
        if (MayFormZeroSupply(args) && TakesOriginDispatch(callable.Value))
            return EvalOriginCallCounted(CalleeOrigin.Cell(callee), callable.Value, args, ctx, valEnv, PlanCalleeName(plan.Value));
        return EvalResolvedCallCounted(callable.Value, args, ctx, valEnv, PlanCalleeName(plan.Value));
    }

    /// <summary>MIRROR OF <see cref="EvalDotAlgorithmIntrinsicCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalDotAlgorithmIntrinsicCountedAsync(
        Expr.DotCall dotCall, Algorithm targetAlg, bool receiverIsStructuralMember, EvalCtx ctx, ValEnv valEnv)
    {
        var receiver = await EvalDotReferenceIntrinsicReceiverAsync(dotCall, targetAlg, receiverIsStructuralMember, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        return receiver.IsError ? receiver.Error : await ApplyAlgorithmIntrinsicAsync(dotCall, dotCall.Args, receiver.Value, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
    }

    /// <summary>MIRROR OF <see cref="EvalDotAlgorithmValueReceiverCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalDotAlgorithmValueReceiverCountedAsync(Expr.DotCall dotCall, EvalCtx ctx, ValEnv valEnv)
    {
        // The synchronous twin evaluates the value-only target with plain Eval; the counted twin's value
        // projection is the same value.
        var receiver = NestMissingOutput(await EvalCountedAsync(dotCall.Target, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
        return receiver.IsError ? receiver.Error : await ApplyAlgorithmIntrinsicAsync(dotCall, dotCall.Args, receiver.Value.Value, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
    }

    /// <summary>MIRROR OF <see cref="ApplyAlgorithmIntrinsic"/> — keep in lock-step. The callee's CALLABLE is
    /// obtained through the async resolution adapter (S3-0b), which awaits a runtime projection.</summary>
    private static async ValueTask<EvalResult<CountedResult>> ApplyAlgorithmIntrinsicAsync(
        Expr.DotCall edge, OutputBundle? args, Result receiver, EvalCtx ctx, ValEnv valEnv)
    {
        var plan = DecodeAlgorithmReceiver(receiver, ctx);
        if (plan.IsError) return plan.Error;
        var calleeCell = await PlanCalleeCellAsync(plan.Value).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (calleeCell.IsError) return calleeCell.Error;
        var callee = calleeCell.Value;
        if (args is null)
            return CalleeValue(await callee.DemandAsync().ConfigureAwait(FoldTrampoline.CaptureFoldContext), ctx);
        var callable = RequireCapturedCallee(await ProjectCellCallableAsync(callee, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext), edge.Span);
        if (callable.IsError) return callable.Error;
        if (MayFormZeroSupply(args) && TakesOriginDispatch(callable.Value))
            return await EvalOriginCallCountedAsync(CalleeOrigin.Cell(callee), callable.Value, args, ctx, valEnv, PlanCalleeName(plan.Value)).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        return await EvalResolvedCallCountedAsync(callable.Value, args, ctx, valEnv, PlanCalleeName(plan.Value)).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
    }

    /// <summary>A cell's CALLABLE in the async engine: the one projection through the async resolution adapter.</summary>
    private static ValueTask<EvalResult<Algorithm?>> ProjectCellCallableAsync(NeedCell cell, EvalCtx ctx)
        => ResolveAsync(ctx, cell, static cell => cell.ProjectCallable());

    // ── The intrinsic in callee position: `(R.Algorithm)(args)` ─────────────────────────────────────────

    /// <summary>Whether a call's callee is an argumentless edge spelled <c>Algorithm</c>.</summary>
    private static bool IsAlgorithmEdgeCallee(Expr callee)
        => callee is Expr.DotCall { Args: null } edge && edge.UsesDotAlgorithmIntrinsic();

    /// <summary>
    /// A call whose callee is an argumentless edge spelled <c>Algorithm</c> (CR-14 a, c): grouping never
    /// changes identity, so on a structural miss <c>(R.Algorithm)(args)</c> is exactly the fresh call
    /// <c>R.Algorithm(args)</c> — the receiver read, decoded and the callee cell's CALLABLE called with
    /// exactly <c>args</c> — under the call's own frame, the receiver, decode and projection failures
    /// being the callee's resolution failure. A declared member <c>Algorithm</c> is the ordinary callee
    /// (DOT-09). Lean: the link arm of <c>resolveCalleeAlg</c>.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult> EvalAlgorithmCalleeCallCounted(
        Expr.DotCall edge, OutputBundle args, EvalCtx ctx, ValEnv valEnv)
    {
        var diagnosticName = CallDiagnosticName.FromExpression(edge);
        var route = IsAlgorithmIntrinsicRoute(edge, ctx);
        if (route.IsError)
            return CalleeResolutionFailure(diagnosticName, ctx, route.Error);
        if (!route.Value)
            return EvalDeclaredAlgorithmMemberCallCounted(edge, args, diagnosticName, ctx, valEnv);

        var receiver = EvalAlgorithmReceiver(edge, ctx, valEnv);
        if (receiver.IsError)
            return CalleeResolutionFailure(diagnosticName, ctx, receiver.Error);
        var plan = DecodeAlgorithmReceiver(receiver.Value, ctx);
        if (plan.IsError)
            return CalleeResolutionFailure(diagnosticName, ctx, plan.Error with { Span = plan.Error.Span ?? edge.Span });
        var calleeCell = PlanCalleeCell(plan.Value);
        if (calleeCell.IsError)
            return CalleeResolutionFailure(diagnosticName, ctx, calleeCell.Error);
        var callable = RequireCapturedCallee(calleeCell.Value.ProjectCallable(), edge.Span);
        if (callable.IsError)
            return CalleeResolutionFailure(diagnosticName, ctx, callable.Error);
        // CACHE-PUB-1: the fresh call's origin is the captured plan's canonical callee cell.
        if (MayFormZeroSupply(args) && TakesOriginDispatch(callable.Value))
            return WithCallCtx(diagnosticName, ctx,
                EvalOriginCallCounted(CalleeOrigin.Cell(calleeCell.Value), callable.Value, args, ctx, valEnv, PlanCalleeName(plan.Value)));
        return WithCallCtx(diagnosticName, ctx,
            EvalResolvedCallCounted(callable.Value, args, ctx, valEnv, PlanCalleeName(plan.Value)));
    }

    /// <summary>MIRROR OF <see cref="EvalAlgorithmCalleeCallCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalAlgorithmCalleeCallCountedAsync(
        Expr.DotCall edge, OutputBundle args, EvalCtx ctx, ValEnv valEnv)
    {
        var diagnosticName = CallDiagnosticName.FromExpression(edge);
        var route = await ResolveAsync(ctx, (edge, ctx), static state => IsAlgorithmIntrinsicRoute(state.edge, state.ctx)).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (route.IsError)
            return CalleeResolutionFailure(diagnosticName, ctx, route.Error);
        if (!route.Value)
        {
            // MIRROR OF the synchronous member arm (the async strategy pins fusion off).
            var member = await ResolveCalleeAsync(edge, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            if (member.IsError)
                return CalleeResolutionFailure(diagnosticName, ctx, member.Error);
            if (MayFormZeroSupply(args) && TakesOriginDispatch(member.Value))
                return WithCallCtx(diagnosticName, ctx,
                    await EvalOriginCallCountedAsync(CalleeOrigin.Written(edge), member.Value, args, ctx, valEnv, diagnosticName).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
            return WithCallCtx(diagnosticName, ctx,
                await EvalResolvedCallCountedAsync(member.Value, args, ctx, valEnv, diagnosticName).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
        }

        var receiver = await EvalAlgorithmReceiverAsync(edge, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (receiver.IsError)
            return CalleeResolutionFailure(diagnosticName, ctx, receiver.Error);
        var plan = DecodeAlgorithmReceiver(receiver.Value, ctx);
        if (plan.IsError)
            return CalleeResolutionFailure(diagnosticName, ctx, plan.Error with { Span = plan.Error.Span ?? edge.Span });
        var calleeCell = await PlanCalleeCellAsync(plan.Value).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (calleeCell.IsError)
            return CalleeResolutionFailure(diagnosticName, ctx, calleeCell.Error);
        var callable = RequireCapturedCallee(await ProjectCellCallableAsync(calleeCell.Value, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext), edge.Span);
        if (callable.IsError)
            return CalleeResolutionFailure(diagnosticName, ctx, callable.Error);
        if (MayFormZeroSupply(args) && TakesOriginDispatch(callable.Value))
            return WithCallCtx(diagnosticName, ctx,
                await EvalOriginCallCountedAsync(CalleeOrigin.Cell(calleeCell.Value), callable.Value, args, ctx, valEnv, PlanCalleeName(plan.Value)).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
        return WithCallCtx(diagnosticName, ctx,
            await EvalResolvedCallCountedAsync(callable.Value, args, ctx, valEnv, PlanCalleeName(plan.Value)).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
    }

    /// <summary>
    /// A callee <c>X.Algorithm</c> whose receiver declares a member <c>Algorithm</c>: the ordinary callee
    /// of <see cref="EvalCallCountedExpr"/> (DOT-09's one callee law, the sequence-pipeline hook and the
    /// resolved dispatch under the call frame).
    /// </summary>
    private static EvalResult<CountedResult> EvalDeclaredAlgorithmMemberCallCounted(
        Expr.DotCall edge, OutputBundle args, CallDiagnosticName diagnosticName, EvalCtx ctx, ValEnv valEnv)
    {
        var calleeR = ResolveCallee(edge, ctx);
        if (calleeR.IsError)
            return CalleeResolutionFailure(diagnosticName, ctx, calleeR.Error);
        if (TryEvaluateSequencePipeline(
            SequencePipelineInvocation.PlainCall(edge, args, calleeR.Value), ctx, valEnv, out var sequencePipelineR))
            return WithCallCtx(diagnosticName, ctx, sequencePipelineR);
        if (MayFormZeroSupply(args) && TakesOriginDispatch(calleeR.Value))
            return EvalWrittenCalleeCallCounted(edge, calleeR.Value, args, ctx, valEnv, diagnosticName);
        return WithCallCtx(diagnosticName, ctx, EvalResolvedCallCounted(calleeR.Value, args, ctx, valEnv, diagnosticName));
    }

    /// <summary>
    /// The receiver VALUE of an intrinsic <c>.Algorithm</c> callee, read exactly as the dot route reads
    /// it (<see cref="EvalDotReferenceIntrinsicReceiver"/> for an algorithm receiver, the ordinary value
    /// otherwise).
    /// </summary>
    private static EvalResult<Result> EvalAlgorithmReceiver(Expr.DotCall edge, EvalCtx ctx, ValEnv valEnv)
    {
        var target = ResolveDotReceiver(edge.Target, ctx, out var structural);
        return target.IsError
            ? IsAbsentIdentity(target.Error) ? NestMissingOutput(Eval(edge.Target, ctx, valEnv)) : target.Error
            : EvalDotReferenceIntrinsicReceiver(edge, target.Value, structural, ctx, valEnv);
    }

    /// <summary>MIRROR OF <see cref="EvalAlgorithmReceiver"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<Result>> EvalAlgorithmReceiverAsync(Expr.DotCall edge, EvalCtx ctx, ValEnv valEnv)
    {
        var target = await ResolveDotReceiverAsync(edge.Target, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        EvalResult<Result> receiver;
        if (target.IsError)
        {
            if (IsAbsentIdentity(target.Error))
            {
                var counted = NestMissingOutput(await EvalCountedAsync(edge.Target, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
                receiver = counted.IsError ? counted.Error : EvalResult<Result>.Ok(counted.Value.Value);
            }
            else receiver = target.Error;
        }
        else receiver = await EvalDotReferenceIntrinsicReceiverAsync(edge, target.Value.Receiver, target.Value.IsStructuralMember, ctx, valEnv).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        return receiver;
    }

    // ── The supplied link: VALUE and CALLABLE over one receiver cell ────────────────────────────────────

    /// <summary>
    /// The VALUE of a supplied <c>X.Algorithm</c> link on the intrinsic route (CR-15, CR-14 b): its ONE
    /// receiver cell's VALUE, decoded, then the callee cell's VALUE — the very receiver demand the link's
    /// CALLABLE uses; <c>null</c> when the edge selects a declared member (the ordinary evaluation runs).
    /// The callee's VALUE outcome is passed through as the callee cell reports it, so a consumer's slot
    /// diagnostics read it exactly as if the captured callee were written there. Lean: <c>linkValue</c>.
    /// </summary>
    internal static EvalResult<CountedResult>? TryEvalLinkValue(Expr.DotCall edge, LinkSuspension link)
    {
        var route = IsAlgorithmIntrinsicRoute(edge, link.Caller);
        if (route.IsOk && !route.Value) return null;
        return route.IsError ? route.Error : LinkedCalleeValue(edge, link);
    }

    private static EvalResult<CountedResult> LinkedCalleeValue(Expr.DotCall edge, LinkSuspension link)
    {
        var receiver = link.Receiver(edge).Demand();
        if (receiver.IsError) return receiver.Error;
        var plan = DecodeAlgorithmReceiver(receiver.Value.Value, link.Caller);
        if (plan.IsError) return plan.Error;
        var calleeCell = PlanCalleeCell(plan.Value);
        return calleeCell.IsError ? calleeCell.Error : CalleeValue(calleeCell.Value.Demand(), link.Caller);
    }

    /// <summary>MIRROR OF <see cref="TryEvalLinkValue"/> — keep in lock-step.</summary>
    internal static async ValueTask<EvalResult<CountedResult>?> TryEvalLinkValueAsync(Expr.DotCall edge, LinkSuspension link)
    {
        var route = await ResolveAsync(link.Caller, (edge, link.Caller), static state => IsAlgorithmIntrinsicRoute(state.edge, state.Caller)).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (route.IsOk && !route.Value) return null;
        if (route.IsError) return route.Error;
        var receiver = await link.Receiver(edge).DemandAsync().ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (receiver.IsError) return receiver.Error;
        var plan = DecodeAlgorithmReceiver(receiver.Value.Value, link.Caller);
        if (plan.IsError) return plan.Error;
        var calleeCell = await PlanCalleeCellAsync(plan.Value).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        return calleeCell.IsError ? calleeCell.Error : CalleeValue(await calleeCell.Value.DemandAsync().ConfigureAwait(FoldTrampoline.CaptureFoldContext), link.Caller);
    }

    /// <summary>
    /// The CALLABLE of a supplied <c>X.Algorithm</c> link (CR-15, CR-14 a): on the intrinsic route, its ONE
    /// receiver cell's VALUE, decoded, then the callee cell's CALLABLE — never the link's own VALUE and
    /// never the callee cell's VALUE; on a declared member, the ordinary structural projection. Runs as
    /// the link cell's runtime projection, whose completion publishes the outcome. Lean: the link arm of
    /// <c>projectNeedWrittenAt</c>.
    /// </summary>
    private static EvalResult<Algorithm?> ProjectLinkCallable(Expr.DotCall edge, LinkSuspension link)
    {
        var route = IsAlgorithmIntrinsicRoute(edge, link.Caller);
        if (route.IsError) return route.Error;
        if (!route.Value) return ProjectDotPathCallable(edge, link.Caller);
        var receiver = link.Receiver(edge).Demand();
        if (receiver.IsError) return receiver.Error;
        var plan = DecodeAlgorithmReceiver(receiver.Value.Value, link.Caller);
        if (plan.IsError) return plan.Error;
        var calleeCell = PlanCalleeCell(plan.Value);
        return calleeCell.IsError ? calleeCell.Error : link.RecordProjectedCallee(calleeCell.Value).ProjectCallable();
    }

    /// <summary>
    /// The asynchronous CALLABLE computation of a written argument's runtime projection: the ONE
    /// synchronous projection (<see cref="ProjectSuspendedCallable"/>) through the async resolution
    /// adapter, which performs every VALUE and runtime CALLABLE step it needs in its own order and
    /// replays each outcome where the projection reads it (S3-0b). Every cell it reaches is retry-stable:
    /// the link's receiver and the plan's callee cell are compare-and-set retained once obtained, and a
    /// refused transport, which neither retains, is a completed refusal that never reports a pending step.
    /// </summary>
    internal static ValueTask<EvalResult<Algorithm?>> ProjectSuspendedCallableAsync(NeedCell cell, Expr expression, ExpressionSuspension suspension)
        => ResolveAsync(suspension.Caller, (cell, expression, suspension), static state => ProjectSuspendedCallable(state.cell, state.expression, state.suspension));
}
