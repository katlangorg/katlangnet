using System.Runtime.ExceptionServices;
using KatLang.Evaluation;

namespace KatLang;

/// <summary>
/// <b>INVOCATION PLANS AND CALL REFERENCES: one supplied call, one plan, shared by VALUE and META</b>
/// (authoritative Lean: the <c>NeedPlan</c> section of <c>lean/KatLang.lean</c>; laws in
/// <c>lean/KatLangArityLaws/InvocationPlan.lean</c>, <c>CallReference.lean</c> and <c>ArgumentView.lean</c>;
/// rules: <c>docs/design/language-rules/call-by-need.md</c> § Call references, § Argument views). Plan
/// retention and execution run only in a run that RETAINS invocation plans (<see cref="EvaluationBudget.RetainsInvocationPlans"/>):
/// a run whose admitted program may perform META capture (the J7 program gate,
/// <see cref="AstStructuralPreflight.MayCaptureCalls"/>), or a test-seam run
/// (<see cref="InvocationPlanTestSeam"/>). Every other run uses ordinary expression cells. A retaining run whose
/// gate fired only through the builtin loops retains PER SITE (<see cref="EvaluationBudget.UsesPerSiteInvocationPlans"/>):
/// only a supplied call its resolved callee can pass on to a loop step is a plan, every other supplied call keeps
/// the ordinary cell (<see cref="IsUnobservedSupplySlot"/>). The reference boundary checks in this file remain
/// active in every run.
///
/// <para><b>Representation.</b> Every written argument's cell keeps its suspension as data
/// (<see cref="ExpressionSuspension"/>: the caller context and value environment; the written expression is
/// the cell's <see cref="NeedCell.Source"/>). A call-shaped supplied cell (<see cref="IsPlannableCall"/>) IS
/// its plan, exactly as a Lean need address is: its suspension is an <see cref="InvocationPlan"/>, which adds
/// ONE supply slot holding the plan's preparation state (Lean <c>NeedCell.plan : NeedPlanSupply</c>) and ONE
/// observation slot: the established route of a written form whose route is not its source alone (META-S3-4,
/// <see cref="PlanRouteOf"/>, which publishes only a successful classification; Lean <c>NeedCell.route</c>),
/// moved together with the reference and the
/// canonical callee cell into an out-of-line holder only when an observation (META, <c>Invoke()</c>,
/// <c>.Algorithm</c>, a loop, an <c>.Algorithm</c>-route execution) needs either. The supply slot
/// holds the very supply object the dispatch consumes (the formed cell list, or a builtin's argument array),
/// so retaining the supply after VALUE allocates nothing beyond the ordinary call. On the VALUE path there is
/// no flight, reference or supply-holder object: a waiter's completion source is allocated only when a second party
/// finds a preparation in progress, and the plan's <see cref="Result.CallReference"/> only on META.</para>
///
/// <para><b>Operations.</b> The cell's ordinary VALUE (<see cref="NeedCell.Demand"/>) runs
/// <see cref="EvalPlannedCallCounted"/>. META (<see cref="ReifyMeta"/>, reached by a <c>meta</c> parameter
/// through the binder's <see cref="ReferenceAdapterCell"/>) runs nothing and yields the plan's one
/// <see cref="Result.CallReference"/>. <c>R.Invoke()</c> (<see cref="InvokeCallReferenceValue"/>) executes the
/// target afresh over the SAME prepared cells. <c>R.Arguments</c> (<see cref="ArgumentsOfCallReferenceValue"/>)
/// is the reference's argument view; its operations read the plan's one supply
/// (<see cref="PrepareArgumentView"/>) without resolving the target. Forwarding is unchanged:
/// <see cref="SupplyCell"/> transports a bound parameter's existing cell, so the plan travels with that cell,
/// and a view spread (<see cref="FormSpreadSupplySlot"/>) transports the plan's original cells. Every
/// operation that decodes a reference passes <see cref="CheckCallReferenceOwnership"/>.</para>
///
/// <para><b>Why a separate dispatch.</b> A plan execution is the ordinary call's phases over a supply that
/// must SURVIVE the execution (sticky, shared by VALUE, every <c>Invoke()</c> and every view), whereas the
/// ordinary call forms a fresh supply per evaluation and may fuse it away. Phase order on every execution is
/// the ordinary call's: the call node's dispatch checkpoint, then callee resolution in the caller's context
/// (<see cref="ResolveCallee"/>), then alias normalization, then the invocation charge where the ordinary
/// dispatcher charges it, then the plan's supply (formed once, by <see cref="FormNeedSupply"/>), then the
/// cardinality gate, the binder and the body — the SAME helpers the ordinary call uses
/// (<see cref="EvalNeedUserSupplyCounted"/> / <see cref="EvalNeedFamilySupplyCounted"/> /
/// <see cref="ApplyBuiltinCountedResolved"/>). Fail-closed differences from the generic call are listed on
/// <see cref="DispatchPlannedCounted"/>.</para>
/// </summary>
public static partial class Evaluator
{
    /// <summary>The structured META refusal: the observed cell is not a supplied call computation.</summary>
    internal const string MetaRefusalDescription = "meta: not a supplied call computation";

    /// <summary>
    /// The structured refusal of a route-dependent reference operation over a captured invocation whose
    /// route is a non-callable intrinsic (META-S3-4, D-1A): <c>5.string()</c>, <c>R.Invoke()</c>,
    /// <c>R.Arguments(…)</c>. Lean: <c>NeedPlan.invocationRefusal</c>.
    /// </summary>
    internal const string InvocationRefusalDescription = "meta: not a callable invocation";

    /// <summary>
    /// THE INVOCATION DOMAIN (META-S3-4, CR-2, D-2A; Lean: <c>NeedPlan.callShape?</c>): a WRITTEN invocation —
    /// a call whose callee is a lexical name, a parameter or an argumentless dot path (every call the parser
    /// produces, <c>(t.Algorithm)(args)</c> included), or an argument-bearing dot edge <c>t.N(args)</c> (an
    /// explicitly empty list included). The decision is syntactic, total and evaluation-free: it never asks
    /// what the written form invokes (the plan's route, <see cref="PlanRouteOf"/>, decides that later).
    /// Argumentless dot edges (<c>5.Inc</c>, <c>Box.G</c>), names, values, computed and host-built callees
    /// keep the ordinary cell, and META refuses them.
    /// </summary>
    private static bool IsPlannableCall(Expr expression)
        => expression is Expr.Call { Function: Expr.Resolve or Expr.Param or Expr.DotCall { Args: null } }
            or Expr.DotCall { Args: not null };

    // ── META-S3-4: the plan's ROUTE (what a written invocation form invokes) ─────────────────────────────

    /// <summary>
    /// What a plan's written invocation form invokes (META-S3-4; Lean: <c>PlanRoute</c>):
    /// <list type="bullet">
    /// <item><see cref="Call"/> — a written call <c>f(args)</c> (its callee resolved by the one callee law on
    /// every execution), a call through a declared member spelled <c>Algorithm</c> included;</item>
    /// <item><see cref="Member"/> — <c>t.N(args)</c> selecting a declared member: callee the argumentless path
    /// <c>t.N</c> (DOT-09), supply <c>args</c>;</item>
    /// <item><see cref="AlgorithmIntrinsic"/> — <c>t.Algorithm(args)</c> or <c>(t.Algorithm)(args)</c> on a
    /// structural miss: callee the link <c>t.Algorithm</c> (CR-15), whose ONE receiver cell the plan's VALUE,
    /// every <c>Invoke()</c>, <c>.Algorithm</c> and a loop share (D-3), supply <c>args</c>;</item>
    /// <item><see cref="Extension"/> — <c>t.F(args)</c> on any other structural miss: the extension call
    /// <c>F(t, args)</c> (DOT-03, D-5), callee the lexical fallback, supply <c>t, args</c>;</item>
    /// <item><see cref="Intrinsic"/> — <c>t.string(…)</c>, <c>t.Invoke(…)</c>, <c>t.Arguments(…)</c> on a structural
    /// miss: no callable invocation (D-1A) — VALUE is the ordinary dot evaluation, every route-dependent
    /// reference operation the refusal <see cref="InvocationRefusalDescription"/>.</item>
    /// </list>
    /// </summary>
    internal enum PlanRouteKind : byte { Call, Member, AlgorithmIntrinsic, Extension, Intrinsic }

    /// <summary>
    /// A plan's established route (<see cref="InvocationPlan.RouteState"/>). The four routes that carry no data
    /// are shared singletons, so a call-form plan, a member route and an intrinsic or <c>.Algorithm</c> dot plan
    /// allocate no route object; only an extension route (its receiver-first bundle) allocates one. A member route
    /// keeps no member: every execution selects it again under the access state of that execution
    /// (<see cref="ResolvePlannedMember"/>; ledger R-1, the held member call).
    /// </summary>
    internal sealed class PlanRoute
    {
        internal static readonly PlanRoute Call = new(PlanRouteKind.Call);
        internal static readonly PlanRoute Member = new(PlanRouteKind.Member);
        internal static readonly PlanRoute AlgorithmIntrinsic = new(PlanRouteKind.AlgorithmIntrinsic);
        internal static readonly PlanRoute Intrinsic = new(PlanRouteKind.Intrinsic);

        internal PlanRoute(PlanRouteKind kind) => Kind = kind;

        internal PlanRouteKind Kind { get; }

        /// <summary>Extension route: the effective bundle <c>t, args</c> (<see cref="BuildLexicalReceiverCallArgs"/>).</summary>
        internal OutputBundle? ExtensionArgs { get; init; }
    }

    /// <summary>
    /// The plan's route (Lean: <c>NeedPlan.routeOf</c>), classified by a route-dependent operation —
    /// VALUE, <c>Invoke()</c>, reading the argument supply, obtaining an unrecorded callee — while none is
    /// established. Only a SUCCESSFUL classification is published (compare-and-set: the first published
    /// route wins, a nested or concurrent success included, and is never replaced). A classification
    /// failure publishes nothing: it is returned to this attempt's caller exactly as computed, with the
    /// context that attempt gained, and a later route-dependent operation classifies again while the route
    /// is unset (Lean <c>routeOf_fresh</c>). A name or parameter call — and a call through any argumentless
    /// path other than an <c>X.Algorithm</c> edge — has the call route by its source: nothing is classified
    /// or allocated. Classification is identity-only (<see cref="ComputePlanRoute"/>: the ordinary receiver
    /// resolution and the ONE dot-edge decision <see cref="SelectDotEdge"/>); through a runtime-projection
    /// receiver it performs that projection's existing single-flight receiver demand (D-4), whose completed
    /// outcome stays memoized in its own cell. A success computed under a non-initiating observation
    /// reporting a pending step is not published either (the observation replays it).
    /// </summary>
    internal static EvalResult<PlanRoute> PlanRouteOf(InvocationPlan plan)
    {
        if (!plan.NeedsRoute) return EvalResult<PlanRoute>.Ok(PlanRoute.Call);
        if (plan.RouteState is { } known) return EvalResult<PlanRoute>.Ok(known);
        var computed = ComputePlanRoute(plan);
        if (computed.IsError || NeedCell.CurrentObservation?.Pending is not null)
            return computed;
        return EvalResult<PlanRoute>.Ok(plan.PublishRouteState(computed.Value));
    }

    /// <summary>MIRROR OF <see cref="PlanRouteOf"/>: the route through the async resolution adapter (S3-0b),
    /// which awaits a suspended runtime receiver instead of blocking on it.</summary>
    internal static ValueTask<EvalResult<PlanRoute>> PlanRouteOfAsync(InvocationPlan plan)
    {
        if (!plan.NeedsRoute) return ValueTask.FromResult(EvalResult<PlanRoute>.Ok(PlanRoute.Call));
        if (plan.RouteState is { } known) return ValueTask.FromResult(EvalResult<PlanRoute>.Ok(known));
        return ResolveAsync(plan.Caller, plan, static p => PlanRouteOf(p));
    }

    /// <summary>
    /// Classifies a plan's route (Lean: <c>classifyPlanRouteWith</c>): a call through an <c>X.Algorithm</c>
    /// edge takes the <c>.Algorithm</c> route fact (<see cref="IsAlgorithmIntrinsicRoute"/>, as
    /// <see cref="EvalCallCountedExpr"/> does); an argument-bearing dot edge resolves its receiver and takes
    /// the ordinary dot decision (<see cref="SelectDotEdge"/>, exactly as <see cref="EvalDotCallCounted"/>):
    /// a member, the <c>.Algorithm</c> intrinsic, a non-callable intrinsic, or the extension call. A receiver
    /// or selection failure is the route's failure.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<PlanRoute> ComputePlanRoute(InvocationPlan plan)
    {
        var ctx = plan.Caller;
        if (plan.Source is Expr.Call call)
        {
            var intrinsic = IsAlgorithmIntrinsicRoute((Expr.DotCall)call.Function, ctx);
            if (intrinsic.IsError) return intrinsic.Error;
            return EvalResult<PlanRoute>.Ok(intrinsic.Value ? PlanRoute.AlgorithmIntrinsic : PlanRoute.Call);
        }

        var dot = (Expr.DotCall)plan.Source;
        if (SelectPlanDotEdge(plan, dot, execution: false, out _, out var route, out _) is { } selectionError)
            return selectionError;
        return EvalResult<PlanRoute>.Ok(PlanRouteOfDotEdge(dot, route));
    }

    /// <summary>The plan route of a dotted plan's decided dot-edge route (Lean <c>DotMiss.planRoute</c>; a member is the
    /// member route): an extension carries its receiver-first bundle.</summary>
    private static PlanRoute PlanRouteOfDotEdge(Expr.DotCall dot, DotEdgeRoute route) => route switch
    {
        DotEdgeRoute.Member => PlanRoute.Member,
        DotEdgeRoute.AlgorithmIntrinsic => PlanRoute.AlgorithmIntrinsic,
        DotEdgeRoute.Extension => new PlanRoute(PlanRouteKind.Extension)
        {
            ExtensionArgs = BuildLexicalReceiverCallArgs(dot.Target, dot.Args),
        },
        _ => PlanRoute.Intrinsic,
    };

    /// <summary>
    /// A LOOP STEP'S SELECTION (owner decision C2-1, 2026-12-10; Lean <c>selectPlanRouteWith</c> over
    /// <c>resolveDotReceiver?</c>): the dotted step's receiver resolved exactly as <see cref="SelectPlanDotEdge"/> resolves it
    /// (<see cref="ResolveDotReceiver"/>; an absent identity is a value receiver; a runtime receiver is demanded here,
    /// Review-C0), then the member-first selection WITHOUT the member admission (<see cref="SelectDotRoute"/>): a declared
    /// member is the member route whatever its accessibility, a branch-only member stays the selection's error, and only a
    /// structural miss takes the miss route. It records nothing — no route (<see cref="PlanRouteOf"/>) and no admitted access:
    /// the member's access, and the input read that records it (ledger R-1), wait for the iteration that uses the edge. A
    /// run that observes its plans' selections (<see cref="EvaluationObservations.PlannedMemberSelected"/>) is told of the
    /// selection with the verdict a classification would give here (the admission judged without noting it), as Lean's
    /// held-plan trace judges a route event.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<PlanRoute> SelectLoopRoute(InvocationPlan plan, Expr.DotCall dot)
    {
        var ctx = plan.Caller;
        var target = ctx.Observations?.OpenSelections is null
            ? ResolveDotReceiver(dot.Target, ctx, out _)
            : ResolvePlanReceiverObserved(plan, dot.Target, execution: false);
        var receiver = target.IsOk ? target.Value : null;
        if (target.IsError && !IsAbsentIdentity(target.Error))
        {
            ctx.Observations?.PlannedMemberSelected?.Invoke(plan, false, target.Error);
            return target.Error;
        }

        var error = SelectDotRoute(dot, receiver, ctx, out var route, out var member);
        if (ctx.Observations?.PlannedMemberSelected is { } observe && (route == DotEdgeRoute.Member || error is not null))
            observe(plan, false, member is null ? error : CheckDotMemberAccess(dot, receiver!, member, ctx, noteAdmission: false));
        if (error is not null) return error;
        // As PlanRouteOf: nothing computed while a non-initiating observation reports a pending step is kept.
        if (NeedCell.CurrentObservation?.Pending is not null) return EvalError.ObservationPending.Instance;
        return EvalResult<PlanRoute>.Ok(PlanRouteOfDotEdge(dot, route));
    }

    /// <summary>The async twin's loop-setup selection: <see cref="SelectLoopRoute"/> through
    /// <see cref="ResolveAsync{TState,T}"/>, which awaits a suspended runtime receiver instead of blocking on it.</summary>
    private static ValueTask<EvalResult<PlanRoute>> SelectLoopRouteAsync(InvocationPlan plan, Expr.DotCall dot)
        => ResolveAsync(plan.Caller, (plan, dot), static state => SelectLoopRoute(state.plan, state.dot));

    /// <summary>
    /// THE DOT-EDGE SELECTION OF A DOTTED PLAN in its captured caller context, shared by the classification of its route
    /// (<see cref="ComputePlanRoute"/>) and by every execution of its member route (<see cref="ResolvePlannedMember"/>): THE
    /// ONE receiver resolution (<see cref="ResolveDotReceiver"/>; an absent identity is a value receiver) and THE ONE
    /// dot-edge decision (<see cref="SelectDotEdge"/>), exactly as <see cref="EvalDotCallCounted"/> decides. Each access the
    /// two admit — the head's lookup with the target steps of an <c>open</c> that provides it, an argumentless edge's
    /// member, the selected member — is noted as an input read of the retained cell whose computation makes it, and is
    /// refused there while a detached evaluation being served detaches its owner (ledger R-1). Lean: <c>selectDotEdge</c>
    /// over <c>resolveDotReceiver?</c> in <c>classifyPlanRouteWith</c>. In a run that observes its consumed <c>open</c>
    /// selections, the head's lookup is attributed to the classification's site, or with <paramref name="execution"/> to
    /// the execution's (<see cref="ResolvePlanReceiverObserved"/>). A run that observes its plans' selections
    /// (<see cref="EvaluationObservations.PlannedMemberSelected"/>) is told of every member selection and of every failed
    /// selection — a refused receiver step included — once it is decided.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    private static EvalError? SelectPlanDotEdge(
        InvocationPlan plan, Expr.DotCall dot, bool execution, out Algorithm? receiver, out DotEdgeRoute route, out Property? member)
    {
        var ctx = plan.Caller;
        // One resolution either way: an observed run only chooses whether it is attributed.
        var target = ctx.Observations?.OpenSelections is null
            ? ResolveDotReceiver(dot.Target, ctx, out _)
            : ResolvePlanReceiverObserved(plan, dot.Target, execution);
        receiver = target.IsOk ? target.Value : null;
        if (target.IsError && !IsAbsentIdentity(target.Error))
        {
            route = default;
            member = null;
            ctx.Observations?.PlannedMemberSelected?.Invoke(plan, execution, target.Error);
            return target.Error;
        }

        var error = SelectDotEdge(dot, receiver, ctx, out route, out member);
        if (route == DotEdgeRoute.Member || error is not null)
            ctx.Observations?.PlannedMemberSelected?.Invoke(plan, execution, error);
        return error;
    }

    /// <summary>
    /// THE CALLEE PHASE OF A MEMBER ROUTE (ledger R-1, the held member call; owner decision 2026-12-05; Lean
    /// <c>NeedPlan.calleeAlong</c>, whose member route runs the ordinary callee law <c>resolveCalleeAlg</c> over the
    /// argumentless path <c>t.N</c>): EVERY execution of a plan on the member route — its VALUE and each <c>Invoke()</c> —
    /// resolves the member path again in the plan's captured caller context, under the access state in effect at that
    /// execution: the enclosing activations and the detached evaluations the run is serving now. It is the selection the
    /// route's classification made (<see cref="SelectPlanDotEdge"/>), with every access it admits noted again, so a read the
    /// cell's record now refuses — an owner a reader admitted since detaches, while that reader's evaluation is served — ends
    /// the execution here, before the plan's supply is prepared or the member dispatched. A classification made earlier
    /// (<c>.Arguments</c> or a fresh callee read) grants no lasting right to run: the route stays recorded
    /// (<see cref="PlanRouteOf"/>), and only its member is selected again. Identity resolution is otherwise state-free, so
    /// the selection repeats the route's member; a path that selected none would carry no callable identity, the computed
    /// dot result Lean's callee law reports. Returns the member and the member wired to its receiver.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<(Property Member, Algorithm Wired)> ResolvePlannedMember(InvocationPlan plan, Expr.DotCall dot)
    {
        if (SelectPlanDotEdge(plan, dot, execution: true, out var receiver, out var route, out var member) is { } refusal)
            return refusal;
        if (route != DotEdgeRoute.Member || receiver is null || member is null)
            return new EvalError.NotAnAlgorithm(ComputedDotCalleeDescription) { Span = dot.Span };
        return EvalResult<(Property, Algorithm)>.Ok((member, ChildOfInContext(receiver, member.Value, plan.Caller)));
    }

    /// <summary>
    /// Adapts the shared <see cref="ResolvePlannedMember"/> to the asynchronous resolver with
    /// <see cref="ResolveAsync{TState,T}"/>, as the route itself is classified (<see cref="PlanRouteOfAsync"/>).
    /// </summary>
    private static ValueTask<EvalResult<(Property Member, Algorithm Wired)>> ResolvePlannedMemberAsync(InvocationPlan plan, Expr.DotCall dot)
        => ResolveAsync(plan.Caller, (plan, dot), static state => ResolvePlannedMember(state.plan, state.dot));

    /// <summary>
    /// The receiver resolution of a dotted plan (<see cref="SelectPlanDotEdge"/>) in a run that observes its consumed
    /// <c>open</c> selections (<see cref="OpenSelectionObservations"/>): THE ONE receiver resolution
    /// (<see cref="ResolveDotReceiver"/>), unchanged. For a supplied link's dotted receiver whose receiver path starts from a
    /// written name (<see cref="OpenSelectionObservations.NoteLinkReceiver"/>: <c>Box</c> in <c>A = Box.Mk(0).Algorithm</c>,
    /// <c>Lib</c> in <c>A = Lib.Box.Mk(0).Algorithm</c>, whose argumentless edges resolve their receivers first) the
    /// resolution runs inside an attribution scope (<see cref="OpenSelectionObservations.Attribute"/>): its head arm
    /// (<see cref="ResolveReceiverHead"/>) consumes that name's selection first, through <see cref="LookupLexicalNoted"/>
    /// in this very context, so that consumption is attributed to the receiver (<see cref="OpenSelectionSite.ReceiverHead"/>,
    /// ledger R-1; the site the host-parent differential compares with the Lean receiver cell's route classification,
    /// <c>classifyPlanRouteWith</c>). A route is computed inside one synchronous attempt (the asynchronous engine runs
    /// <see cref="PlanRouteOf"/> through <see cref="ResolveAsync{TState,T}"/>), so the thread scope holds. Since December 2026
    /// the same scope attributes a PLAIN supplied dotted plan's head — no supplied link's receiver, in a retained cell's
    /// computation (<c>R</c> in <c>Use(R.Algorithm(5))</c>, <c>Box</c> in <c>Hold(Box.Mk(0))</c>) — to
    /// <see cref="OpenSelectionSite.PlainRouteHead"/>, whichever route-dependent operation classifies the route first
    /// (<see cref="PlanLookupSite"/>). With <paramref name="execution"/> the lookup is a member route's callee phase
    /// (<see cref="ResolvePlannedMember"/>, inside one synchronous attempt too), which consumes the head once more at every
    /// execution, as Lean's does: a supplied link's receiver at <see cref="OpenSelectionSite.ReceiverHeadRepeat"/>, a plain
    /// plan at <see cref="OpenSelectionSite.PlainRouteRepeat"/>. Observation only, and never inlined.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<Algorithm> ResolvePlanReceiverObserved(InvocationPlan plan, Expr target, bool execution)
    {
        var ctx = plan.Caller;
        var observations = ctx.Observations!;
        var observer = observations.OpenSelections!;
        if (OpenSelectionObservations.HeadNameOf(target) is not { } name
            || PlanLookupSite(observer, plan, ctx.InputRecord is not null, observer.ReceiverHeadOrdinal(plan),
                execution ? OpenSelectionSite.ReceiverHeadRepeat : OpenSelectionSite.ReceiverHead,
                execution ? OpenSelectionSite.PlainRouteRepeat : OpenSelectionSite.PlainRouteHead) is not { } attributed)
            return ResolveDotReceiver(target, ctx, out _);
        using var attribution = observer.Attribute(new OpenSelectionObservations.AttributedLookup(
            attributed.Site, observations.OpenProviderLevelCount, observations.OpenLevelReuseCount, attributed.Receiver),
            name, ctx.CallStack);
        return ResolveDotReceiver(target, ctx, out _);
    }

    /// <summary>
    /// The compared site of a plan's consuming lookup in a run that observes its consumed <c>open</c> selections: the link
    /// receiver site <paramref name="linkSite"/> at the ordinal <paramref name="linkOrdinal"/> for a supplied link's registered
    /// receiver (<see cref="OpenSelectionObservations.NoteLinkReceiver"/>); otherwise <paramref name="plainSite"/> for a PLAIN
    /// supplied plan whose context is <paramref name="marked"/> by a retained cell (an input record, the only context in which a
    /// consumption is recorded; Lean <c>EvalCtx.inputRecord</c>), at its first-attribution ordinal
    /// (<see cref="OpenSelectionObservations.PlainPlanOrdinal"/>); null — no attribution — for an unmarked plain plan or once
    /// the plain registry's bound is reached.
    /// </summary>
    private static (OpenSelectionSite Site, int Receiver)? PlanLookupSite(OpenSelectionObservations observer, InvocationPlan plan,
        bool marked, int? linkOrdinal, OpenSelectionSite linkSite, OpenSelectionSite plainSite)
    {
        if (linkOrdinal is { } link)
            return (linkSite, link);
        return marked && observer.PlainPlanOrdinal(plan) is { } plain ? (plainSite, plain) : null;
    }

    /// <summary>A callable route, or the D-1A refusal for an intrinsic route.</summary>
    private static EvalResult<PlanRoute> InvocationRouteOf(EvalResult<PlanRoute> route, InvocationPlan plan)
        => route.IsOk && route.Value.Kind == PlanRouteKind.Intrinsic ? InvocationRefusal(plan) : route;

    private static EvalError InvocationRefusal(InvocationPlan plan)
        => new EvalError.NotAnAlgorithm(InvocationRefusalDescription) { Span = plan.Owner.Span };

    /// <summary>
    /// Read the recorded callee first (CR-13, Lean <c>NeedPlan.calleeCell</c>, <c>calleeCell_recorded</c>).
    /// Loop setup can establish it without recording a route. Only a fresh establishment needs classification
    /// here (D-4), with the D-1A refusal for an intrinsic route.
    /// </summary>
    internal static EvalResult<NeedCell> PlanCalleeCell(InvocationPlan plan)
    {
        if (plan.EstablishedCalleeCell is { } recorded) return EvalResult<NeedCell>.Ok(recorded);
        var route = InvocationRouteOf(PlanRouteOf(plan), plan);
        return route.IsError ? route.Error : plan.SupplyCalleeCell();
    }

    /// <summary>
    /// MIRROR OF <see cref="PlanCalleeCell"/> — the route through the async resolution adapter. The callee
    /// cell itself is established synchronously on both channels: establishing it projects nothing
    /// (<see cref="InvocationPlan.CalleeCell"/>), so it needs no resolution site.
    /// </summary>
    internal static async ValueTask<EvalResult<NeedCell>> PlanCalleeCellAsync(InvocationPlan plan)
    {
        if (plan.EstablishedCalleeCell is { } recorded) return EvalResult<NeedCell>.Ok(recorded);
        var route = InvocationRouteOf(await PlanRouteOfAsync(plan).ConfigureAwait(FoldTrampoline.CaptureFoldContext), plan);
        return route.IsError ? route.Error : plan.SupplyCalleeCell();
    }

    /// <summary>Lean <c>NeedPlan.calleeNameIn?</c> uses the written name until the plan records a route.
    /// A loop's extension selection alone does not change it to the lexical fallback name.</summary>
    private static CallDiagnosticName PlanCalleeName(InvocationPlan plan)
        => CallDiagnosticName.FromExpression(plan.Source is Expr.DotCall dot && plan.RouteState is null
            ? dot.ArgumentlessEdge() : plan.CalleeExpression);

    /// <summary>
    /// A written argument's suspension (Lean <c>NeedSuspension.expression source caller values</c>; the
    /// source is the owning cell's <see cref="NeedCell.Source"/>): the data the cell's VALUE and CALLABLE
    /// projection run over. It is never rewritten after allocation, and an argument's cell never releases
    /// it, exactly as the closures it replaces were kept alive by the cell's CALLABLE projection. Only a
    /// list element's VALUE-only cell lets go of its suspension once its VALUE
    /// computation has ended (<see cref="NeedCell.ReleaseElementSuspension"/>).
    /// </summary>
    internal class ExpressionSuspension(EvalCtx caller, ValEnv values)
    {
        internal EvalCtx Caller { get; } = caller;
        internal ValEnv Values { get; } = values;
    }

    /// <summary>
    /// The ONE invocation plan of one supplied call. Its identity is its owning cell
    /// (<see cref="Owner"/>; Lean: the need address); it is that cell's suspension plus the plan's supply slot
    /// <see cref="Supply"/> (Lean <c>NeedCell.plan</c>):
    /// <list type="bullet">
    /// <item><c>null</c> — unprepared;</item>
    /// <item>a <see cref="PlanPreparation"/> — a preparation in progress (Lean <c>preparing</c>);</item>
    /// <item>the prepared supply itself — the formed <see cref="IReadOnlyList{T}"/> of cells for a user or
    /// family callee, or a builtin callee's <see cref="ResolvedArgumentAlgorithm"/> array (cells with their
    /// written sources);</item>
    /// <item>an <see cref="EvalError"/> — a sticky ordinary preparation failure;</item>
    /// <item>an <see cref="ExceptionDispatchInfo"/> — a sticky host exception or cancellation.</item>
    /// </list>
    /// A prepared slot (any outcome) never changes again (Lean <c>prepared</c> is final). The target is
    /// resolved on every execution, in the caller's context, exactly as the ordinary call resolves it;
    /// resolution is identity-only, so every execution reaches the same callable. The owning cell's VALUE is
    /// one execution inside the cell's flight (at-most-once, sticky); each <see cref="InvokePlan"/> is
    /// a fresh execution that never reads or writes that VALUE.
    /// </summary>
    internal sealed class InvocationPlan(EvalCtx caller, ValEnv values) : ExpressionSuspension(caller, values)
    {
        private NeedCell? _owner;

        /// <summary>The plan's supply slot (see the type summary). Written only by the plan's preparation.</summary>
        internal object? Supply;

        /// <summary>
        /// The plan's OBSERVATION slot (P1, implementation-only): the state no ordinary VALUE of a call-form
        /// plan reads, kept out of line so a plan that is never observed carries one slot for it instead of
        /// three. <c>null</c> until needed; then either the plan's established route alone — a
        /// <see cref="PlanRoute"/>, so the VALUE of a route-bearing plan allocates nothing more — or a
        /// <see cref="PlanObservation"/> holding the route (if any), the one reference and the canonical callee
        /// cell. A route never changes once written, and the slot only moves from <c>null</c> to a route, from
        /// <c>null</c> to a holder, or from a route to a holder that carries it, so every reader sees the same
        /// route. A classification failure is never written here (<see cref="PlanRouteOf"/>).
        /// </summary>
        private object? _observation;

        /// <summary>The out-of-line observation state (<see cref="_observation"/>); each field is written once.</summary>
        private sealed class PlanObservation(PlanRoute? routeState)
        {
            internal PlanRoute? RouteState = routeState;
            internal Result.CallReference? Reference;
            internal NeedCell? CalleeCell;
            internal PlanRoute? Selection;
        }

        /// <summary>
        /// META-S3-4: the established route of a plan that <see cref="NeedsRoute"/> — <c>null</c> until a
        /// classification succeeds, then that <see cref="PlanRoute"/>, never changed again (Lean
        /// <c>NeedCell.route</c>). Written only by <see cref="PlanRouteOf"/>, through
        /// <see cref="PublishRouteState"/>. A failed attempt leaves the slot untouched, including a route
        /// established by another writer during classification.
        /// </summary>
        internal PlanRoute? RouteState
        {
            get
            {
                var state = Volatile.Read(ref _observation);
                return state is PlanObservation holder ? Volatile.Read(ref holder.RouteState) : (PlanRoute?)state;
            }
        }

        /// <summary>
        /// Publishes a successfully classified route (first writer wins) and returns the established one:
        /// <paramref name="computed"/>, or the route another party — a nested or concurrent classification of the
        /// same plan — published first (Lean <c>recordRoute</c>). Only a route is ever published: a classification
        /// failure, host termination included, stays with the attempt that computed it.
        /// </summary>
        internal PlanRoute PublishRouteState(PlanRoute computed)
        {
            // A loop setup's selection of the same route keeps its one bundle (an extension's receiver-first arguments).
            if (Selection is { } selected && selected.Kind == computed.Kind)
                computed = selected;
            while (true)
            {
                var state = Volatile.Read(ref _observation);
                if (state is PlanObservation holder)
                    return Interlocked.CompareExchange(ref holder.RouteState, computed, null) ?? computed;
                if (state is not null) return (PlanRoute)state;
                if (Interlocked.CompareExchange(ref _observation, computed, null) is null) return computed;
            }
        }

        // The holder, created on the first observation that needs one; it carries a route already published.
        private PlanObservation Observation
        {
            get
            {
                while (true)
                {
                    var state = Volatile.Read(ref _observation);
                    if (state is PlanObservation holder) return holder;
                    var created = new PlanObservation((PlanRoute?)state);
                    if (ReferenceEquals(Interlocked.CompareExchange(ref _observation, created, state), state)) return created;
                }
            }
        }

        /// <summary>The supplied cell this plan belongs to: its original VALUE cell.</summary>
        internal NeedCell Owner => _owner!;

        /// <summary>The written invocation (the owner's source): a call or an argument-bearing dot edge.</summary>
        internal Expr Source => _owner!.Source!;

        /// <summary>
        /// Whether the route is more than the source says (META-S3-4): an argument-bearing dot edge, or a
        /// call through an <c>X.Algorithm</c> edge. Every other call is the call route by its source.
        /// </summary>
        internal bool NeedsRoute
            => Source is Expr.DotCall || (Source is Expr.Call { Function: Expr.DotCall { Args: null } edge } && edge.UsesDotAlgorithmIntrinsic());

        /// <summary>
        /// The established route (only read after a route-establishing operation succeeded): the recorded route, or the
        /// selection a loop setup made without recording it (<see cref="Selection"/>).
        /// </summary>
        internal PlanRoute Route
            => !NeedsRoute ? PlanRoute.Call
                : RouteState ?? Selection ?? EstablishedRoute(this);

        /// <summary>
        /// THE SELECTION A LOOP SETUP MADE (owner decision C2-1, 2026-12-10; <see cref="SelectLoopRoute"/>): the dotted
        /// step's route decided member-first WITHOUT the member admission, kept apart from <see cref="RouteState"/> so that
        /// the member's access is checked when the edge is used — by the step's projection at an iteration, or by the
        /// classification any other route-dependent operation still makes (<see cref="PlanRouteOf"/>, which never reads it).
        /// The setup's supply and callee cell read it through <see cref="Route"/>. <c>null</c> until a setup selects; then
        /// never changed (first writer wins). Lean: the callee a loop setup records without a route
        /// (<c>NeedPlan.selectedViewCells</c>).
        /// </summary>
        internal PlanRoute? Selection
            => Volatile.Read(ref _observation) is PlanObservation holder ? Volatile.Read(ref holder.Selection) : null;

        /// <summary>Publishes a loop setup's selection (first writer wins) and returns the kept one.</summary>
        internal PlanRoute PublishSelection(PlanRoute selected)
        {
            var holder = Observation;
            return Interlocked.CompareExchange(ref holder.Selection, selected, null) ?? selected;
        }

        /// <summary>
        /// The bundle the plan's ONE supply forms (route known, or a loop setup's <see cref="Selection"/>): an extension's
        /// is receiver-first. An edge spelled <c>Algorithm</c> takes a declared member or the <c>.Algorithm</c> intrinsic,
        /// never the extension (<see cref="DotMissRoute"/>), so its bundle is its arguments whatever its route, and reading
        /// it needs no route (a loop step whose supply does not depend on its selection, <see cref="LoopDefersRoute"/>;
        /// Lean <c>NeedPlan.effective</c>).
        /// </summary>
        internal OutputBundle Args => Source switch
        {
            Expr.Call call => call.Args,
            Expr.DotCall dot when dot.UsesDotAlgorithmIntrinsic() => dot.Args!,
            Expr.DotCall dot => Route.ExtensionArgs ?? dot.Args!,
            _ => throw new InvalidOperationException("Not a plannable invocation."),
        };

        /// <summary>
        /// The written callee the plan's callee cell supplies (route known; CR-13): a call's callee, the
        /// argumentless member path or <c>.Algorithm</c> edge of a dot edge, or an extension's lexical fallback.
        /// An edge spelled <c>Algorithm</c> supplies itself on either route it can take, so reading it needs no route.
        /// </summary>
        internal Expr CalleeExpression => Source switch
        {
            Expr.Call call => call.Function,
            Expr.DotCall dot when dot.UsesDotAlgorithmIntrinsic() => dot.ArgumentlessEdge(),
            Expr.DotCall dot => Route.Kind == PlanRouteKind.Extension ? dot.EffectiveLexicalFallback : dot.ArgumentlessEdge(),
            _ => throw new InvalidOperationException("Not a plannable invocation."),
        };

        // Called once, by the owning cell's constructor, before the cell is published.
        internal void Attach(NeedCell owner) => _owner = owner;

        /// <summary>The plan's one reference, allocated on the first META. Every META returns this same object.</summary>
        internal Result.CallReference Reference
        {
            get
            {
                var holder = Observation;
                return Volatile.Read(ref holder.Reference)
                    ?? Interlocked.CompareExchange(ref holder.Reference, new Result.CallReference(this), null)
                    ?? holder.Reference!;
            }
        }

        /// <summary>
        /// The plan's ONE canonical callee cell (META-S3-1, CR-13; Lean <c>NeedPlan.calleeCell</c>): the
        /// route's callee supplied in the captured caller context (<see cref="CalleeCellOf"/>), established
        /// on the first observation that obtains it and retained. Read it after the route
        /// (<see cref="PlanCalleeCell"/>); once the route is established, establishing the cell evaluates,
        /// prepares, demands and PROJECTS nothing (Option S, owner decision 2026-12-07): the supply-time
        /// classification of a name or path callee (<see cref="ReferenceReachesRuntimeAlias"/>) reads only
        /// static facts and settled route decisions, and a callee whose identity resolution may need a
        /// runtime projection — an <c>.Algorithm</c> route decision that would read a runtime receiver
        /// included — is a runtime-projection cell, resolved through the synchronous or asynchronous path
        /// only when its CALLABLE is demanded. A racing establishment may construct a candidate that is
        /// discarded unused. Only a SUCCESSFULLY obtained transport is published (owner decision of 2026-12-06; Lean
        /// records the callee only after <c>supplyCallee</c> succeeds): a REFUSED transport — an
        /// UNAVAILABLE parameter callee (EXPORTED-DETACHED, <see cref="NeedCell.Refusal"/>) — goes back to
        /// this caller alone and is never installed (nor does it create the observation holder), so a later
        /// establishment supplies again and transports the parameter's original cell once it is available.
        /// The first published cell wins and is never replaced; a racing refusal neither occupies the slot
        /// nor displaces it.
        /// </summary>
        internal NeedCell CalleeCell => EstablishedCalleeCell ?? PublishCalleeCell(CalleeCellOf(this));

        /// <summary>
        /// Publishes a successfully obtained callee transport (first writer wins) and returns the established
        /// cell: <paramref name="candidate"/>, or the cell another establishment published first. A REFUSED
        /// candidate (<see cref="NeedCell.Refusal"/>) is returned to its own caller unpublished: it neither
        /// occupies the slot nor displaces a published cell, and it creates no observation holder.
        /// </summary>
        internal NeedCell PublishCalleeCell(NeedCell candidate)
        {
            if (candidate.Refusal is not null) return candidate;
            var holder = Observation;
            return Interlocked.CompareExchange(ref holder.CalleeCell, candidate, null) ?? candidate;
        }

        // The published callee cell, or null; reading it creates no observation holder (a test reads it too).
        internal NeedCell? EstablishedCalleeCell
            => Volatile.Read(ref _observation) is PlanObservation holder ? Volatile.Read(ref holder.CalleeCell) : null;

        /// <summary>Supply the canonical callee after route selection (<see cref="CalleeCell"/>). An
        /// unavailable parameter fails here, unpublished, even when the consumer will never project the
        /// cell.</summary>
        internal EvalResult<NeedCell> SupplyCalleeCell()
        {
            var cell = CalleeCell;
            return cell.Refusal is { } refusal ? refusal : EvalResult<NeedCell>.Ok(cell);
        }

        /// <summary>
        /// The canonical callee cell established WITHOUT the route (a loop step whose supply does not depend on its
        /// selection, <see cref="LoopDefersRoute"/>; owner decision C2-1, 2026-12-10): the published cell, or the
        /// link <c>t.Algorithm</c> supplied as the <c>.Algorithm</c> route supplies it (<see cref="CalleeCellOf"/>: an
        /// invocation link whose ONE receiver cell keeps the invocation receiver evaluator, D-3) and published, so the
        /// plan's VALUE, <c>Invoke()</c> and <c>.Algorithm</c> share it. Establishing it demands, prepares and
        /// projects nothing; projecting it decides the edge member-first (<see cref="ProjectLinkCallable"/>), and on a
        /// declared member reads the member, as the member route's callee would. It is never refused: the link
        /// transports no parameter. Lean: <c>NeedPlan.deferredCalleeCell</c>.
        /// </summary>
        internal NeedCell EstablishDeferredCalleeCell()
            => EstablishedCalleeCell ?? PublishCalleeCell(new NeedCell(CalleeExpression,
                new LinkSuspension(Caller, Values) { InvocationReceiver = true },
                Caller.Budget, runtimeProjection: true, Caller.Budget.CancellationToken));

        // Test observation only: whether an observation moved the slot to its out-of-line holder.
        internal bool HasObservationHolder => Volatile.Read(ref _observation) is PlanObservation;

        // Test observation only: whether the callee cell has been established.
        internal bool HasCalleeCell => EstablishedCalleeCell is not null;

        /// <summary>
        /// Test observation: how many times this plan formed its supply (at most once), as recorded by the
        /// <see cref="EvaluationObservations"/> of the run that created it. A plan of an unobserved run has
        /// no witness: reading it throws rather than reporting zero.
        /// </summary>
        internal int SupplyFormations => Caller.Observations?.PlanSupplyFormations(this)
            ?? throw new InvalidOperationException("The plan's run has no EvaluationObservations; its supply formations are not observed.");

        /// <summary>
        /// Test observation: the prepared argument cells, or <c>null</c> before preparation or after a failure.
        /// A user or family plan returns the very list its executions bind.
        /// </summary>
        internal IReadOnlyList<NeedCell>? PreparedCells => Volatile.Read(ref Supply) switch
        {
            IReadOnlyList<NeedCell> cells => cells,
            ResolvedArgumentAlgorithm[] arguments => Array.ConvertAll(arguments, static argument => argument.Cell),
            SourcedPlanSupply sourced => sourced.Cells,
            _ => null,
        };

        /// <summary>
        /// Test seam: the plan's supply as an invocation would prepare it (a user or family shape), joining a
        /// preparation in progress. Lean: <c>NeedPlan.prepare</c>.
        /// </summary>
        internal async ValueTask<EvalResult<PreparedSupply>> PrepareSupply(bool asynchronous)
        {
            FoldTrampoline.ForkHostScope();
            // META-S3-4: the route first, through the async adapter when asynchronous (never the
            // synchronous resolver under the async engine), with the D-1A refusal of an intrinsic route.
            var route = InvocationRouteOf(asynchronous ? await PlanRouteOfAsync(this).ConfigureAwait(FoldTrampoline.CaptureFoldContext) : PlanRouteOf(this), this);
            if (route.IsError) return ObserverFailure(route.Error);
            var supply = asynchronous
                ? await PreparePlanSupplyAsync(this, PlanSupplyShape.Cells, byInvocation: true).ConfigureAwait(FoldTrampoline.CaptureFoldContext)
                : PreparePlanSupplyCounted(this, PlanSupplyShape.Cells, byInvocation: true);
            return supply.IsError ? ObserverFailure(supply.Error) : EvalResult<PreparedSupply>.Ok(new PreparedSupply(PlanCells(supply.Value)));

            // This observer can finish on another thread before the entry point closes the
            // boundary. Like the entry point, it exposes the original host exception.
            EvalError ObserverFailure(EvalError error)
            {
                Caller.Budget.StoredHostTermination(error)?.Throw();
                return error;
            }
        }
    }

    /// <summary>
    /// The route read before any route-establishing operation — test seams that read the callee cell or
    /// the bundle directly. Production operations establish the route first.
    /// </summary>
    private static PlanRoute EstablishedRoute(InvocationPlan plan)
    {
        var route = PlanRouteOf(plan);
        return route.IsOk ? route.Value : throw new InvalidOperationException("The plan's route failed: " + route.Error);
    }

    /// <summary>
    /// The shape a plan's ONE preparation records (the slot holds the very object the first consumer
    /// needs): a user or family arm binds the cell list, a builtin arm consumes argument records with
    /// their written sources, and an ARGUMENT VIEW (CallReference S2) — which must not resolve the
    /// target to learn which arm will run — records the neutral <see cref="SourcedPlanSupply"/>, from
    /// which either arm later reads its shape without re-forming anything.
    /// </summary>
    private enum PlanSupplyShape
    {
        Cells,
        BuiltinArguments,
        Sourced,
    }

    /// <summary>
    /// A supply prepared by an argument view before any execution chose an arm (CallReference S2): the
    /// formed cells and their written sources, exactly what <see cref="FormNeedSupply"/> produced. A
    /// user or family execution binds <see cref="Cells"/> itself; a builtin execution reads argument
    /// records built from both, so its diagnostics keep the written sources an ordinary preparation
    /// keeps. Lean records sources for every plan (<c>NeedPlanSupply.prepared</c>).
    /// </summary>
    private sealed class SourcedPlanSupply(IReadOnlyList<NeedCell> cells, IReadOnlyList<Expr?> sources)
    {
        internal IReadOnlyList<NeedCell> Cells { get; } = cells;
        internal IReadOnlyList<Expr?> Sources { get; } = sources;
    }

    /// <summary>
    /// A preparation in progress. The two shared markers carry no waiter; a party that finds one and must
    /// wait replaces it by a private marker with a completion source (the only allocation of contention).
    /// <see cref="IsByInvocation"/> tells a waiter how to recognize a re-entrant preparation in its own flow.
    /// </summary>
    private sealed class PlanPreparation(bool byInvocation, TaskCompletionSource? waiters)
    {
        internal static readonly PlanPreparation ByValue = new(false, null);
        internal static readonly PlanPreparation ByInvocation = new(true, null);

        internal bool IsByInvocation { get; } = byInvocation;
        internal TaskCompletionSource? Waiters { get; } = waiters;
    }

    /// <summary>
    /// The plans whose supply an explicit invocation is preparing in the current logical flow. Only an
    /// invocation pushes a frame: a VALUE-initiated preparation is recognized through its owner's flight
    /// (<see cref="NeedCell.IsEvaluatingInCurrentFlow"/>), so the VALUE path sets no ambient state.
    /// </summary>
    private static readonly AsyncLocal<InvocationPreparationFrame?> PreparingInvocations = new();

    internal sealed record InvocationPreparationFrame(InvocationPlan Plan, InvocationPreparationFrame? Parent);

    /// <summary>
    /// The flow's invocation preparation frames, for the hand-over to a continuation that starts in an
    /// empty context because the host has suppressed flow (<see cref="EvaluationFlow.Handover"/>). Opaque
    /// to the hand-over: read where the flow suspends, written where it continues.
    /// </summary>
    internal static InvocationPreparationFrame? FlowPreparingInvocations
    {
        get => PreparingInvocations.Value;
        set => PreparingInvocations.Value = value;
    }

    /// <summary>
    /// THE FLOW RULE of an invocation's preparation frame (<see cref="EvaluationFlow"/>). The frame is
    /// flow-local state, and a preparation of the asynchronous family can suspend while it forms the supply
    /// (a spread operand that awaits a host operation). A method that suspends while the host has suppressed
    /// <see cref="ExecutionContext"/> flow captures no context, so its continuation would not know the frame
    /// and a re-entrant preparation would wait for itself. Such a preparation therefore first continues on
    /// the thread pool (one <see cref="StackHop"/>, which hands the enclosing frames over), where the context
    /// flows. ONE body with a flag: the synchronous family never suspends, so it never hops. A
    /// VALUE-initiated preparation installs no frame; its owner's computation follows the same rule
    /// (<see cref="NeedCell"/>). Return the awaiter itself. Wrapping it in an async helper would allow
    /// the helper to finish before the caller awaits it, leaving preparation on the suppressed thread.
    /// </summary>
    internal static StackHop EnterInvocationFrameFlow(bool byInvocation, bool asynchronous)
        => asynchronous && byInvocation && EvaluationFlow.IsSuppressed
            ? new StackHop()
            : StackHop.Skipped;

    /// <summary>
    /// META: the stable reference of a supplied call's plan. It runs no target, demands no VALUE,
    /// prepares no supply and opens no spread. Any other cell (Ready data, a collector, a non-call
    /// computation, a cell of a run without plans) or a missing cell is refused with a structured
    /// <see cref="EvalError.NotAnAlgorithm"/>. Lean: <c>NeedPlan.reify</c> (<c>reifyNeedCall</c>).
    /// </summary>
    internal static EvalResult<Result.CallReference> ReifyMeta(NeedCell? cell)
        => cell?.Suspension is InvocationPlan plan
            ? EvalResult<Result.CallReference>.Ok(plan.Reference)
            : new EvalError.NotAnAlgorithm(MetaRefusalDescription) { Span = cell?.Span };

    /// <summary>
    /// THE META CAPABILITY of the binder (CallReference S1): the supplied <paramref name="cell"/> reified
    /// (<see cref="ReifyMeta"/>, a pure read of its suspension) into ONE fresh Ready adapter cell whose
    /// VALUE is the plan's reference. The original cell — its suspension, VALUE flight, CALLABLE memo and
    /// supply slot — is neither read beyond its suspension nor written, and no lock is taken. The adapter
    /// is Ready data: it has no CALLABLE identity, so a further META of it refuses. The run's
    /// continuation is observed first (a cancelled or terminal run captures nothing). A META binder can
    /// only execute in a run that retains plans (the J7 gate decided that before evaluation); reaching
    /// one in a run that does not is an internal gate defect and fails loudly instead of refusing. Likewise,
    /// in a per-site run (<see cref="EvaluationBudget.UsesPerSiteInvocationPlans"/>) a call-shaped cell the
    /// per-site rule left unplanned is a defect of that rule and fails loudly
    /// (<see cref="ThrowIfUnplannedCallReachesMeta"/>). Lean: <c>NeedPlan.reference</c>.
    /// </summary>
    internal static EvalResult<NeedCell> ReferenceAdapterCell(NeedCell cell, EvalCtx ctx)
    {
        if (ctx.Budget.CheckContinuation() is { } terminal)
            return terminal;
        if (!ctx.Budget.RetainsInvocationPlans)
            throw new InvalidOperationException(
                "A meta parameter was bound in a run whose program gate disabled invocation plans (J7 false negative).");
        ThrowIfUnplannedCallReachesMeta(cell, ctx.Budget);
        var reference = ReifyMeta(cell);
        return reference.IsError
            ? reference.Error
            : EvalResult<NeedCell>.Ok(NeedCell.Ready(new CountedResult(reference.Value, 1)));
    }

    /// <summary>
    /// The binder's META capture of the parameter <paramref name="name"/> (META-DIAG-1):
    /// <see cref="ReferenceAdapterCell"/>, its canonical refusal (<see cref="MetaRefusalDescription"/>)
    /// framed with the parameter's name. Every other outcome — the adapter, a terminal resource failure,
    /// a thrown cancellation or J7 invariant violation — is the capture's own, unchanged. The refusal is
    /// positioned at <paramref name="occurrence"/>, the argument as written at this binding call, when the
    /// binder knows it (META-DIAG-2). Lean: <c>NeedBinder.captureMeta</c>.
    /// </summary>
    private static EvalResult<NeedCell> CaptureMeta(string name, NeedCell cell, Expr? occurrence, EvalCtx ctx)
    {
        var adapter = ReferenceAdapterCell(cell, ctx);
        return adapter.IsError ? AnnotateMetaBindingRefusal(name, adapter.Error, occurrence?.Span) : adapter;
    }

    // The written slot of supply position `slot` at this call, if the binder's caller recorded it.
    private static Expr? Occurrence(IReadOnlyList<Expr?>? occurrences, int slot)
        => occurrences is not null && (uint)slot < (uint)occurrences.Count ? occurrences[slot] : null;

    /// <summary>
    /// META-DIAG-1: the binder's report of a failed capture of the META parameter <paramref name="name"/>.
    /// Only the canonical capture refusal gains the frame naming the parameter; any other error — the
    /// D-1A invocation refusal included — passes unchanged. META-DIAG-2: the refusal is about the argument
    /// supplied at THIS binding call, so it is positioned at <paramref name="occurrence"/> — the slot as
    /// written there, which for a forwarded parameter read is the read itself, never the argument
    /// originally written for the transported cell — and, when the slot is unknown, where
    /// <see cref="ReifyMeta"/> placed it (the cell's own span). Diagnostic position only.
    /// Lean: <c>NeedPlan.bindingRefusal</c> (spans are C#-only metadata).
    /// </summary>
    internal static EvalError AnnotateMetaBindingRefusal(string name, EvalError error, SourceSpan? occurrence = null)
    {
        if (error is not EvalError.NotAnAlgorithm { Description: MetaRefusalDescription } refusal)
            return error;
        if (occurrence is { } span && span != refusal.Span)
            refusal = refusal with { Span = span };
        return new EvalError.WithContext(MetaParameterContext(name), refusal) { Span = refusal.Span };
    }

    /// <summary>The binder frame of a META parameter's refusal. Lean: <c>NeedPlan.metaParameterContext</c>.</summary>
    internal static string MetaParameterContext(string name) => $"while binding meta parameter '{name}'";

    /// <summary>
    /// THE ONE RUN-OWNERSHIP CHECK of a call reference (CallReference S1), shared by every operation that
    /// decodes a reference — <c>R.Invoke()</c> now, and any later projection of the same plan. A reference
    /// belongs to the run that captured it: one of another run is refused (its cells, caller context and
    /// supply belong to a finished or foreign run and are never executed here), and the owning run's
    /// lifetime must still be live, and its continuation is observed — a reached resource limit, a retained required-source failure or
    /// cancellation (thrown with its original exception and token) ends the operation before any plan
    /// work, whatever the plan already prepared or completed. Returns <c>null</c> when the operation may
    /// proceed.
    /// </summary>
    internal static EvalError? CheckCallReferenceOwnership(Result.CallReference reference, EvalCtx ctx)
    {
        if (!ReferenceEquals(reference.Budget, ctx.Budget))
            return new EvalError.IllegalInEval(ForeignCallReferenceMessage);
        return ctx.Budget.CheckContinuation()
            ?? (ctx.Budget.RunEnded ? new EvalError.IllegalInEval(EndedCallReferenceMessage) : null);
    }

    /// <summary>The refusal of a call reference decoded outside the run that captured it.</summary>
    internal const string ForeignCallReferenceMessage =
        "A call reference can be used only inside the run that captured it.";

    /// <summary>A retained handle cannot restart work after its owning run has exited.</summary>
    internal const string EndedCallReferenceMessage =
        "A call reference cannot be used after its run has ended.";

    /// <summary>
    /// <c>R.Invoke()</c> over the receiver's VALUE (CallReference S1): a call reference of THIS run executes
    /// its plan afresh (<see cref="InvokePlan"/>: the ordinary call's phases over the plan's one prepared
    /// supply, never reading or writing the original cell's VALUE); any other value is the intrinsic's kind
    /// rejection. The run's continuation is observed before the plan runs (the ownership check) and again
    /// after a successful execution, so an invocation can never absorb a terminal outcome.
    /// Lean: <c>invokeCallReferenceValue</c>.
    /// </summary>
    internal static EvalResult<CountedResult> InvokeCallReferenceValue(Result value, EvalCtx ctx)
    {
        if (value is not Result.CallReference { IsArgumentView: false } reference)
            return new EvalError.TypeMismatch(InvokeRequiresCallReferenceMessage(value));
        if (CheckCallReferenceOwnership(reference, ctx) is { } rejected)
            return rejected;
        var result = InvokePlan(reference.Plan);
        if (!result.IsError && CheckCallReferenceOwnership(reference, ctx) is { } terminal)
            return terminal;
        return result;
    }

    /// <summary>MIRROR OF <see cref="InvokeCallReferenceValue"/> — keep in lock-step.</summary>
    internal static async ValueTask<EvalResult<CountedResult>> InvokeCallReferenceValueAsync(Result value, EvalCtx ctx)
    {
        if (value is not Result.CallReference { IsArgumentView: false } reference)
            return new EvalError.TypeMismatch(InvokeRequiresCallReferenceMessage(value));
        if (CheckCallReferenceOwnership(reference, ctx) is { } rejected)
            return rejected;
        var result = await InvokePlanAsync(reference.Plan).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (!result.IsError && CheckCallReferenceOwnership(reference, ctx) is { } terminal)
            return terminal;
        return result;
    }

    // ── CallReference S2: the lazy argument view `R.Arguments` ───────────────────────────────────────

    /// <summary>
    /// <c>R.Arguments</c> over the receiver's VALUE (CallReference S2): a call reference of THIS run yields
    /// its ONE argument view (<see cref="Result.CallReference.ArgumentView"/>) — nothing is run, prepared,
    /// demanded or resolved; any other value, an argument view included, is the intrinsic's kind rejection.
    /// Obtaining a view checks the reference's ownership like every operation that reaches its plan.
    /// Lean: <c>argumentsOfValue</c>.
    /// </summary>
    internal static EvalResult<CountedResult> ArgumentsOfCallReferenceValue(Result value, EvalCtx ctx)
    {
        if (value is not Result.CallReference { IsArgumentView: false } reference)
            return new EvalError.TypeMismatch(ArgumentsRequiresCallReferenceMessage(value));
        if (CheckCallReferenceOwnership(reference, ctx) is { } rejected)
            return rejected;
        return EvalResult<CountedResult>.Ok(new CountedResult(reference.ArgumentView, 1));
    }

    /// <summary>
    /// The cells of argument <paramref name="view"/> (CallReference S2): the plan's ONE sticky supply —
    /// its recorded preparation, or exactly one formation through the ordinary
    /// <see cref="FormNeedSupply"/> in the plan's caller context, shared with the original VALUE and every
    /// <c>Invoke()</c> — over the bundle of the plan's ROUTE (META-S3-4, CR-9/D-4: the route is
    /// established first by identity resolution, which through a runtime-projection receiver performs
    /// that projection's existing receiver demand), WITHOUT dispatching the target and without demanding
    /// any argument VALUE (formation demands nothing; only an arbitrary spread's own evaluation runs). An unprepared
    /// plan records the neutral <see cref="SourcedPlanSupply"/>. The view's ownership is checked before
    /// any plan work and again after a formation, so a terminal run is never absorbed.
    /// Lean: <c>NeedPlan.viewCells</c> (<c>argumentViewCells</c>).
    /// </summary>
    internal static EvalResult<IReadOnlyList<NeedCell>> PrepareArgumentView(Result.CallReference view, EvalCtx ctx)
    {
        if (CheckCallReferenceOwnership(view, ctx) is { } rejected)
            return rejected;
        // META-S3-4 (D-4/D-5): which bundle the supply is (`t.F(a)` supplies `t, a`) is the plan's route,
        // established here — identity resolution, never the target's dispatch; an intrinsic route has
        // no callable supply (D-1A).
        var route = InvocationRouteOf(PlanRouteOf(view.Plan), view.Plan);
        if (route.IsError) return route.Error;
        var supply = PreparePlanSupplyCounted(view.Plan, PlanSupplyShape.Sourced, byInvocation: true);
        if (supply.IsError) return supply.Error;
        if (CheckCallReferenceOwnership(view, ctx) is { } terminal)
            return terminal;
        return EvalResult<IReadOnlyList<NeedCell>>.Ok(PlanCells(supply.Value));
    }

    /// <summary>MIRROR OF <see cref="PrepareArgumentView"/> — keep in lock-step.</summary>
    internal static async ValueTask<EvalResult<IReadOnlyList<NeedCell>>> PrepareArgumentViewAsync(Result.CallReference view, EvalCtx ctx)
    {
        if (CheckCallReferenceOwnership(view, ctx) is { } rejected)
            return rejected;
        var route = InvocationRouteOf(await PlanRouteOfAsync(view.Plan).ConfigureAwait(FoldTrampoline.CaptureFoldContext), view.Plan);
        if (route.IsError) return route.Error;
        var supply = await PreparePlanSupplyAsync(view.Plan, PlanSupplyShape.Sourced, byInvocation: true).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (supply.IsError) return supply.Error;
        if (CheckCallReferenceOwnership(view, ctx) is { } terminal)
            return terminal;
        return EvalResult<IReadOnlyList<NeedCell>>.Ok(PlanCells(supply.Value));
    }

    /// <summary>
    /// ARGUMENT VIEW <paramref name="view"/> READ AS THE LIST OF ITS POSITIONS (issue #207, Q-84): what
    /// assignment deconstruction's unpacking receiver opens when its right-hand side is a view. The
    /// positions are the cells <see cref="PrepareArgumentView"/> returns — the plan's ONE sticky supply,
    /// with its route resolution, ownership checks and explicit spreads — in index order
    /// (<see cref="ArgumentViewPositions"/>). No cell is demanded, copied or re-formed, and the captured
    /// target is never dispatched. The list is transient: only the binder reads it.
    /// Lean: the positions <c>EvalBody.unpackedHead</c> reads through <c>argumentViewCells</c>.
    /// </summary>
    private static EvalResult<CountedResult> ArgumentViewPositionList(Result.CallReference view, EvalCtx ctx)
    {
        var cells = PrepareArgumentView(view, ctx);
        if (cells.IsError) return cells.Error;
        return EvalResult<CountedResult>.Ok(new CountedResult(Result.ListValue.Deferred(new ArgumentViewPositions(cells.Value)), 1));
    }

    /// <summary>MIRROR OF <see cref="ArgumentViewPositionList"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> ArgumentViewPositionListAsync(Result.CallReference view, EvalCtx ctx)
    {
        var cells = await PrepareArgumentViewAsync(view, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (cells.IsError) return cells.Error;
        return EvalResult<CountedResult>.Ok(new CountedResult(Result.ListValue.Deferred(new ArgumentViewPositions(cells.Value)), 1));
    }

    /// <summary>
    /// A loop's initial state (META-S3-3): the captured plan's ONE sticky supply — exactly the
    /// <see cref="Cells"/> <see cref="PrepareArgumentView"/> returns — together with the slot WRITTEN for each
    /// cell in the captured call (<see cref="Sources"/>, parallel to the cells; <c>null</c> when the recorded
    /// preparation kept none). Lean: the result of <c>metaLoopCaptureSourced</c>
    /// (<c>List NeedSupply.Sourced</c>).
    /// </summary>
    private readonly record struct LoopInitialState(IReadOnlyList<NeedCell> Cells, IReadOnlyList<Expr?>? Sources);

    /// <summary>
    /// The initial state of the loop over the captured call <paramref name="reference"/> (META-S3-3, CR-9):
    /// <see cref="PrepareArgumentView"/>'s route, ownership checks and ONE sticky preparation, returning the
    /// cells WITH their written slots instead of the cells alone. The first round hands a BUILTIN step each
    /// cell with its slot (<see cref="ResolvedArgumentAlgorithm.Source"/>), which is what the direct call
    /// <c>Step(args)</c> gives it, so a failing VALUE demand there is the direct call's failure — the same
    /// error kind, subject and frames (ARGUMENT BLAME: the CURRENT written slot, never the transported cell's
    /// original <see cref="NeedCell.Source"/>). Nothing more is formed, demanded or resolved than the view
    /// does, and a supply that already has its sources is returned without allocating. A SELECTION IS DECIDED WHEN A
    /// SUPPLY DEPENDS ON IT, AND A MEMBER'S ACCESS IS CHECKED WHEN THE EDGE IS USED (owner decision C2-1, 2026-12-10): a
    /// dotted step's bundle depends on its selection (an extension's is receiver-first), so its setup selects
    /// (<see cref="LoopSelectsRoute"/>, <see cref="SelectLoopRoute"/>: member-first, without the member admission; an
    /// intrinsic route is the D-1A refusal) and prepares that route's bundle WITHOUT recording the route
    /// (<see cref="InvocationPlan.Selection"/>), so the member's access waits for the iteration that projects the step;
    /// an <c>Algorithm</c> step's supply never depends on its selection (<see cref="LoopDefersRoute"/>): its bundle is
    /// its arguments on either route (<see cref="InvocationPlan.Args"/>), so its setup selects nothing; any other step's
    /// route is the plan's route (a grouped step's call route reads nothing). A loop that runs no iteration never checks
    /// a member. Lean: <c>metaLoopCaptureSourced</c> over <c>NeedPlan.loopViewCells</c>.
    /// </summary>
    private static EvalResult<LoopInitialState> PrepareLoopInitialState(Result.CallReference reference, EvalCtx ctx)
    {
        if (CheckCallReferenceOwnership(reference, ctx) is { } rejected)
            return rejected;
        if (LoopSelectsRoute(reference.Plan, out var dot))
        {
            var selected = SelectLoopRoute(reference.Plan, dot);
            if (selected.IsError) return selected.Error;
            if (selected.Value.Kind == PlanRouteKind.Intrinsic) return InvocationRefusal(reference.Plan);
            reference.Plan.PublishSelection(selected.Value);
        }
        else if (!LoopDefersRoute(reference.Plan))
        {
            var route = InvocationRouteOf(PlanRouteOf(reference.Plan), reference.Plan);
            if (route.IsError) return route.Error;
        }
        var supply = PreparePlanSupplyCounted(reference.Plan, PlanSupplyShape.Sourced, byInvocation: true);
        if (supply.IsError) return supply.Error;
        if (CheckCallReferenceOwnership(reference, ctx) is { } terminal)
            return terminal;
        return EvalResult<LoopInitialState>.Ok(new LoopInitialState(PlanCells(supply.Value), PlanWrittenSources(supply.Value)));
    }

    /// <summary>MIRROR OF <see cref="PrepareLoopInitialState"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<LoopInitialState>> PrepareLoopInitialStateAsync(Result.CallReference reference, EvalCtx ctx)
    {
        if (CheckCallReferenceOwnership(reference, ctx) is { } rejected)
            return rejected;
        if (LoopSelectsRoute(reference.Plan, out var dot))
        {
            var selected = await SelectLoopRouteAsync(reference.Plan, dot).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            if (selected.IsError) return selected.Error;
            if (selected.Value.Kind == PlanRouteKind.Intrinsic) return InvocationRefusal(reference.Plan);
            reference.Plan.PublishSelection(selected.Value);
        }
        else if (!LoopDefersRoute(reference.Plan))
        {
            var route = InvocationRouteOf(await PlanRouteOfAsync(reference.Plan).ConfigureAwait(FoldTrampoline.CaptureFoldContext), reference.Plan);
            if (route.IsError) return route.Error;
        }
        var supply = await PreparePlanSupplyAsync(reference.Plan, PlanSupplyShape.Sourced, byInvocation: true).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (supply.IsError) return supply.Error;
        if (CheckCallReferenceOwnership(reference, ctx) is { } terminal)
            return terminal;
        return EvalResult<LoopInitialState>.Ok(new LoopInitialState(PlanCells(supply.Value), PlanWrittenSources(supply.Value)));
    }

    /// <summary>
    /// Whether a loop step's SUPPLY does not depend on its selection, so its setup selects nothing (owner decision C2-1,
    /// 2026-12-10; Lean <c>NeedPlan.loopDefersRoute</c>, a read of <c>NeedPlan.loopDefersRouteIn</c>): the route is not
    /// established yet and the plan is an <c>Algorithm</c> step, <c>(t.Algorithm)(args)</c> or <c>t.Algorithm(args)</c>,
    /// WHATEVER ITS RECEIVER: a parameter, an alias, a declared property, a block or a value. Such an edge takes the
    /// declared member <c>Algorithm</c> or, on a structural miss, the call reference's callee, never the extension
    /// (<see cref="DotMissRoute"/>), and both routes supply exactly <c>args</c> and have the same callee, the edge
    /// (<see cref="InvocationPlan.Args"/>, <see cref="InvocationPlan.CalleeExpression"/>): the receiver is read, its
    /// member selected and that member's access checked when an iteration first projects the step, as for the alias
    /// <c>A = t.Algorithm</c>, and never with zero iterations. Syntactic and state-free apart from the recorded route:
    /// nothing is resolved.
    /// </summary>
    private static bool LoopDefersRoute(InvocationPlan plan)
        => plan.RouteState is null
            && plan.Source switch
            {
                Expr.Call { Function: Expr.DotCall { Args: null } callee } => callee.UsesDotAlgorithmIntrinsic(),
                Expr.DotCall dot => dot.UsesDotAlgorithmIntrinsic(),
                _ => false,
            };

    /// <summary>
    /// Whether a loop setup decides the captured plan's SELECTION itself, without its route (owner decision C2-1,
    /// 2026-12-10; Lean <c>NeedPlan.loopSelectsRoute</c>, a read of <c>NeedPlan.loopSelectsRouteIn</c>): the route is not
    /// established yet and the plan is a DOTTED step <c>t.N(args)</c>, whatever <c>N</c> is, whose supply depends on the
    /// selection — every name but <c>Algorithm</c> (<see cref="LoopDefersRoute"/>). Syntactic and state-free apart from
    /// the recorded route.
    /// </summary>
    private static bool LoopSelectsRoute(InvocationPlan plan, [System.Diagnostics.CodeAnalysis.NotNullWhen(true)] out Expr.DotCall? dot)
    {
        dot = plan.RouteState is null && plan.Source is Expr.DotCall edge && !edge.UsesDotAlgorithmIntrinsic() ? edge : null;
        return dot is not null;
    }

    /// <summary>Whether <paramref name="value"/> is an argument view (CallReference S2).</summary>
    internal static bool IsArgumentView(Result value) => value is Result.CallReference { IsArgumentView: true };

    /// <summary>
    /// The builtins an argument view supports as its WHOLE collection (CallReference S2). Lean:
    /// <c>Builtin.readsArgumentView</c>.
    /// </summary>
    internal static bool ReadsArgumentView(BuiltinId builtin)
        => builtin is BuiltinId.@count or BuiltinId.@first or BuiltinId.@last;

    /// <summary>The refusal of a builtin that does not read an argument view as its collection.</summary>
    internal static EvalError ArgumentViewUnsupported(BuiltinId builtin)
        => new EvalError.TypeMismatch(ArgumentViewUnsupportedMessage(BuiltinDisplayName(builtin)));

    /// <summary>
    /// <c>count</c>, <c>first</c> and <c>last</c> over an argument view bound as their whole collection
    /// (CallReference S2). <c>count</c> is the number of EFFECTIVE supplied cells, explicit spreads
    /// included, read from the plan's supply — no argument VALUE is demanded. <c>first</c>/<c>last</c>
    /// demand exactly the first/last cell and select its VALUE through the ordinary selection boundary;
    /// an empty supply is the failure <c>first([])</c> reports (<see cref="EvalError.BadIndex"/> in context).
    /// Lean: <c>argumentViewBuiltin</c>.
    /// </summary>
    private static EvalResult<CountedResult> EvalArgumentViewBuiltin(BuiltinId builtin, Result.CallReference view, EvalCtx ctx)
    {
        var cells = PrepareArgumentView(view, ctx);
        if (cells.IsError) return cells.Error;
        if (builtin == BuiltinId.@count)
            return EvalResult<CountedResult>.Ok(new CountedResult(new Result.Atom(cells.Value.Count), 1));
        if (cells.Value.Count == 0)
            return ArgumentViewEmptySelection(builtin);
        var selected = cells.Value[builtin == BuiltinId.@first ? 0 : cells.Value.Count - 1].Demand();
        return selected.IsError ? selected.Error : SelectedArgumentViewValue(selected.Value.Value, view, ctx);
    }

    /// <summary>MIRROR OF <see cref="EvalArgumentViewBuiltin"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalArgumentViewBuiltinAsync(BuiltinId builtin, Result.CallReference view, EvalCtx ctx)
    {
        var cells = await PrepareArgumentViewAsync(view, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (cells.IsError) return cells.Error;
        if (builtin == BuiltinId.@count)
            return EvalResult<CountedResult>.Ok(new CountedResult(new Result.Atom(cells.Value.Count), 1));
        if (cells.Value.Count == 0)
            return ArgumentViewEmptySelection(builtin);
        var selected = await cells.Value[builtin == BuiltinId.@first ? 0 : cells.Value.Count - 1].DemandAsync().ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        return selected.IsError ? selected.Error : SelectedArgumentViewValue(selected.Value.Value, view, ctx);
    }

    // `first`/`last` over an empty view: the ordinary empty-collection selection failure (Q-27).
    // Lean: `argumentViewEmptySelection`.
    private static EvalError ArgumentViewEmptySelection(BuiltinId builtin)
        => new EvalError.WithContext(
            $"{BuiltinDisplayName(builtin)} selects from an empty collection, which has no position to select",
            new EvalError.BadIndex());

    // A selected cell's VALUE at the selection boundary, after the run's continuation is observed again:
    // a cell demand never absorbs a terminal run.
    private static EvalResult<CountedResult> SelectedArgumentViewValue(Result value, Result.CallReference view, EvalCtx ctx)
        => CheckCallReferenceOwnership(view, ctx) is { } terminal
            ? terminal
            : EvalResult<CountedResult>.Ok(new CountedResult(value, value.ValueCount()));

    /// <summary>
    /// The cell an argument-view selection reads at the validated position <paramref name="index"/>
    /// (CallReference S2): the plan's supply decides the position (<see cref="EvalError.BadIndex"/> past
    /// its end, positioned at the selector's slot); the cell is returned undemanded, so only it is
    /// demanded. Lean: the supply read of <c>selectViewWith</c>.
    /// </summary>
    private static EvalResult<NeedCell> ArgumentViewSelectedCell(
        IReadOnlyList<NeedCell> cells, int index, Expr slot, Expr selection)
        => index < cells.Count
            ? EvalResult<NeedCell>.Ok(cells[index])
            : new EvalError.BadIndex { Span = slot.Span ?? selection.Span };

    /// <summary>
    /// One fresh execution of <paramref name="plan"/> outside its owner's VALUE flight (an explicit
    /// invocation), at the call's value boundary. Lean: <c>NeedPlan.invoke</c> (<c>invokeNeedCall</c>).
    /// </summary>
    internal static EvalResult<CountedResult> InvokePlan(InvocationPlan plan)
        => ReCountValueBoundary(EvalPlannedCallCounted(plan, byInvocation: true));

    /// <summary>The async twin of <see cref="InvokePlan"/>.</summary>
    internal static async ValueTask<EvalResult<CountedResult>> InvokePlanAsync(InvocationPlan plan)
        => ReCountValueBoundary(await EvalPlannedCallCountedAsync(plan, byInvocation: true).ConfigureAwait(FoldTrampoline.CaptureFoldContext));

    /// <summary>Attribute just the named callee lookup. Both routes run their synchronous resolution
    /// inside the async resolution adapter when necessary, after route selection has finished.</summary>
    private static OpenSelectionObservations.AttributionScope? AttributeInvokeCallee(EvalCtx ctx, string name)
    {
        if (ctx.InputRecord is null || ctx.Observations?.OpenSelections is not { } observer
            || observer.InvokeExecutionOrdinal() is not { } execution)
            return null;
        return observer.Attribute(new OpenSelectionObservations.AttributedLookup(
            OpenSelectionSite.InvokeCallee, ctx.Observations.OpenProviderLevelCount, ctx.Observations.OpenLevelReuseCount, execution, ctx.Budget.TickCount),
            name, ctx.CallStack);
    }

    /// <summary>
    /// One execution of <paramref name="plan"/>. As the owner's VALUE it runs inside that cell's single
    /// flight (<paramref name="byInvocation"/> false); as an explicit invocation it runs outside it. The
    /// node's dispatch checkpoint, then the plan's route (META-S3-4), then the route's ordinary phases under
    /// the written form's own frame: a call form exactly as <see cref="EvalCallCountedExpr"/> (its
    /// <c>.Algorithm</c> callee as <see cref="EvalAlgorithmCalleeCallCounted"/>), a dot edge exactly as
    /// <see cref="EvalCounted"/>'s dot arm. Lean: <c>NeedPlan.execute</c> / <c>executeAlong</c>.
    /// </summary>
    private static EvalResult<CountedResult> EvalPlannedCallCounted(InvocationPlan plan, bool byInvocation)
    {
        var ctx = plan.Caller;
        // The node's dispatch checkpoint, which EvalCounted charges before its Call / DotCall arm.
        if (ctx.Budget.TryChargeExpressionNodeWork() is { } nodeWorkError)
            return nodeWorkError;
        if (plan.Source is Expr.DotCall dot)
            return WithSpanOf(dot, WithDotCallCtx(dot, ctx, WithOutputSpreadNotes(dot, DispatchPlannedDotCounted(plan, dot, byInvocation))));
        var call = (Expr.Call)plan.Source;
        var name = CallDiagnosticName.FromExpression(call.Function);
        if (plan.NeedsRoute)
        {
            var route = PlanRouteOf(plan);
            if (route.IsError)
                return WithSpanOf<CountedResult>(call, CalleeResolutionFailure(name, ctx, route.Error));
            if (route.Value.Kind == PlanRouteKind.AlgorithmIntrinsic)
                return EvalPlannedAlgorithmCalleeCallCounted(plan, call, name, byInvocation);
        }
        // One operand, as in the twin, which awaits it once: an observed run only chooses which resolution to use.
        var callee = (ctx.Observations?.OpenSelections is null
            ? ResolveCallee(call.Function, ctx)
            : ResolvePlannedCalleeObserved(plan, call.Function, ctx, byInvocation));
        if (callee.IsError)
            return WithSpanOf<CountedResult>(call, CalleeResolutionFailure(name, ctx, callee.Error));
        return WithSpanOf(call, WithCallCtx(name, ctx, WithOutputSpreadNotes(call.Args, DispatchPlannedCounted(plan, callee.Value, name, byInvocation, CalleeOrigin.Written(call.Function)))));
    }

    /// <summary>
    /// The callee of an observed plan execution. An explicit invocation attributes just its named lookup
    /// with <see cref="AttributeInvokeCallee"/>. For a VALUE execution, the plan identifies the site of its consumed selections
    /// (<see cref="OpenSelectionObservations"/>): THE ONE callee law (<see cref="ResolveCallee"/>), unchanged. For a
    /// supplied link's receiver whose callee is a written name, the law runs inside an attribution scope
    /// (<see cref="OpenSelectionObservations.Attribute"/>): the law's name arm (<see cref="ResolveAlg"/> →
    /// <see cref="ResolveNamedAlgorithm"/> → <see cref="LookupLexical"/>) consumes that name's selection first, through
    /// <see cref="LookupLexicalNoted"/> in this very context, so that consumption is attributed to the receiver
    /// (<see cref="OpenSelectionSite.LinkReceiverCallee"/>, ledger R-1; the site the host-parent differential compares with
    /// the Lean receiver cell's <c>NeedPlan.executeAlong</c>). Every later consumption — an alias normalization's, in
    /// another context — keeps its site. Since December 2026 the same scope attributes a PLAIN supplied call's callee — no
    /// supplied link's receiver, in a retained cell's computation (<c>G</c> in <c>Pick(G(k), H(k))</c>) — to
    /// <see cref="OpenSelectionSite.PlainCallCallee"/> (<see cref="PlanLookupSite"/>). Observation only, and never inlined,
    /// so the execution's own frame gains nothing.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<Algorithm> ResolvePlannedCalleeObserved(InvocationPlan plan, Expr callee, EvalCtx ctx, bool byInvocation)
    {
        var observations = ctx.Observations!;
        var observer = observations.OpenSelections!;
        if (callee is not Expr.Resolve(var name))
            return ResolveCallee(callee, ctx);
        if (byInvocation)
        {
            using var execution = AttributeInvokeCallee(ctx, name);
            return ResolveCallee(callee, ctx);
        }
        if (PlanLookupSite(observer, plan, ctx.InputRecord is not null, observer.LinkReceiverOrdinal(plan),
                OpenSelectionSite.LinkReceiverCallee, OpenSelectionSite.PlainCallCallee) is not { } attributed)
            return ResolveCallee(callee, ctx);
        using var attribution = observer.Attribute(new OpenSelectionObservations.AttributedLookup(
            attributed.Site, observations.OpenProviderLevelCount, observations.OpenLevelReuseCount, attributed.Receiver),
            name, ctx.CallStack);
        return ResolveCallee(callee, ctx);
    }

    /// <summary>
    /// The async twin's observed callee: <see cref="ResolvePlannedCalleeObserved"/> through
    /// <see cref="ResolveAsync{TState,T}"/>, exactly as <see cref="ResolveCalleeAsync"/> runs the law.
    /// </summary>
    private static ValueTask<EvalResult<Algorithm>> ResolvePlannedCalleeObservedAsync(InvocationPlan plan, Expr callee, EvalCtx ctx, bool byInvocation)
        => ResolveAsync(ctx, (plan, callee, ctx, byInvocation), static state => ResolvePlannedCalleeObserved(state.plan, state.callee, state.ctx, state.byInvocation));

    /// <summary>
    /// A planned <c>(t.Algorithm)(args)</c> on the intrinsic route: exactly <see cref="EvalAlgorithmCalleeCallCounted"/>
    /// — the receiver, decoded, and the captured callee's CALLABLE, each failure the callee's resolution
    /// failure — over the plan's ONE retained receiver cell (D-3) and ONE supply.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult> EvalPlannedAlgorithmCalleeCallCounted(
        InvocationPlan plan, Expr.Call call, CallDiagnosticName name, bool byInvocation)
    {
        var ctx = plan.Caller;
        var edge = (Expr.DotCall)call.Function;
        var callee = ProjectPlannedAlgorithmCallee(plan, edge, spanDecodeFailure: true);
        if (callee.IsError)
            return WithSpanOf<CountedResult>(call, CalleeResolutionFailure(name, ctx, callee.Error));
        return WithSpanOf(call, WithCallCtx(name, ctx, WithOutputSpreadNotes(call.Args, DispatchPlannedCounted(plan, callee.Value.Callee, callee.Value.Name, byInvocation, CalleeOrigin.Cell(callee.Value.Cell)))));
    }

    private static EvalResult<Algorithm> ResolvePlannedExtensionName(string name, EvalCtx ctx, bool byInvocation)
    {
        using var attribution = byInvocation ? AttributeInvokeCallee(ctx, name) : null;
        return ResolveNamedAlgorithm(name, span: null, ctx);
    }

    /// <summary>
    /// The planned dot invocation (META-S3-4): the route's dispatch over the plan's ONE supply, with the
    /// ordinary dot evaluation's charges, contexts and spans (the caller attaches the dot-call context and
    /// span as <see cref="EvalCounted"/> does). Each callable route ends in the shared final dispatcher
    /// <see cref="DispatchPlannedCounted"/>; a non-callable intrinsic route is the ordinary dot evaluation
    /// as VALUE and the D-1A refusal as an invocation. The member route selects its member again at every
    /// execution (<see cref="ResolvePlannedMember"/>; ledger R-1, the held member call), and a refusal there
    /// is the execution's failure, under the same context and span as a refused classification.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult> DispatchPlannedDotCounted(InvocationPlan plan, Expr.DotCall dot, bool byInvocation)
    {
        var ctx = plan.Caller;
        var route = PlanRouteOf(plan);
        if (route.IsError) return route.Error;
        switch (route.Value.Kind)
        {
            case PlanRouteKind.Member:
            {
                // MIRROR OF the member arm of EvalDotCallCounted: an alias member is called as its
                // target through its own binding (EvalAliasMemberCounted, the CALLABLE chase).
                // Each execution selects the member again under its own access state (ledger R-1).
                var selected = ResolvePlannedMember(plan, dot);
                if (selected.IsError) return selected.Error;
                var wired = selected.Value.Wired;
                if (wired is Algorithm.Alias alias)
                {
                    var target = ResolveAliasTarget(alias, ctx, selected.Value.Member);
                    if (target.IsError) return MarkNestedMemberInvocationOutput(target.Error);
                    wired = target.Value;
                }
                // CACHE-PUB-1: the member call's origin is its argumentless member path (Lean `effective`).
                return MarkNestedMemberInvocationOutput(DispatchPlannedCounted(plan, wired, CallDiagnosticName.FromKnown(dot.Name), byInvocation, CalleeOrigin.Written(dot)));
            }
            case PlanRouteKind.Extension:
            {
                // MIRROR OF CallLexicalWithReceiverCounted: the stored fallback identity decides the channel.
                var callee = dot.EffectiveLexicalFallback is Expr.Resolve(var fallbackName)
                    ? ResolvePlannedExtensionName(fallbackName, ctx, byInvocation)
                    : ResolveAlg(dot.EffectiveLexicalFallback, ctx);
                if (callee.IsError) return callee.Error;
                var name = dot.EffectiveLexicalFallback is Expr.Resolve(var known) ? known : dot.Name;
                return DispatchPlannedCounted(plan, callee.Value, CallDiagnosticName.FromKnown(name), byInvocation, CalleeOrigin.None);
            }
            case PlanRouteKind.AlgorithmIntrinsic:
            {
                var callee = ProjectPlannedAlgorithmCallee(plan, dot, spanDecodeFailure: false);
                if (callee.IsError) return callee.Error;
                return DispatchPlannedCounted(plan, callee.Value.Callee, callee.Value.Name, byInvocation, CalleeOrigin.Cell(callee.Value.Cell));
            }
            default:
                return byInvocation ? InvocationRefusal(plan) : EvalDotCallCounted(dot, ctx, plan.Values);
        }
    }

    /// <summary>
    /// The callee of a planned <c>t.Algorithm(args)</c> / <c>(t.Algorithm)(args)</c> on the intrinsic route
    /// (CR-14 c): the plan's ONE retained receiver cell — its callee cell is the link <c>t.Algorithm</c>, whose
    /// receiver cell evaluates through the ordinary invocation receiver evaluator
    /// (<see cref="EvalAlgorithmReceiver"/>; a parameter receiver is that parameter's own cell), so the
    /// receiver is demanded at most once for the plan, shared by its VALUE, every <c>Invoke()</c>, its
    /// <c>.Algorithm</c> and a loop (D-3) — decoded, then the captured plan's callee cell's CALLABLE, named by
    /// that plan's written callee. Every step's failure is reported as the ordinary intrinsic reports it: a
    /// receiver failure as it is, a decode failure positioned at the edge in callee position
    /// (<paramref name="spanDecodeFailure"/>), a missing identity as the captured callee's absence.
    /// </summary>
    private static EvalResult<(Algorithm Callee, CallDiagnosticName Name, NeedCell Cell)> ProjectPlannedAlgorithmCallee(
        InvocationPlan plan, Expr.DotCall edge, bool spanDecodeFailure)
    {
        var link = plan.CalleeCell;
        var receiverCell = ((LinkSuspension)link.Suspension!).Receiver((Expr.DotCall)link.Source!);
        if (receiverCell.Refusal is { } refusal) return refusal;
        // Transporting a parameter retains its original cell (D-3), but an invocation still reads
        // the WRITTEN parameter through the ordinary receiver evaluator. In particular, an absent
        // CALLABLE takes Eval(param), including its dispatch checkpoint; an algorithm receiver takes
        // the uncharged parameter-demand route. Demanding the transported cell directly erases that
        // distinction and changes ordinary VALUE accounting merely because J7 retained a plan.
        var receiver = edge.Target is Expr.Param
            ? EvalAlgorithmReceiver(edge, plan.Caller, plan.Values)
            : ProjectCountedValue(receiverCell.Demand());
        if (receiver.IsError) return receiver.Error;
        var captured = DecodeAlgorithmReceiver(receiver.Value, plan.Caller);
        if (captured.IsError)
            return spanDecodeFailure ? captured.Error with { Span = captured.Error.Span ?? edge.Span } : captured.Error;
        var calleeCell = PlanCalleeCell(captured.Value);
        if (calleeCell.IsError) return calleeCell.Error;
        var callable = RequireCapturedCallee(calleeCell.Value.ProjectCallable(), edge.Span);
        if (callable.IsError) return callable.Error;
        return EvalResult<(Algorithm, CallDiagnosticName, NeedCell)>.Ok((callable.Value, PlanCalleeName(captured.Value), calleeCell.Value));
    }

    /// <summary>MIRROR OF <see cref="ProjectPlannedAlgorithmCallee"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<(Algorithm Callee, CallDiagnosticName Name, NeedCell Cell)>> ProjectPlannedAlgorithmCalleeAsync(
        InvocationPlan plan, Expr.DotCall edge, bool spanDecodeFailure)
    {
        var link = plan.CalleeCell;
        var receiverCell = ((LinkSuspension)link.Suspension!).Receiver((Expr.DotCall)link.Source!);
        if (receiverCell.Refusal is { } refusal) return refusal;
        var receiver = edge.Target is Expr.Param
            ? await EvalAlgorithmReceiverAsync(edge, plan.Caller, plan.Values).ConfigureAwait(FoldTrampoline.CaptureFoldContext)
            : ProjectCountedValue(await receiverCell.DemandAsync().ConfigureAwait(FoldTrampoline.CaptureFoldContext));
        if (receiver.IsError) return receiver.Error;
        var captured = DecodeAlgorithmReceiver(receiver.Value, plan.Caller);
        if (captured.IsError)
            return spanDecodeFailure ? captured.Error with { Span = captured.Error.Span ?? edge.Span } : captured.Error;
        var calleeCell = await PlanCalleeCellAsync(captured.Value).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (calleeCell.IsError) return calleeCell.Error;
        var callable = RequireCapturedCallee(await ProjectCellCallableAsync(calleeCell.Value, plan.Caller).ConfigureAwait(FoldTrampoline.CaptureFoldContext), edge.Span);
        if (callable.IsError) return callable.Error;
        return EvalResult<(Algorithm, CallDiagnosticName, NeedCell)>.Ok((callable.Value, PlanCalleeName(captured.Value), calleeCell.Value));
    }

    /// <summary>
    /// <see cref="EvalResolvedCallCounted"/> over the plan's supply instead of a fresh formation. It keeps
    /// the same arms and the same charges in the same places, and the same shared-deconstruction projection
    /// before any supply. FAIL-CLOSED difference, implementation-only: the fused sequence pipeline
    /// (<see cref="TryEvaluateSequencePipeline"/>) is not attempted, so the generic composition runs. Fusion
    /// never forms the argument supply nor completes the argument cells the generic call completes, so a
    /// fused VALUE would leave the plan without the supply and cell outcomes a later observation needs.
    /// </summary>
    private static EvalResult<CountedResult> DispatchPlannedCounted(
        InvocationPlan plan, Algorithm callee, CallDiagnosticName name, bool byInvocation, CalleeOrigin origin)
    {
        var ctx = plan.Caller;
        if (callee is Algorithm.Alias alias)
        {
            var target = ResolveAliasTarget(alias, ctx);
            return target.IsError ? target.Error : DispatchPlannedCounted(plan, target.Value, name, byInvocation, origin);
        }

        if (callee is Algorithm.Builtin(var builtinId))
        {
            var supply = PreparePlanSupplyCounted(plan, PlanSupplyShape.BuiltinArguments, byInvocation);
            if (supply.IsError) return supply.Error;
            return NestMissingOutput(ApplyBuiltinCountedResolved(builtinId, PlanBuiltinArguments(supply.Value), ctx, plan.Values));
        }

        if (TryGetFlatBinderUserEquivalent(callee) is { } simpleCallee)
            return DispatchPlannedUserCounted(plan, callee, simpleCallee, name, byInvocation, origin);

        if (callee is Algorithm.Conditional)
        {
            if (ctx.Budget.TryEnterInvocation() is { } limitError)
                return AtFirstSpanIfMissing(limitError, plan.Args);
            try
            {
                var supply = PreparePlanSupplyCounted(plan, PlanSupplyShape.Cells, byInvocation);
                if (supply.IsError) return supply.Error;
                var cells = PlanCells(supply.Value);
                // CACHE-PUB-1: the plan's empty supply of a callee whose origin names a binding.
                if (cells.Count == 0 && ZeroSupplyPublication(origin, callee, ctx) is { } binding)
                {
                    var bodyCtx = InvocationBodyContext(binding, callee, ctx, plan.Values, out var bodyValues);
                    return EvalPublishedZeroSupplyInvocation(binding, callee, ctx, plan.Values, bodyCtx.ServingOwners,
                        () => ToPropertyResult(EvalNeedFamilySupplyCounted(callee, cells, bodyCtx, bodyValues, name)));
                }
                return EvalNeedFamilySupplyCounted(callee, cells, ctx, plan.Values, name);
            }
            finally
            {
                ctx.Budget.ExitInvocation();
            }
        }

        return DispatchPlannedUserCounted(plan, callee, callee, name, byInvocation, origin);
    }

    /// <summary>The user arm of <see cref="DispatchPlannedCounted"/>: <see cref="EvalUserCallCounted"/> over the plan's supply.</summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult> DispatchPlannedUserCounted(
        InvocationPlan plan, Algorithm property, Algorithm callee, CallDiagnosticName name, bool byInvocation, CalleeOrigin origin)
    {
        var ctx = plan.Caller;
        var args = plan.Args;
        if (TryEnterDynamicInvocation(ctx, UserCallLimitSpan(args), out var level) is { } limitError)
            return limitError;
        using (level)
        {
            if (callee is Algorithm.User { AssignmentDeconstructionTarget: { } target } helper
                && TryProjectSharedDeconstructionTarget(helper, target, args, ctx, plan.Values) is { } projected)
                return projected.IsError ? projected.Error : EvalResult<CountedResult>.Ok(new(projected.Value, projected.Value.ValueCount()));
            var supply = PreparePlanSupplyCounted(plan, UserPlanSupplyShape(plan, callee), byInvocation);
            if (supply.IsError) return supply.Error;
            var cells = PlanCells(supply.Value);
            var occurrences = PlanMetaOccurrences(plan, callee, supply.Value);
            // CACHE-PUB-1: the plan's empty supply of a callee whose origin names a binding.
            if (cells.Count == 0 && ZeroSupplyPublication(origin, property, ctx) is { } binding)
            {
                var familyBoundary = property is Algorithm.Conditional;
                var bodyCtx = InvocationBodyContext(binding, property, ctx, plan.Values, out var bodyValues);
                return EvalPublishedZeroSupplyInvocation(binding, property, ctx, plan.Values, bodyCtx.ServingOwners,
                    () => ToPropertyResult(EvalNeedUserSupplyCounted(callee, cells, bodyCtx, bodyValues, name, variadicArityStyle: true,
                        occurrences, valueBoundary: familyBoundary)));
            }
            return EvalNeedUserSupplyCounted(callee, cells, ctx, plan.Values, name, variadicArityStyle: true, occurrences);
        }
    }

    // A sibling spread changes the effective slot indexes, so retain the formation's sources when
    // this binder can need them. The neutral sourced shape keeps the SAME cells and sticky supply;
    // spread-free calls can read plan.Args directly without allocating diagnostic metadata.
    private static PlanSupplyShape UserPlanSupplyShape(InvocationPlan plan, Algorithm callee)
        => BindsMetaParameter(callee, plan.Caller) && HasExplicitSupplySpread(plan.Args)
            ? PlanSupplyShape.Sourced : PlanSupplyShape.Cells;

    /// <summary>
    /// META-DIAG-2: the WRITTEN slots of a planned user call's prepared supply, for a callee that declares
    /// a META parameter (<see cref="MetaOccurrenceSlots"/>): the sources a sourced preparation recorded, or
    /// the plan's written arguments themselves when none is an explicit spread (then slot i IS argument i).
    /// Otherwise unknown (<c>null</c>), and a refusal keeps its cell's span. Reads data only; allocates nothing.
    /// </summary>
    private static IReadOnlyList<Expr?>? PlanMetaOccurrences(InvocationPlan plan, Algorithm callee, object prepared)
    {
        if (!BindsMetaParameter(callee, plan.Caller)) return null;
        if (prepared is SourcedPlanSupply sourced) return sourced.Sources;
        return HasExplicitSupplySpread(plan.Args) ? null : plan.Args;
    }

    /// <summary>MIRROR OF <see cref="EvalPlannedCallCounted"/> — keep in lock-step (with <see cref="EvalCallCountedExprAsync"/>'s strategy pin).</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalPlannedCallCountedAsync(InvocationPlan plan, bool byInvocation)
    {
        var ctx = plan.Caller;
        if (ctx.Budget.TryChargeExpressionNodeWork() is { } nodeWorkError)
            return nodeWorkError;
        ThrowIfAsyncStrategyPinningViolated(ctx);
        if (plan.Source is Expr.DotCall dot)
            return WithSpanOf(dot, WithDotCallCtx(dot, ctx, WithOutputSpreadNotes(dot, await DispatchPlannedDotAsync(plan, dot, byInvocation).ConfigureAwait(FoldTrampoline.CaptureFoldContext))));
        var call = (Expr.Call)plan.Source;
        var name = CallDiagnosticName.FromExpression(call.Function);
        if (plan.NeedsRoute)
        {
            var route = await PlanRouteOfAsync(plan).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            if (route.IsError)
                return WithSpanOf<CountedResult>(call, CalleeResolutionFailure(name, ctx, route.Error));
            if (route.Value.Kind == PlanRouteKind.AlgorithmIntrinsic)
            {
                var projected = await ProjectPlannedAlgorithmCalleeAsync(plan, (Expr.DotCall)call.Function, spanDecodeFailure: true).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                if (projected.IsError)
                    return WithSpanOf<CountedResult>(call, CalleeResolutionFailure(name, ctx, projected.Error));
                return WithSpanOf(call, WithCallCtx(name, ctx, WithOutputSpreadNotes(call.Args,
                    await DispatchPlannedAsync(plan, projected.Value.Callee, projected.Value.Name, byInvocation, CalleeOrigin.Cell(projected.Value.Cell)).ConfigureAwait(FoldTrampoline.CaptureFoldContext))));
            }
        }
        // META-S3-0b: the ONE callee law through the async resolution adapter. ONE await of the chosen resolution: a
        // conditional with an await in each arm would spill its result into the state machine, which a Debug run
        // allocates for every execution.
        var callee = await (ctx.Observations?.OpenSelections is null
            ? ResolveCalleeAsync(call.Function, ctx)
            : ResolvePlannedCalleeObservedAsync(plan, call.Function, ctx, byInvocation)).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (callee.IsError)
            return WithSpanOf<CountedResult>(call, CalleeResolutionFailure(name, ctx, callee.Error));
        return WithSpanOf(call, WithCallCtx(name, ctx, WithOutputSpreadNotes(call.Args,
            await DispatchPlannedAsync(plan, callee.Value, name, byInvocation, CalleeOrigin.Written(call.Function)).ConfigureAwait(FoldTrampoline.CaptureFoldContext))));
    }

    /// <summary>MIRROR OF <see cref="DispatchPlannedDotCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> DispatchPlannedDotAsync(InvocationPlan plan, Expr.DotCall dot, bool byInvocation)
    {
        var ctx = plan.Caller;
        var route = await PlanRouteOfAsync(plan).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (route.IsError) return route.Error;
        switch (route.Value.Kind)
        {
            case PlanRouteKind.Member:
            {
                var selected = await ResolvePlannedMemberAsync(plan, dot).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                if (selected.IsError) return selected.Error;
                var wired = selected.Value.Wired;
                if (wired is Algorithm.Alias alias)
                {
                    var target = await ResolveAliasTargetAsync(alias, ctx, selected.Value.Member).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                    if (target.IsError) return MarkNestedMemberInvocationOutput(target.Error);
                    wired = target.Value;
                }
                return MarkNestedMemberInvocationOutput(await DispatchPlannedAsync(plan, wired, CallDiagnosticName.FromKnown(dot.Name), byInvocation, CalleeOrigin.Written(dot)).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
            }
            case PlanRouteKind.Extension:
            {
                var fallback = dot.EffectiveLexicalFallback;
                var callee = fallback is Expr.Resolve(var fallbackName)
                    ? await ResolveAsync(ctx, (fallbackName, ctx, byInvocation), static state => ResolvePlannedExtensionName(state.fallbackName, state.ctx, state.byInvocation)).ConfigureAwait(FoldTrampoline.CaptureFoldContext)
                    : await ResolveAsync(ctx, (fallback, ctx), static state => ResolveAlg(state.fallback, state.ctx)).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                if (callee.IsError) return callee.Error;
                var name = fallback is Expr.Resolve(var known) ? known : dot.Name;
                return await DispatchPlannedAsync(plan, callee.Value, CallDiagnosticName.FromKnown(name), byInvocation, CalleeOrigin.None).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            }
            case PlanRouteKind.AlgorithmIntrinsic:
            {
                var callee = await ProjectPlannedAlgorithmCalleeAsync(plan, dot, spanDecodeFailure: false).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                if (callee.IsError) return callee.Error;
                return await DispatchPlannedAsync(plan, callee.Value.Callee, callee.Value.Name, byInvocation, CalleeOrigin.Cell(callee.Value.Cell)).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            }
            default:
                return byInvocation ? InvocationRefusal(plan) : await EvalDotCallCountedAsync(dot, ctx, plan.Values).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        }
    }

    /// <summary>MIRROR OF <see cref="DispatchPlannedCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> DispatchPlannedAsync(
        InvocationPlan plan, Algorithm callee, CallDiagnosticName name, bool byInvocation, CalleeOrigin origin)
    {
        var ctx = plan.Caller;
        if (callee is Algorithm.Alias alias)
        {
            var target = await ResolveAliasTargetAsync(alias, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            return target.IsError
                ? target.Error
                : await DispatchPlannedAsync(plan, target.Value, name, byInvocation, origin).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        }

        if (callee is Algorithm.Builtin(var builtinId))
        {
            var supply = await PreparePlanSupplyAsync(plan, PlanSupplyShape.BuiltinArguments, byInvocation).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            if (supply.IsError) return supply.Error;
            return NestMissingOutput(await ApplyBuiltinCountedResolvedAsync(builtinId, PlanBuiltinArguments(supply.Value), ctx, plan.Values).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
        }

        if (TryGetFlatBinderUserEquivalent(callee) is { } simpleCallee)
            return await DispatchPlannedUserAsync(plan, callee, simpleCallee, name, byInvocation, origin).ConfigureAwait(FoldTrampoline.CaptureFoldContext);

        if (callee is Algorithm.Conditional)
        {
            // TWIN-ONLY (intentional difference from the synchronous mirror): see StackHop.
            if (StackHop.HostStackIsLow()) await new StackHop();
            if (ctx.Budget.TryEnterInvocation() is { } limitError)
                return AtFirstSpanIfMissing(limitError, plan.Args);
            try
            {
                var supply = await PreparePlanSupplyAsync(plan, PlanSupplyShape.Cells, byInvocation).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                if (supply.IsError) return supply.Error;
                var cells = PlanCells(supply.Value);
                if (cells.Count == 0 && ZeroSupplyPublication(origin, callee, ctx) is { } binding)
                {
                    var bodyCtx = InvocationBodyContext(binding, callee, ctx, plan.Values, out var bodyValues);
                    return await EvalPublishedZeroSupplyInvocationAsync(binding, callee, ctx, plan.Values, bodyCtx.ServingOwners,
                        async () => ToPropertyResult(await EvalNeedFamilySupply(callee, cells, bodyCtx, bodyValues, name)
                            .ConfigureAwait(FoldTrampoline.CaptureFoldContext))).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                }
                return await EvalNeedFamilySupply(callee, cells, ctx, plan.Values, name).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            }
            finally
            {
                ctx.Budget.ExitInvocation();
            }
        }

        return await DispatchPlannedUserAsync(plan, callee, callee, name, byInvocation, origin).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
    }

    /// <summary>MIRROR OF <see cref="DispatchPlannedUserCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> DispatchPlannedUserAsync(
        InvocationPlan plan, Algorithm property, Algorithm callee, CallDiagnosticName name, bool byInvocation, CalleeOrigin origin)
    {
        var ctx = plan.Caller;
        var args = plan.Args;
        // TWIN-ONLY (intentional difference from the synchronous mirror): see StackHop.
        if (StackHop.HostStackIsLow()) await new StackHop();
        if (TryEnterDynamicInvocation(ctx, UserCallLimitSpan(args), out var level) is { } limitError)
            return limitError;
        using (level)
        {
            if (callee is Algorithm.User { AssignmentDeconstructionTarget: { } target } helper
                && await TryProjectSharedDeconstructionTargetAsync(helper, target, args, ctx, plan.Values).ConfigureAwait(FoldTrampoline.CaptureFoldContext) is { } projected)
                return projected.IsError ? projected.Error : EvalResult<CountedResult>.Ok(new(projected.Value, projected.Value.ValueCount()));
            var supply = await PreparePlanSupplyAsync(plan, UserPlanSupplyShape(plan, callee), byInvocation).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            if (supply.IsError) return supply.Error;
            var cells = PlanCells(supply.Value);
            var occurrences = PlanMetaOccurrences(plan, callee, supply.Value);
            if (cells.Count == 0 && ZeroSupplyPublication(origin, property, ctx) is { } binding)
            {
                var familyBoundary = property is Algorithm.Conditional;
                var bodyCtx = InvocationBodyContext(binding, property, ctx, plan.Values, out var bodyValues);
                return await EvalPublishedZeroSupplyInvocationAsync(binding, property, ctx, plan.Values, bodyCtx.ServingOwners,
                    async () => ToPropertyResult(await EvalNeedUserSupply(callee, cells, bodyCtx, bodyValues, name,
                        variadicArityStyle: true, occurrences, valueBoundary: familyBoundary).ConfigureAwait(FoldTrampoline.CaptureFoldContext))).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            }
            return await EvalNeedUserSupply(callee, cells, ctx, plan.Values, name, variadicArityStyle: true,
                occurrences).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        }
    }

    // ── The plan's ONE supply preparation (Lean NeedPlan.prepare) ──────────────────────────────────────

    /// <summary>
    /// The plan's supply: the prepared outcome if there is one (no evaluator runs), otherwise exactly one
    /// formation through the ordinary <see cref="FormNeedSupply"/> in the caller context (ordinary slots
    /// suspended, spreads opened now), whose outcome — success, ordinary failure, host exception or
    /// cancellation — becomes final. A party that finds a preparation in progress waits for it, unless the
    /// preparation is its own (a re-entrant preparation is <see cref="EvalError.DemandCycle"/>; Lean
    /// <c>preparing → demandCycle</c>). No lock is held while user code (a spread operand) runs, and the
    /// uncontended path takes no lock at all (one compare-exchange to start, one exchange to publish).
    /// <paramref name="shape"/> selects the prepared shape the first consumer reads: a plan's callee is
    /// resolved identically on every execution, so one plan always takes the same arm, and an argument
    /// view records the neutral shape either arm reads (<see cref="SourcedPlanSupply"/>).
    /// </summary>
    private static EvalResult<object> PreparePlanSupplyCounted(InvocationPlan plan, PlanSupplyShape shape, bool byInvocation)
    {
        var state = Volatile.Read(ref plan.Supply);
        if (state is null)
        {
            var marker = byInvocation ? PlanPreparation.ByInvocation : PlanPreparation.ByValue;
            if (Interlocked.CompareExchange(ref plan.Supply, marker, null) is null)
                return RunPlanPreparationCounted(plan, shape, byInvocation);
            state = Volatile.Read(ref plan.Supply);
        }
        return state is PlanPreparation ? JoinPlanPreparationCounted(plan) : PlanSupplyOutcome(plan, state!);
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<object> RunPlanPreparationCounted(InvocationPlan plan, PlanSupplyShape shape, bool byInvocation)
    {
        EnterInvocationFrameFlow(byInvocation, asynchronous: false).GetAwaiter().GetResult();
        var previous = PreparingInvocations.Value;
        if (byInvocation) PreparingInvocations.Value = new InvocationPreparationFrame(plan, previous);
        try
        {
            var args = plan.Args;
            var sources = shape == PlanSupplyShape.Cells ? null : new List<Expr?>(args.Count);
            // No bound callee, deliberately: a later loop may bind this sticky supply to its own projected step
            // (per-site retention keeps it fully planned; the B8 note on Evaluator.PerSitePlans says why).
            var formed = FormNeedSupply(args, plan.Caller, plan.Values, asynchronous: false, sources).GetAwaiter().GetResult();
            return PublishPlanSupply(plan, formed, shape, sources);
        }
        catch (Exception error)
        {
            PublishPlanSupply(plan, ExceptionDispatchInfo.Capture(error));
            throw;
        }
        finally
        {
            if (byInvocation) PreparingInvocations.Value = previous;
        }
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<object> JoinPlanPreparationCounted(InvocationPlan plan)
    {
        while (true)
        {
            var state = Volatile.Read(ref plan.Supply);
            if (state is not PlanPreparation preparing) return PlanSupplyOutcome(plan, state!);
            if (IsReentrantPlanPreparation(plan, preparing)) return new EvalError.DemandCycle { Span = plan.Source.Span };
            if (PlanWaiters(plan, preparing) is { } waiters)
                waiters.Task.GetAwaiter().GetResult();
        }
    }

    /// <summary>MIRROR OF <see cref="PreparePlanSupplyCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<object>> PreparePlanSupplyAsync(InvocationPlan plan, PlanSupplyShape shape, bool byInvocation)
    {
        var state = Volatile.Read(ref plan.Supply);
        if (state is null)
        {
            var marker = byInvocation ? PlanPreparation.ByInvocation : PlanPreparation.ByValue;
            if (Interlocked.CompareExchange(ref plan.Supply, marker, null) is null)
                return await RunPlanPreparationAsync(plan, shape, byInvocation).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        }
        while (true)
        {
            state = Volatile.Read(ref plan.Supply);
            if (state is not PlanPreparation preparing) return PlanSupplyOutcome(plan, state!);
            if (IsReentrantPlanPreparation(plan, preparing)) return new EvalError.DemandCycle { Span = plan.Source.Span };
            if (EnsurePlanWaiters(plan, preparing) is { } waiters)
                await waiters.Task.ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        }
    }

    /// <summary>MIRROR OF <see cref="RunPlanPreparationCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<object>> RunPlanPreparationAsync(InvocationPlan plan, PlanSupplyShape shape, bool byInvocation)
    {
        await EnterInvocationFrameFlow(byInvocation, asynchronous: true);
        var previous = PreparingInvocations.Value;
        if (byInvocation) PreparingInvocations.Value = new InvocationPreparationFrame(plan, previous);
        try
        {
            var args = plan.Args;
            var sources = shape == PlanSupplyShape.Cells ? null : new List<Expr?>(args.Count);
            var formed = await FormNeedSupply(args, plan.Caller, plan.Values, asynchronous: true, sources).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            return PublishPlanSupply(plan, formed, shape, sources);
        }
        catch (Exception error)
        {
            PublishPlanSupply(plan, ExceptionDispatchInfo.Capture(error));
            throw;
        }
        finally
        {
            if (byInvocation) PreparingInvocations.Value = previous;
        }
    }

    private static EvalResult<object> PublishPlanSupply(
        InvocationPlan plan, EvalResult<IReadOnlyList<NeedCell>> formed, PlanSupplyShape shape, List<Expr?>? sources)
    {
        if (formed.IsError)
        {
            // A formation that ended with the run's host-termination marker (an asynchronous twin
            // run carries a host exception or cancellation by value) records what a thrown one
            // records: the sticky retained exception, never the marker.
            PublishPlanSupply(plan, plan.Caller.Budget.StoredHostTermination(formed.Error) ?? (object)formed.Error);
            return formed.Error;
        }
        object prepared = shape switch
        {
            PlanSupplyShape.Cells => formed.Value,
            PlanSupplyShape.BuiltinArguments => BuiltinPlanArguments(formed.Value, sources!),
            _ => new SourcedPlanSupply(formed.Value, sources!),
        };
        PublishPlanSupply(plan, prepared);
        return EvalResult<object>.Ok(prepared);
    }

    // Records the final outcome (never changed again) and wakes the waiters, if any. An observed run
    // records the formation first, so an observer that sees the outcome also sees the count.
    private static void PublishPlanSupply(InvocationPlan plan, object outcome)
    {
        plan.Caller.Observations?.RecordPlanSupplyFormation(plan);
        if (Interlocked.Exchange(ref plan.Supply, outcome) is PlanPreparation { Waiters: { } waiters })
            waiters.TrySetResult();
    }

    // The asynchronous join's completion source (PlanWaiters). The waiting flow suspends on it, so in an inline
    // fold pump its frames post their resumptions (FoldTrampoline.BeginPostingUnwinding).
    private static TaskCompletionSource? EnsurePlanWaiters(InvocationPlan plan, PlanPreparation preparing)
    {
        var waiters = PlanWaiters(plan, preparing);
        if (waiters is not null) FoldTrampoline.BeginPostingUnwinding();
        return waiters;
    }

    // Returns the completion source to wait on, or null when the slot changed and must be read again.
    private static TaskCompletionSource? PlanWaiters(InvocationPlan plan, PlanPreparation preparing)
    {
        if (preparing.Waiters is { } existing) return existing;
        var waiting = new PlanPreparation(preparing.IsByInvocation, new TaskCompletionSource(TaskCreationOptions.RunContinuationsAsynchronously));
        return ReferenceEquals(Interlocked.CompareExchange(ref plan.Supply, waiting, preparing), preparing) ? waiting.Waiters : null;
    }

    // A preparation the current flow itself is running would wait on itself: a VALUE-initiated one when
    // the flow is inside the owner's VALUE evaluation, an invocation-initiated one when the flow's
    // invocation frames contain the plan.
    private static bool IsReentrantPlanPreparation(InvocationPlan plan, PlanPreparation preparing)
    {
        if (!preparing.IsByInvocation) return plan.Owner.IsEvaluatingInCurrentFlow();
        for (var frame = PreparingInvocations.Value; frame is not null; frame = frame.Parent)
            if (ReferenceEquals(frame.Plan, plan)) return true;
        return false;
    }

    private static EvalResult<object> PlanSupplyOutcome(InvocationPlan plan, object final)
    {
        if (final is EvalError error) return error;
        if (final is ExceptionDispatchInfo exception)
        {
            if (plan.Caller.Budget.CarriedHostTermination(exception) is { } carried) return carried;
            exception.Throw();
        }
        return EvalResult<object>.Ok(final);
    }

    private static ResolvedArgumentAlgorithm[] BuiltinPlanArguments(IReadOnlyList<NeedCell> cells, IReadOnlyList<Expr?> sources)
    {
        var arguments = new ResolvedArgumentAlgorithm[cells.Count];
        for (var i = 0; i < arguments.Length; i++)
            arguments[i] = new ResolvedArgumentAlgorithm(cells[i]) { Source = sources[i] };
        return arguments;
    }

    // The prepared supply as the cells a user or family arm binds. A builtin-shaped supply cannot reach a
    // user arm (a plan's callee resolves identically on every execution); the conversion is defensive.
    // A supply an argument view prepared (S2) is read in either shape.
    private static IReadOnlyList<NeedCell> PlanCells(object prepared) => prepared switch
    {
        IReadOnlyList<NeedCell> cells => cells,
        SourcedPlanSupply sourced => sourced.Cells,
        ResolvedArgumentAlgorithm[] arguments => Array.ConvertAll(arguments, static argument => argument.Cell),
        _ => throw new InvalidOperationException($"Unexpected prepared plan supply '{prepared.GetType().Name}'."),
    };

    // The written slots of the prepared supply, parallel to PlanCells: the sources an argument view or a loop
    // setup recorded (S2), or the ones a builtin arm's argument records carry. A cell list prepared by a user
    // arm recorded none (null); its callee is no builtin, and only a builtin step reads a written slot.
    // Indexed, without LINQ (PERF-ORD-1).
    private static IReadOnlyList<Expr?>? PlanWrittenSources(object prepared)
    {
        switch (prepared)
        {
            case SourcedPlanSupply sourced:
                return sourced.Sources;
            case ResolvedArgumentAlgorithm[] arguments:
            {
                var sources = new Expr?[arguments.Length];
                for (var i = 0; i < sources.Length; i++)
                    sources[i] = arguments[i].Source;
                return sources;
            }
            case IReadOnlyList<NeedCell>:
                return null;
            default:
                throw new InvalidOperationException($"Unexpected prepared plan supply '{prepared.GetType().Name}'.");
        }
    }

    // The prepared supply as a builtin's arguments. A cell list prepared by a user arm cannot reach a
    // builtin arm; the conversion is defensive and records no written source (diagnostic identity only).
    // A supply an argument view prepared keeps its written sources (S2).
    private static IReadOnlyList<ResolvedArgumentAlgorithm> PlanBuiltinArguments(object prepared) => prepared switch
    {
        ResolvedArgumentAlgorithm[] arguments => arguments,
        SourcedPlanSupply sourced => BuiltinPlanArguments(sourced.Cells, sourced.Sources),
        IReadOnlyList<NeedCell> cells => cells.Select(static cell => new ResolvedArgumentAlgorithm(cell)).ToArray(),
        _ => throw new InvalidOperationException($"Unexpected prepared plan supply '{prepared.GetType().Name}'."),
    };

    /// <summary>
    /// The META receiver arm of a host-operation wrapper body in a test-seam run (<see cref="InvocationPlanTestSeam.MetaReceivers"/>). The receiver
    /// gets the wrapper's supplied cells, which are the transported originals. Their VALUE is NOT
    /// demanded.
    /// </summary>
    private static EvalResult<Result>? TryInvokeMetaReceiver(HostOperation hostOperation, IReadOnlyList<string> argNames, EvalCtx ctx)
    {
        if (ctx.Budget.PlanTestSeam is not { } seam
            || !seam.MetaReceivers.TryGetValue(hostOperation.Name, out var receiver))
            return null;
        var cells = new NeedCell?[argNames.Count];
        for (var i = 0; i < cells.Length; i++)
            cells[i] = ParameterNeedCell(argNames[i], ctx);
        // A receiver is TEST code that demands, projects and invokes the run's own cells and reads the
        // outcome as an exception where the run's host ended it. It therefore runs outside the run's
        // host-termination boundary (an asynchronous twin run carries those exceptions by value): what it
        // starts throws, exactly as it does on the synchronous route, and the boundary is restored when it
        // returns or throws. Production runs have no receiver.
        var carried = ctx.Budget.CarriesHostTermination;
        Result value;
        if (carried) ctx.Budget.CloseHostTerminationBoundary();
        try
        {
            value = receiver(cells);
        }
        finally
        {
            if (carried) ctx.Budget.OpenHostTerminationBoundary();
        }
        // A receiver can inspect a failed demand/invocation and return its own value. A reached
        // resource limit or cancellation still ends the run (NEED-09); the seam cannot absorb it.
        if (ctx.Budget.CheckContinuation() is { } terminal) return terminal;
        return NormalizeHostOperationValue(hostOperation, value, ctx.Budget, ctx.Observations?.StructuralTraversal);
    }

    /// <summary>A plan's prepared argument cells, in order (test observation of <see cref="InvocationPlan.PrepareSupply"/>).</summary>
    internal sealed record PreparedSupply(IReadOnlyList<NeedCell> Cells);

    // ── CallReference S1 diagnostics (Lean: invokeRequires…Message, callReference…Message) ─────────

    /// <summary><c>R.Invoke</c> without an argument list: the intrinsic is never a property read.</summary>
    internal const string InvokeRequiresArgumentListMessage =
        "`Invoke` is a call-reference operation, not a property: write `R.Invoke()`.";

    /// <summary>Text conversion (display) of a value that contains a call reference.</summary>
    internal const string CallReferenceHasNoTextMessage =
        "A call reference has no text: use a value computed from it, for example `R.Invoke()`.";

    /// <summary>A run result or another host-facing value that contains a call reference.</summary>
    internal const string CallReferenceLeavesRunMessage =
        "A call reference cannot leave its run: return a value computed from it, for example `R.Invoke()`.";

    /// <summary><c>x.Invoke()</c> whose receiver VALUE is not a call reference.</summary>
    internal static string InvokeRequiresCallReferenceMessage(Result value)
        => $"`Invoke` requires a call reference, got {DescribeOperand(value)}";

    // ── CallReference S2 diagnostics (Lean: arguments…Message, argumentView…Message) ─────────────

    /// <summary><c>R.Arguments(…)</c>: the view is a property of the reference, never an operation.</summary>
    internal const string ArgumentsIsPropertyMessage =
        "`Arguments` is a call-reference property, not an operation: write `R.Arguments`.";

    /// <summary><c>x.Arguments</c> whose receiver VALUE is not a call reference.</summary>
    internal static string ArgumentsRequiresCallReferenceMessage(Result value)
        => $"`Arguments` requires a call reference, got {DescribeOperand(value)}";

    /// <summary>A spread that would open an argument view into values.</summary>
    internal const string ArgumentViewSpreadMessage =
        "An argument view spreads only into an argument list, as `F(R.Arguments*)`; select its values with `R.Arguments[i]`.";

    /// <summary>A collection builtin other than <c>count</c>, <c>first</c> and <c>last</c> over an argument view.</summary>
    internal static string ArgumentViewUnsupportedMessage(string builtinName)
        => $"To use an argument view with `{builtinName}`, unpack its positions into a list first, for example with `*items = R.Arguments`.";

    /// <summary>
    /// Whether <paramref name="value"/> CONTAINS a call reference at any depth of its sequence and list
    /// structure, for one of SEVERAL values classified together, which may share structure. Iterative and
    /// DAG-safe: each shared structure node is expanded once, and a call reference is a leaf — its plan,
    /// cells and context are never followed. Lean: <c>Result.containsCallRef</c>.
    /// <paramref name="completed"/> holds completed presence verdicts by reference
    /// identity. A fully inspected structure is clean; finding a reference proves its open ancestors
    /// forbidden, never clean. Completed clean prefixes remain reusable even when a later sibling is
    /// forbidden. Both verdicts are reused across roots (the root-property observation snapshot).
    /// </summary>
    internal static bool ContainsCallReference(Result value, Dictionary<Result, bool> completed)
        => ScanForCallReference(value, budget: null, ScanBudgetUse.None, observations: null, completed, out _, out _);

    /// <summary>
    /// The HOST-ARGUMENT boundary (CallReference S1, J4; charged since SEC-01-FU): the
    /// call-reference scan (<see cref="ScanForCallReference"/>) of one host-operation argument, charged to the run as
    /// structural work. Unlike the once-per-run result export, this scan repeats for EVERY host call, so a
    /// program passing one large nested value to many calls re-walked it uncharged and uncancellably per
    /// call. Each nested structure now costs one unit per slot plus one for the structure (the unit of
    /// <c>Result.AdmitHostOperationValue</c>; the top-level value's own slots are free, so flat and scalar
    /// arguments charge nothing), flushed through <see cref="EvaluationBudget.TryChargeStructuralWork"/> —
    /// which observes cancellation — whenever 256 units are pending and at the end. A refused charge is the
    /// run's terminal limit error; a contained reference stays the ordinary <c>TypeMismatch</c>.
    /// Indexed continuation frames retain only open ancestors, and the depth-first scan charges
    /// only inspected slots and completed nested verdicts, including empty structures, never an
    /// untouched suffix. Memoized structures are not scanned or completed again.
    /// </summary>
    internal static EvalError? HostArgumentBoundaryError(
        Result value,
        EvaluationBudget budget,
        ValueTraversalObservations? observations)
    {
        var found = ScanForCallReference(value, budget, ScanBudgetUse.ChargeStructuralWork, observations, completed: null, out var limit, out _);
        return limit ?? (found ? new EvalError.TypeMismatch(CallReferenceLeavesRunMessage) : null);
    }

    /// <summary>How <see cref="ScanForCallReference"/> uses the run budget it is given.</summary>
    private enum ScanBudgetUse : byte
    {
        /// <summary>No budget: the context-free snapshot predicate <see cref="ContainsCallReference(Result, Dictionary{Result, bool})"/>.</summary>
        None,

        /// <summary>The host-argument boundary: nested structure work is charged (<see cref="HostArgumentBoundaryError"/>).</summary>
        ChargeStructuralWork,

        /// <summary>The run-result export: nothing is charged, cancellation is observed (<see cref="RunExportBoundaryError"/>).</summary>
        ObserveCancellation,
    }

    /// <summary>
    /// THE BOUNDED SHALLOW PROBE (SEC-01-FU3, an implementation-only allocation refinement). In the
    /// uncharged single-scan mode (<see cref="ScanBudgetUse.ObserveCancellation"/>, the run-result export),
    /// a nested structure of at most this many slots is
    /// inspected in place, left to right, instead of being registered in the expanded-node memo and
    /// suspended as a frame. A leaf-only one is completed there — never memoized, so each further
    /// reference to it re-inspects at most this many slots. The probe stops at its first structural
    /// item: the containing structure is then memoized and entered as a frame resuming at that item, so its leaf
    /// prefix is not inspected twice in one visit, and the probe never recurses. The stopping structural
    /// slot is inspected again by the resumed frame, and BOTH reads count as work. A memo hit after a probe
    /// re-inspects at most this many slots. So every edge of the distinct value graph costs at
    /// most a fixed number of inspections, shared structures that hold structures stay memoized, and
    /// wider leaf-only structures stay memoized too: the walk stays linear in the distinct graph's
    /// slots up to this fixed factor and never unfolds paths. Measured (Release, in-process A/B, 5,000
    /// nested structures): distinct leaf-only structures of 2–8 slots no longer allocate the memo's
    /// ~320 KB and scan 2.4–3.3× faster; the worst case, one 8-slot leaf-only structure referenced 5,000
    /// times, costs about 30 ns more per reference than a memo hit (≈2.8× that walk; ≈1.6× for a pair),
    /// still allocation-free. A wider limit would re-inspect more per reference for structures the memo
    /// already serves well.
    /// </summary>
    internal const int ShallowProbeMaxItems = 8;

    /// <summary>
    /// The one call-reference scan (Lean <c>Result.containsCallRef</c>). With
    /// <see cref="ScanBudgetUse.ChargeStructuralWork"/> it charges nested structure work to
    /// <paramref name="budget"/> (<see cref="HostArgumentBoundaryError"/>), and a refused charge stops the
    /// scan with <paramref name="limit"/> set; with <see cref="ScanBudgetUse.ObserveCancellation"/> it charges
    /// nothing and observes the run's cancellation whenever at least
    /// <see cref="Result.ValueSemanticComparer.UnitsPerCharge"/> slots were inspected since the last
    /// checkpoint (<see cref="RunExportBoundaryError"/>). A non-null <paramref name="completed"/> is the
    /// cross-scan memo of <see cref="ContainsCallReference(Result, Dictionary{Result, bool})"/>. The
    /// uncharged single-scan mode probes shallow structures in place (<see cref="ShallowProbeMaxItems"/>).
    /// On a run-export refusal, <paramref name="exportedItemIndex"/> identifies the root structure's item
    /// containing the first reference, from the scan's existing continuation path; otherwise it is -1.
    /// </summary>
    private static bool ScanForCallReference(
        Result value,
        EvaluationBudget? budget,
        ScanBudgetUse budgetUse,
        ValueTraversalObservations? observations,
        Dictionary<Result, bool>? completed,
        out EvalError? limit,
        out int exportedItemIndex)
    {
        limit = null;
        exportedItemIndex = -1;
        var exporting = budgetUse == ScanBudgetUse.ObserveCancellation;
        if (exporting)
            observations?.RecordRunExportScan();
        if (StructureItemsOf(value) is not { } items)
            return value is Result.CallReference;
        if (completed is not null && completed.TryGetValue(value, out var cached))
            return cached;

        // The bounded shallow probe (SEC-01-FU3): only the uncharged single-scan mode (the run export) uses it. The
        // charged host-argument scan bills each memoized structure once, and the snapshot memo records
        // verdicts per structure, so both keep the plain memoized walk. Every caller pairs the modes with the memo
        // the same way (the snapshot predicate always passes one, the two boundaries never do), so the run export is
        // exactly the mode without a charge or a memo.
        var probeShallow = exporting;

        // Indexed continuations keep pending storage proportional to depth, never to the
        // number of sibling structures. Flat values need neither a memo nor a stack, and
        // indexing avoids a boxed enumerator.
        Stack<(Result Node, int Next)>? pending = null;
        HashSet<Result>? expanded = null;
        var current = value;
        var next = 0;
        var isRoot = true;
        var units = 0;
        var uncheckedSlots = 0;
        while (true)
        {
            var segmentStart = next;
            var probedSlots = 0;
            var found = false;
            IReadOnlyList<Result>? descend = null;
            Result? descendNode = null;
            var descendFrom = 0;
            while (next < items.Count)
            {
                var item = items[next++];
                if (item is Result.CallReference)
                {
                    found = true;
                    break;
                }

                if (StructureItemsOf(item) is not { } nestedItems)
                    continue;

                if (completed is not null && completed.TryGetValue(item, out var nestedVerdict))
                {
                    if (!nestedVerdict)
                        continue;
                    found = true;
                    break;
                }

                var leafPrefix = 0;
                var nestedCount = 0;
                if (probeShallow && (nestedCount = nestedItems.Count) <= ShallowProbeMaxItems)
                {
                    // Its leading leaves are inspected in place, in order; a structural item ends the
                    // probe and the frame resumes there. Count that stopping read as well as its later
                    // frame read, while the completed leaf prefix is never inspected twice in one visit.
                    leafPrefix = LeafPrefixLength(nestedItems, nestedCount, out var nestedReference);
                    probedSlots += leafPrefix + (!nestedReference && leafPrefix < nestedCount ? 1 : 0);
                    if (exporting)
                    {
                        if (!nestedReference && leafPrefix == nestedCount)
                            observations?.RecordRunExportScanProbedStructure();
                        // EVERY probe adds work, including one that falls back to an already memoized
                        // structure. Check progress before that memo hit can continue this wide frame.
                        var inspected = next - segmentStart + probedSlots;
                        if (uncheckedSlots + inspected >= Result.ValueSemanticComparer.UnitsPerCharge)
                        {
                            observations?.RecordRunExportScanSlots(inspected);
                            segmentStart = next;
                            probedSlots = 0;
                            uncheckedSlots = 0;
                            observations?.RecordRunExportScanCancellationCheckpoint();
                            budget!.ObserveCancellation();
                        }
                    }

                    if (nestedReference)
                    {
                        found = true;
                        break;
                    }

                    if (leafPrefix == nestedCount)
                        continue;
                }

                if ((expanded ??= new HashSet<Result>(ReferenceEqualityComparer.Instance)).Add(item))
                {
                    if (exporting)
                        observations?.RecordRunExportScanMemoRegistration();
                    descend = nestedItems;
                    descendNode = item;
                    descendFrom = leafPrefix;
                    break;
                }
            }

            if (exporting)
            {
                var inspected = next - segmentStart + probedSlots;
                observations?.RecordRunExportScanSlots(inspected);
                // A cancellation checkpoint per block of inspected slots, never a charge: the
                // export scan runs once, after evaluation, over a value the run already paid for.
                uncheckedSlots += inspected;
                if (uncheckedSlots >= Result.ValueSemanticComparer.UnitsPerCharge)
                {
                    uncheckedSlots = 0;
                    observations?.RecordRunExportScanCancellationCheckpoint();
                    budget!.ObserveCancellation();
                }
            }
            else if (budgetUse == ScanBudgetUse.ChargeStructuralWork && !isRoot)
            {
                units += next - segmentStart;
                // Finding a reference completes every open nested verdict. Otherwise only
                // a fully scanned frame completes. Never charge an untouched sibling/suffix.
                if (found)
                    units += pending!.Count;
                else if (descend is null)
                    units++;
            }

            var done = found || (descend is null && (pending is null || pending.Count == 0));
            if (units > 0 && (done || units >= Result.ValueSemanticComparer.UnitsPerCharge))
            {
                observations?.RecordStructuralWorkCharge(units);
                limit = budget!.TryChargeStructuralWork(units);
                units = 0;
                if (limit is not null)
                    return false;
            }

            if (completed is not null)
            {
                if (found)
                {
                    // Only the active path contains this reference. Earlier completed siblings
                    // keep their clean verdict; unvisited suffixes acquire no verdict at all.
                    completed[current] = true;
                    if (pending is not null)
                    {
                        foreach (var ancestor in pending)
                            completed[ancestor.Node] = true;
                    }
                }
                else if (descend is null)
                    completed[current] = false;
            }

            if (done)
            {
                if (found && exporting)
                {
                    exportedItemIndex = next - 1;
                    // Stack enumeration ends at the root frame. Reuse that frame's current item
                    // instead of rescanning each row (which would unfold sharing between rows).
                    if (pending is not null)
                        foreach (var ancestor in pending)
                            exportedItemIndex = ancestor.Next - 1;
                }

                return found;
            }

            if (descend is not null)
            {
                (pending ??= new()).Push((current, next));
                if (exporting)
                    observations?.RecordRunExportScanPendingFrames(pending.Count);
                else
                    observations?.RecordCallReferenceScanPendingFrames(pending.Count);
                items = descend;
                current = descendNode!;
                next = descendFrom;
                isRoot = false;
            }
            else
            {
                (current, next) = pending!.Pop();
                items = StructureItemsOf(current)!;
                isRoot = pending.Count == 0;
            }
        }

        static IReadOnlyList<Result>? StructureItemsOf(Result node) => node switch
        {
            Result.SequenceValue(var sequenceItems) => sequenceItems,
            Result.ListValue(var listItems) => listItems,
            _ => null,
        };

        // Length of the completed leaf prefix: up to the first structural item (exclusive), or through
        // the first call reference (inclusive, setting found), or every slot of a leaf-only structure.
        // On structural fallback the caller also counts the stopping slot that this probe inspected.
        static int LeafPrefixLength(IReadOnlyList<Result> nestedItems, int count, out bool found)
        {
            found = false;
            for (var i = 0; i < count; i++)
            {
                switch (nestedItems[i])
                {
                    case Result.CallReference:
                        found = true;
                        return i + 1;
                    case Result.SequenceValue or Result.ListValue:
                        return i;
                }
            }

            return count;
        }
    }

    /// <summary>
    /// THE RUN-RESULT EXPORT (CallReference S1, J4; SEC-01-FU2) of one value a run hands out, given the run's
    /// root context <paramref name="ctx"/>. THE RUN RESULT BOUNDARY: a call reference is run-scoped, so a value
    /// that contains one is refused wherever it would leave the language — a run result, a host-operation
    /// argument, a host-operation return value, display and formatting — and every reference-free value
    /// passes unchanged. Lean: <c>exportRunValue</c> (the run result).
    ///
    /// <para><b>Skipped when no reference can exist.</b> A <see cref="Result.CallReference"/> (a reference or
    /// its argument view) is constructed only from an <see cref="InvocationPlan"/>, and a plan is allocated
    /// only in a run that RETAINS plans (<see cref="SupplyCell"/> under
    /// <see cref="EvaluationBudget.RetainsInvocationPlans"/>: the J7 gate or a test seam, decided once before
    /// evaluation and never switched off). No reference enters a run from outside: every run result,
    /// host-operation argument refuses one, a host-operation return holding one is a host
    /// contract violation (<c>Result.AdmitHostOperationValue</c> throws), the property cache is keyed by run,
    /// and hosts cannot construct one. So a run that does not retain plans holds no reference anywhere, and
    /// its result is exported as is, with no traversal. Every retaining run — META-capable programs,
    /// programs with a deferred module region, test seams — keeps the full scan.</para>
    ///
    /// <para><b>Charging and cancellation.</b> The export scan runs ONCE, after evaluation, over a value the
    /// run already built and paid for (the memo bounds the walk by distinct nodes and their slots, plus at
    /// most <see cref="ShallowProbeMaxItems"/> re-inspected slots per reference to a probed shallow
    /// structure), so it charges no step or structural work: a successful run never fails merely because
    /// its result was inspected. Unlike the per-host-call argument scan (<see cref="HostArgumentBoundaryError"/>,
    /// charged), it observes cancellation once at least <see cref="Result.ValueSemanticComparer.UnitsPerCharge"/>
    /// slots were inspected, at segment boundaries and after EVERY shallow probe, including one that
    /// falls back to a memo hit. A segment adds at most one admitted collection's slots
    /// (<see cref="EvaluationLimits.MaxCollectionItems"/>) plus one probe to the previously unchecked
    /// (fewer than <see cref="Result.ValueSemanticComparer.UnitsPerCharge"/>) slots. It throws
    /// the run token's <see cref="OperationCanceledException"/> — the outcome of the
    /// completion-boundary check that follows the export, only sooner.</para>
    /// </summary>
    private static EvalError? RunExportBoundaryError(Result value, EvalCtx ctx, out int exportedItemIndex)
    {
        exportedItemIndex = -1;
        if (!ctx.Budget.RetainsInvocationPlans)
        {
            ctx.Observations?.StructuralTraversal?.RecordRunExportScanSkipped();
            return null;
        }

        return ScanForCallReference(value, ctx.Budget, ScanBudgetUse.ObserveCancellation,
                ctx.Observations?.StructuralTraversal, completed: null, out _, out exportedItemIndex)
            ? new EvalError.TypeMismatch(CallReferenceLeavesRunMessage)
            : null;
    }

    /// <summary>
    /// The run result boundary applied to a run's counted outcome (<see cref="RunExportBoundaryError"/>),
    /// positioned at the written construct that exports the value (<see cref="RunExportSite"/>).
    /// </summary>
    internal static EvalResult<CountedResult> ExportRunValue(EvalResult<CountedResult> result, Expr? exported, EvalCtx ctx)
    {
        // The run's output is materialized first (lazy collections, issue #204): the synchronous
        // run is still active here; the asynchronous twin has done it inside its boundary.
        result = MaterializeRunOutput(result, ctx);
        return result.IsOk && RunExportBoundaryError(result.Value.Value, ctx, out var exportedItemIndex) is { } refused
            ? refused with { Span = RunExportSite(exported, result.Value.Value, exportedItemIndex) }
            : result;
    }

    /// <summary>
    /// The run result boundary applied to a run's value outcome (<see cref="RunExportBoundaryError"/>),
    /// positioned at the written construct that exports the value (<see cref="RunExportSite"/>).
    /// </summary>
    internal static EvalResult<Result> ExportRunValue(EvalResult<Result> result, Expr? exported, EvalCtx ctx)
    {
        // Materialized first (issue #204) — see the counted overload.
        result = MaterializeRunOutput(result, ctx);
        return result.IsOk && RunExportBoundaryError(result.Value, ctx, out var exportedItemIndex) is { } refused
            ? refused with { Span = RunExportSite(exported, result.Value, exportedItemIndex) }
            : result;
    }

    /// <summary>
    /// The run result boundary applied to a run's output AND its named top-level properties: all leave the
    /// run, so all are checked (<see cref="RunExportBoundaryError"/>), the output first and then the
    /// properties in request order. An output refusal is positioned like any run result
    /// (<see cref="RunExportSite"/>); a property refusal at the root's written declaration of that name in
    /// <paramref name="topLevelPropertyNames"/> (<see cref="Property.FirstDeclarationSpan"/>,
    /// the property's export site), falling back to the exported root's existing span when its imported
    /// or host-built declaration has none.
    /// </summary>
    internal static EvalResult<CountedRootProgramResult> ExportRunValue(
        EvalResult<CountedRootProgramResult> result, Expr? exported, IReadOnlyList<string>? topLevelPropertyNames, EvalCtx ctx)
    {
        if (!result.IsOk)
            return result;
        if (RunExportBoundaryError(result.Value.Output.Value, ctx, out var exportedItemIndex) is { } refusedOutput)
            return refusedOutput with { Span = RunExportSite(exported, result.Value.Output.Value, exportedItemIndex) };

        var properties = result.Value.TopLevelProperties;
        for (var i = 0; i < properties.Count; i++)
        {
            if (properties[i] is { } property && RunExportBoundaryError(property.Value, ctx, out _) is { } refusedProperty)
            {
                return refusedProperty with
                {
                    Span = TopLevelPropertyExportSite(exported, topLevelPropertyNames is null ? null : topLevelPropertyNames[i]),
                };
            }
        }

        return result;
    }

    /// <summary>
    /// THE EXPORT SITE of a refused run result (CR-6 positioning, 2026-11-10; C#-only diagnostics, Lean
    /// errors carry no location): the WRITTEN construct whose value leaves the run, decided only after the
    /// refusal, from the exported tree, the refused value and the scan's offending root item — evaluation
    /// is never repeated and no span is invented. An absent row span falls back only to the exported
    /// root's existing span (for example, a directly evaluated import view's local import site).
    /// <list type="bullet">
    ///   <item>A non-program root expression exports its own value: its span.</item>
    ///   <item>A program root with ONE output row exports that row's value: the row's span, whatever the
    ///   row is (a spread, a list, a sequence, a lifted call).</item>
    ///   <item>A program root with several rows, none of them a spread, whose value is a sequence with one
    ///   item per row (each surface row supplies exactly one item, Q-26): the span of the FIRST row, left
    ///   to right, whose item contains a reference.</item>
    ///   <item>Otherwise (a spread row among several, or an item count that does not match the rows) no
    ///   single row can be named from the value, so the refusal is positioned at the output as a whole —
    ///   the hull of the output rows — when every row has a span, else the exported root's existing span.</item>
    /// </list>
    /// The one DAG-safe export scan supplies the offending root item; no value is scanned again.
    /// </summary>
    private static SourceSpan? RunExportSite(Expr? exported, Result value, int exportedItemIndex)
    {
        if (exported is not Expr.AlgorithmExpr(var root))
            return exported?.Span;

        var rows = root.Output;
        if (rows.Count == 0)
            return exported.Span;
        if (rows.Count == 1)
            return rows[0].Span ?? exported.Span;

        var spreadFree = true;
        foreach (var row in rows)
        {
            if (row is Expr.SequenceSpread)
            {
                spreadFree = false;
                break;
            }
        }

        if (spreadFree && value is Result.SequenceValue(var items) && items.Count == rows.Count
            && exportedItemIndex >= 0 && exportedItemIndex < rows.Count)
            return rows[exportedItemIndex].Span ?? exported.Span;

        SourceSpan? hull = null;
        foreach (var row in rows)
        {
            if (row.Span is not { } rowSpan)
                return exported.Span;
            hull = hull is { } soFar ? soFar.Union(rowSpan) : rowSpan;
        }

        return hull;
    }

    /// <summary>
    /// The export site of a refused named top-level property (<see cref="ExportRunValue(EvalResult{CountedRootProgramResult}, Expr?, IReadOnlyList{string}?, EvalCtx)"/>):
    /// the program root's written declaration of that property, read through the ONE optional-anchor
    /// reader <see cref="Property.FirstDeclarationSpan"/>; the root expression's existing span when
    /// its declaration has none (an import view); absent when neither location is carried.
    /// </summary>
    private static SourceSpan? TopLevelPropertyExportSite(Expr? exported, string? topLevelPropertyName)
    {
        if (exported is not Expr.AlgorithmExpr(var root) || topLevelPropertyName is null)
            return null;
        foreach (var property in root.Properties)
        {
            if (property.Name == topLevelPropertyName)
                return property.FirstDeclarationSpan ?? exported.Span;
        }

        return null;
    }

    // ── J7: the program gate of invocation-plan retention ──────────────────────────────────────────

    /// <summary>
    /// The J7 fact of <paramref name="expr"/> exactly as a run's admission decides it: the structural
    /// preflight's walk over the program, testing every node it visits with
    /// <see cref="AstStructuralPreflight.MayCaptureCalls"/> (the run itself takes the fact from its own
    /// preflight, <see cref="PrepareAdmittedRun"/>, with no second traversal). A tree the preflight refuses
    /// never runs; it is reported as possibly capturing (the conservative answer).
    /// </summary>
    internal static bool ProgramMayCaptureCalls(Expr expr)
        => AstStructuralPreflight.CheckAdmittedProgram(
                expr, EvaluationLimits.MaxSupportedAstDepth, AstConsumerProfile.EvaluatorIterativeJoinSpines, out var facts) is not null
            || facts.MayCaptureCalls;
}
