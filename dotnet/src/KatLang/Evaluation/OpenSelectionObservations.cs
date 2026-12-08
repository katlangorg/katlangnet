using System.Runtime.CompilerServices;
using KatLang.Evaluation;

namespace KatLang;

/// <summary>Where a consumed <c>open</c> selection was consumed (<see cref="OpenSelectionObservations"/>).</summary>
internal enum OpenSelectionSite : byte
{
    /// <summary>
    /// The CALLABLE projection of a supplied written NAME (<c>Evaluator.ProjectSuspendedCallable</c>; Lean
    /// <c>EvalBody.projectNeedWritten</c>'s name arm): the selection is consumed in the context the cell recorded.
    /// </summary>
    SuppliedName,

    /// <summary>
    /// The CALLEE NAME of a supplied link's receiver call (<c>A = Sel(1).Algorithm</c>: <c>Sel</c>), resolved by the
    /// receiver cell's VALUE execution (<c>Evaluator.EvalPlannedCallCounted</c> over a receiver
    /// <see cref="OpenSelectionObservations.NoteLinkReceiver"/> registered; Lean <c>NeedPlan.executeAlong</c>'s callee
    /// phase over the receiver cell <c>NeedLink.receiverCell</c> allocates and demands at once).
    /// </summary>
    LinkReceiverCallee,

    /// <summary>
    /// The CALLEE NAME of a PLANNED <c>.Algorithm</c> invocation's written receiver call (<c>Mk(k).Algorithm(5)</c> or
    /// <c>(Mk(k).Algorithm)(5)</c>: <c>Mk</c>), resolved by the plan's retained receiver cell's VALUE — the ordinary
    /// invocation receiver read (<c>Evaluator.EvalInvocationReceiver</c> over an
    /// <c>Evaluator.InvocationReceiverSuspension</c> <see cref="OpenSelectionObservations.NoteInvocationReceiver"/>
    /// registered; Lean <c>EvalBody.invocationReceiverValue</c> over the cell <c>NeedLink.receiverCell</c> allocates with
    /// the role <c>NeedInvocationRole.receiver</c> and demands at once). Since December 2026 also a receiver that is a
    /// written NAME (<c>R.Algorithm(5)</c>: <c>R</c>, consumed twice by that read — its identity, then its value) and a
    /// DOTTED CALL from a written head (<c>Box.Mk(k).Algorithm(5)</c>: <c>Box</c>, consumed once inside the receiver's dot
    /// carrier; <see cref="OpenSelectionObservations.InvocationReceiverHead"/>).
    /// </summary>
    InvocationReceiver,

    /// <summary>
    /// The HEAD NAME of a supplied link's dotted receiver (<c>A = Box.Mk(0).Algorithm</c>: <c>Box</c>), resolved by the
    /// receiver plan's route (<c>Evaluator.ComputePlanRoute</c> over a receiver
    /// <see cref="OpenSelectionObservations.NoteLinkReceiver"/> registered; Lean <c>classifyPlanRouteWith</c>'s receiver
    /// resolution, the first step of the VALUE of the receiver cell <c>NeedLink.receiverCell</c> allocates and demands at
    /// once). Since December 2026 also a head reached through argumentless edges (<c>Lib.Box.Mk(0)</c>: <c>Lib</c>,
    /// <see cref="OpenSelectionObservations.HeadNameOf"/>). A member route resolves the head once more when it executes
    /// (<see cref="ReceiverHeadRepeat"/>).
    /// </summary>
    ReceiverHead,

    /// <summary>
    /// The HEAD NAME of a supplied link's dotted receiver that its MEMBER ROUTE's execution resolves AGAIN (ledger R-1, the
    /// held member call; owner decision 2026-12-05): right after the route's classification
    /// (<see cref="ReceiverHead"/>), the receiver cell's VALUE execution selects the member path again in its callee phase
    /// (<c>Evaluator.ResolvePlannedMember</c>; Lean <c>NeedPlan.executeAlong</c> → <c>NeedPlan.calleeAlong</c> →
    /// <c>resolveCalleeAlg</c>), at the same receiver ordinal. Compared with Lean's <c>openReceiverHeadRepeats</c>.
    /// </summary>
    ReceiverHeadRepeat,

    /// <summary>
    /// The CALLEE NAME of a PLAIN supplied call's plan — an <c>Evaluator.InvocationPlan</c> over a call of a written name that
    /// is no supplied link's receiver (<c>G(k)</c> in <c>Pick(G(k), H(k))</c>: <c>G</c>) — resolved by the plan's VALUE
    /// execution (<c>Evaluator.EvalPlannedCallCounted</c>; Lean <c>NeedPlan.executeAlong</c>'s callee phase, the first
    /// consuming step after the cell's VALUE began). Such a cell is demanded whenever its consumer needs it, so the order
    /// of these lookups is the DEMAND order, not the allocation order (December 2026; the host-parent differential observes
    /// Lean's with a breakpoint replay, <c>openPlainCallConsumptions</c>). An <c>Invoke()</c> execution is never attributed.
    /// </summary>
    PlainCallCallee,

    /// <summary>
    /// The HEAD NAME of a PLAIN supplied dotted plan's route — an <c>Evaluator.InvocationPlan</c> over an argument-bearing dot
    /// edge whose receiver path starts from a written name and that is no supplied link's receiver (<c>R.Algorithm(5)</c> in
    /// <c>Use(R.Algorithm(5))</c>: <c>R</c>; <c>Box.Mk(0)</c> in <c>Hold(Box.Mk(0))</c>: <c>Box</c>) — resolved by the route's
    /// classification (<c>Evaluator.ComputePlanRoute</c>; Lean <c>classifyPlanRouteWith</c>), which the plan's first
    /// route-dependent operation runs: its VALUE, <c>.Arguments</c>, <c>.Algorithm</c>, a loop's setup or an <c>Invoke()</c>.
    /// Ordered as the classifications ran (December 2026, <c>openPlainRouteConsumptions</c>). A planned invocation's name
    /// receiver is consumed here by the route and at <see cref="InvocationReceiver"/> by its later receiver read; a member
    /// route's head is consumed again by each execution (<see cref="PlainRouteRepeat"/>).
    /// </summary>
    PlainRouteHead,

    /// <summary>
    /// The HEAD NAME of a PLAIN supplied dotted plan on the MEMBER ROUTE that EACH EXECUTION resolves again (ledger R-1, the
    /// held member call; owner decision 2026-12-05): its VALUE and every <c>Invoke()</c> select the member path anew in the
    /// plan's own context, under the access state of that execution (<c>Evaluator.ResolvePlannedMember</c>; Lean
    /// <c>NeedPlan.executeAlong</c> → <c>NeedPlan.calleeAlong</c> → <c>resolveCalleeAlg</c>), at the plan's plain ordinal
    /// (<see cref="OpenSelectionObservations.PlainPlanOrdinal"/>), once per execution. Recorded and counted. Each execution's
    /// DECISION is compared (December 2026): the host-parent differential's held plan events give, in order, the route's
    /// classification, every execution's selection and the callee cell's projection, each with its attachment, verdict and
    /// publications (<see cref="EvaluationObservations.PlannedMemberSelected"/>,
    /// <see cref="EvaluationObservations.SuppliedPathProjected"/>), against breakpoint replays of the Lean run
    /// (<c>heldPlanEvents</c>), and one execution event stands for each of these consumptions. Since 2026-12-08 its evidence is
    /// compared at that event too (<c>heldPlanConsumptions</c>: the test harness joins each event to the consumption its own
    /// lookup recorded).
    /// </summary>
    PlainRouteRepeat,

    /// <summary>
    /// The CALLEE NAME that ONE <c>Invoke()</c> EXECUTION of a plan reads afresh (December 2026): the written callee of a call
    /// plan (<c>G</c> in <c>Twice(G(k))</c> with <c>Twice(meta r) = r.Invoke() + r.Invoke()</c>) or the fallback of a dotted
    /// plan on the extension route (<c>F</c> in <c>V.F(k)</c>), looked up by the execution's callee phase in the plan's own
    /// context (<c>Evaluator.InvokePlan</c> → <c>Evaluator.EvalPlannedCallCounted</c>; Lean <c>NeedPlan.invoke</c> →
    /// <c>NeedPlan.executeAlong</c>'s callee phase). Every execution consumes it once, in execution order (each receives the
    /// next ordinal, <see cref="OpenSelectionObservations.InvokeExecutionOrdinal"/>), unlike the plan's route classification
    /// (<see cref="PlainRouteHead"/>, once), its memoized VALUE (<see cref="PlainCallCallee"/>, once) and its callee cell's
    /// memoized projection (<see cref="SuppliedName"/>, once). A member route's execution reads its receiver's HEAD again
    /// instead (<see cref="PlainRouteRepeat"/>, <see cref="ReceiverHeadRepeat"/>) and the <c>.Algorithm</c> route reads its
    /// callee cell.
    /// </summary>
    InvokeCallee,

    /// <summary>
    /// Every other consumer of the selection: any other callee or value lookup, a list element's call, another receiver head,
    /// an alias step.
    /// </summary>
    Other,
}

/// <summary>
/// One admitted <c>open</c>-target step of a consumed selection, as the replay meets it (ledger R-1, the
/// <c>open</c>-target rule; Lean <c>OpenAdmission</c>): the <c>open</c> whose frame its refusal carries
/// (<paramref name="Frame"/>, the occurrence's display name), the step's receiver as written and its member, the
/// member's exposure with its required parameter names, and the serials of the owner activations the access used,
/// in requirement order.
/// </summary>
internal sealed record ObservedOpenTargetStep(
    string Frame, string Receiver, string Member, PropertyExposure Exposure, IReadOnlyList<string> Required, IReadOnlyList<long> Serials)
{
    /// <summary>Equality over the step's text and the serials it read, in order.</summary>
    public bool Equals(ObservedOpenTargetStep? other)
        => other is not null && Frame == other.Frame && Receiver == other.Receiver && Member == other.Member
            && Exposure == other.Exposure && Required.SequenceEqual(other.Required) && Serials.SequenceEqual(other.Serials);

    public override int GetHashCode() => HashCode.Combine(Frame, Receiver, Member, Exposure);
}

/// <summary>
/// One consumed <c>open</c> selection inside a retained runtime-alias cell's computation (ledger R-1), recorded where
/// the consumption begins to note it (<c>Evaluator.AdmitOpenAccess</c>), before any note: where it was consumed
/// (<paramref name="Site"/>), the alias whose cell's computation consumed it (<paramref name="Record"/>, the name its reuse refusal
/// carries), the selected member's name, the providing <c>open</c>'s display name, the member's exposure with its
/// required names and the owner serials its admission uses, then <paramref name="Steps"/>: every admitted target step
/// the selection depended on, the earlier consulted levels' first, each REPEATED range of a remembered walk expanded
/// in place, each step under the frame of the occurrence that reached it. <paramref name="Noted"/> are the steps the
/// production replay then actually noted (<c>Evaluator.AdmitOpenTargetSteps</c>), in order — the whole list, or a
/// prefix ending at the refused step. <paramref name="TargetStepRefused"/> records a refusal at that step, including the
/// last step of a complete replay. <paramref name="LevelsResolved"/> and <paramref name="LevelsReused"/> count the
/// open levels the attributed lookup itself resolved and read from a level state's memo (null for
/// <see cref="OpenSelectionSite.Other"/>). <paramref name="Complete"/> is false when the observation's bound cut the
/// steps short. <paramref name="Receiver"/> is, at a receiver site, the ordinal of the consuming receiver among the
/// run's receivers of that site in allocation order — the supplied links' written-name call receivers
/// (<see cref="OpenSelectionSite.LinkReceiverCallee"/>) and dotted receivers (<see cref="OpenSelectionSite.ReceiverHead"/>
/// and <see cref="OpenSelectionSite.ReceiverHeadRepeat"/>, <see cref="OpenSelectionObservations.NoteLinkReceiver"/>), the
/// planned invocations' receivers (<see cref="OpenSelectionSite.InvocationReceiver"/>,
/// <see cref="OpenSelectionObservations.NoteInvocationReceiver"/>) — at a plain plan's site the ordinal of the consuming
/// plan among the plain plans in the order their attributed lookups began (<see cref="OpenSelectionSite.PlainCallCallee"/>,
/// <see cref="OpenSelectionSite.PlainRouteHead"/>, and each execution of a member route at
/// <see cref="OpenSelectionSite.PlainRouteRepeat"/>; <see cref="OpenSelectionObservations.PlainPlanOrdinal"/>), at the invoke
/// site the ordinal of the consuming <c>Invoke()</c>
/// execution among the run's attributed executions (<see cref="OpenSelectionSite.InvokeCallee"/>,
/// <see cref="OpenSelectionObservations.InvokeExecutionOrdinal"/>), and null elsewhere. <c>InvokeTick</c> records the
/// language tick counter immediately before this execution's named lookup.
/// </summary>
internal sealed record ObservedOpenSelection(
    OpenSelectionSite Site,
    string Record,
    string Name,
    string Provider,
    PropertyExposure Exposure,
    IReadOnlyList<string> Required,
    IReadOnlyList<long> MemberSerials,
    IReadOnlyList<ObservedOpenTargetStep> Steps,
    IReadOnlyList<ObservedOpenTargetStep> Noted,
    long? LevelsResolved,
    long? LevelsReused,
    bool Complete,
    int? Receiver = null,
    bool TargetStepRefused = false,
    long? InvokeTick = null);

/// <summary>
/// Passive, BOUNDED record of the <c>open</c> selections that retained runtime-alias cells' computations consume
/// (ledger R-1, the <c>open</c>-target rule), carried by <see cref="EvaluationObservations.OpenSelections"/>: the
/// ordered target evidence each consumption carries — replayed from the level states' memoized admissions, their
/// remembered ranges expanded — and the steps the production replay noted from it. The host-parent differential
/// compares the evidence of every consumption at a supplied name's projection, at a supplied link receiver's callee, at
/// a planned <c>.Algorithm</c> invocation's receiver, at a supplied link's dotted receiver's head and again at its member
/// route's execution, at a plain supplied call's callee, at a plain supplied dotted plan's route head and at each
/// <c>Invoke()</c> execution's callee with the Lean model's at the same occurrence (<c>HostParentDifferentialTests</c>;
/// <c>openConsumptions</c>, <c>openReceiverConsumptions</c>, <c>openInvocationReceiverConsumptions</c>,
/// <c>openReceiverHeadConsumptions</c>, <c>openReceiverHeadRepeats</c>, <c>openPlainCallConsumptions</c>,
/// <c>openPlainRouteConsumptions</c>, <c>openInvokeCalleeConsumptions</c>). A held plan's member-route executions
/// (<see cref="OpenSelectionSite.PlainRouteRepeat"/>) and its callee cell's projection are compared as held plan events
/// (<c>heldPlanEvents</c>), their evidence with them (<c>heldPlanConsumptions</c>, since 2026-12-08).
/// <para>Internal, test-only C# instrumentation, never language semantics. Created only by a test that asks for it:
/// an ordinary run, or an observed run without it, records nothing and allocates nothing. Recording never influences
/// evaluation — no demand, note, checkpoint or effect is added — and one instance belongs to one run; it is
/// synchronized so a run's asynchronous continuations may record from any thread. The snapshots keep the names,
/// counts, serials and receiver ordinals only. The receiver registries use weak keys. Each replay writes its
/// notes to its own entry. At most <see cref="MaxConsumptions"/> ordinals per receiver registry, as many consumptions,
/// and <see cref="MaxStepsPerConsumption"/> steps per list are kept. Exceeding a bound sets <see cref="Overflowed"/>.</para>
/// </summary>
internal sealed class OpenSelectionObservations(int maxConsumptions = 1024, int maxStepsPerConsumption = 4096)
{
    private readonly Lock gate = new();
    private readonly List<Entry> consumptions = [];
    private readonly Registry<Evaluator.InvocationPlan> linkReceivers = new();
    private readonly Registry<Evaluator.InvocationPlan> headReceivers = new();
    private readonly Registry<Evaluator.InvocationReceiverSuspension> invocationReceivers = new();
    private readonly Registry<Evaluator.InvocationPlan> plainPlans = new();
    private int unplannedReceivers;
    private int invokeExecutions;

    /// <summary>The bound on consumptions and, independently, on each receiver registry's ordinals.</summary>
    internal int MaxConsumptions { get; } = maxConsumptions;

    /// <summary>The most steps kept per consumption, for its evidence and for its notes alike.</summary>
    internal int MaxStepsPerConsumption { get; } = maxStepsPerConsumption;

    /// <summary>Whether a bound dropped a receiver ordinal, a consumption or a step.</summary>
    internal bool Overflowed
    {
        get
        {
            lock (gate)
                return overflowed;
        }
    }

    private bool overflowed;

    /// <summary>Every consumption kept, in the order the consumptions began, each a snapshot.</summary>
    internal IReadOnlyList<ObservedOpenSelection> Consumptions
    {
        get
        {
            lock (gate)
                return [.. consumptions.Select(static entry => entry.Snapshot())];
        }
    }

    /// <summary>
    /// The observed form of <paramref name="step"/> reached through <paramref name="occurrence"/> (the step itself, or
    /// the outermost remembered range being replayed): the occurrence's frame, the step's receiver and member.
    /// </summary>
    internal static ObservedOpenTargetStep StepOf(Evaluator.OpenTargetAdmission.Step step, Evaluator.OpenTargetAdmission occurrence)
        => new(occurrence.Open, Evaluator.OpenExprName(step.Edge.Target), step.Member.Name, step.Member.Exposure,
            [.. step.Member.RequiredAncestorParameters], [.. step.Serials]);

    /// <summary>
    /// A consuming lookup attributed to an observed site (<see cref="OpenSelectionSite.SuppliedName"/>,
    /// <see cref="OpenSelectionSite.LinkReceiverCallee"/>, <see cref="OpenSelectionSite.InvocationReceiver"/>,
    /// <see cref="OpenSelectionSite.ReceiverHead"/>, <see cref="OpenSelectionSite.ReceiverHeadRepeat"/>,
    /// <see cref="OpenSelectionSite.PlainCallCallee"/>, <see cref="OpenSelectionSite.PlainRouteHead"/>,
    /// <see cref="OpenSelectionSite.PlainRouteRepeat"/> or <see cref="OpenSelectionSite.InvokeCallee"/>): the run's open-level
    /// counts at its entry and, at a receiver, plain plan or invoke site, the receiver's ordinal among that site's registered
    /// receivers (<see cref="PlainPlanOrdinal"/> for a plain plan, <see cref="InvokeExecutionOrdinal"/> for an execution).
    /// </summary>
    internal sealed record AttributedLookup(OpenSelectionSite Site, long Resolved, long Reused, int? Receiver = null, long? InvokeTick = null);

    /// <summary>
    /// Registers the receiver cell a SUPPLIED <c>X.Algorithm</c> link has just allocated for its written, non-parameter
    /// receiver (<c>Evaluator.LinkSuspension</c>; Lean <c>NeedLink.receiverCell</c>): the link's channel demands it at
    /// once. Two receiver shapes contribute to the comparison, each with its own ordinals: a call of a written name
    /// (<see cref="OpenSelectionSite.LinkReceiverCallee"/>, <see cref="LinkReceiverOrdinal"/>) and an argument-bearing dot
    /// edge whose receiver path starts from a written name (<c>Box.Mk(0)</c>, <c>Lib.Box.Mk(0)</c>, <see cref="HeadNameOf"/>;
    /// <see cref="OpenSelectionSite.ReceiverHead"/>,
    /// <see cref="ReceiverHeadOrdinal"/>). A fresh plan for such a receiver gets its registry's next ordinal. A plain cell
    /// for such a receiver in a run that keeps no plans cannot be attributed, and is counted
    /// (<see cref="UnplannedLinkReceivers"/>) so that a comparison refuses the run.
    /// </summary>
    internal void NoteLinkReceiver(NeedCell receiver)
    {
        var dotted = receiver.Source is Expr.DotCall { Args: not null } edge && HeadNameOf(edge.Target) is not null;
        if (!dotted && receiver.Source is not Expr.Call { Function: Expr.Resolve })
            return;

        lock (gate)
        {
            if (receiver.Suspension is not Evaluator.InvocationPlan plan)
                unplannedReceivers++;
            else if (!(dotted ? headReceivers : linkReceivers).Register(plan, MaxConsumptions))
                overflowed = true;
        }
    }

    /// <summary>
    /// Registers the receiver cell a PLANNED <c>.Algorithm</c> invocation's callee link has just allocated for its written,
    /// non-parameter receiver (<c>Evaluator.LinkSuspension.InvocationReceiver</c>; Lean <c>NeedLink.supplyReceiver</c>, the
    /// role <c>NeedInvocationRole.receiver</c>): every channel that establishes it demands it at once. A receiver of one of the
    /// shapes <see cref="InvocationReceiverHead"/> names — a call of a written name (<c>Mk(k)</c> in <c>Mk(k).Algorithm(5)</c>),
    /// a written name, a dotted call from a written head — contributes to the comparison
    /// (<see cref="OpenSelectionSite.InvocationReceiver"/>); it gets the next ordinal (<see cref="InvocationReceiverOrdinal"/>).
    /// </summary>
    internal void NoteInvocationReceiver(Evaluator.InvocationReceiverSuspension receiver)
    {
        if (InvocationReceiverHead(receiver.Edge.Target) is null)
            return;

        lock (gate)
        {
            if (!invocationReceivers.Register(receiver, MaxConsumptions))
                overflowed = true;
        }
    }

    /// <summary>
    /// The written HEAD name of a receiver path: <paramref name="target"/> itself when it is a written name, or the name a chain of
    /// ARGUMENTLESS dot edges starts from (<c>Lib.Box</c>: <c>Lib</c>); null for every other receiver. The dot route resolves such a
    /// path head first (<c>Evaluator.ResolveDotReceiver</c>, Lean <c>resolveDotReceiver?</c>), so the head's lookup is the path's first
    /// consuming step.
    /// </summary>
    internal static string? HeadNameOf(Expr target)
    {
        while (target is Expr.DotCall { Args: null } edge)
            target = edge.Target;
        return target is Expr.Resolve(var name) ? name : null;
    }

    /// <summary>
    /// How a planned invocation's written receiver (<paramref name="target"/>, the receiver of its callee link <c>t.Algorithm</c>)
    /// consumes a name in the receiver cell's VALUE, or null for a receiver the comparison leaves out: a call of a written name
    /// (<c>Mk(k)</c>) consumes its callee's selection ONCE, in the receiver's own context; a written NAME (<c>R</c>) consumes its
    /// selection TWICE in that context — the receiver's identity resolution, then the receiver's value read
    /// (<c>Evaluator.EvalDotStringReceiverAlgOutput</c>; Lean <c>evalDotStringReceiverValue</c>); an argument-bearing DOTTED call
    /// whose path starts from a written name (<c>Box.Mk(k)</c>, <c>Lib.Box.Mk(k)</c>) has its carrier's identity and is
    /// evaluated inside its memberless dot carrier, one push below the receiver's context, and that evaluation's head lookup
    /// consumes the head's selection ONCE.
    /// </summary>
    internal static (string Name, int Lookups, bool ThroughCarrier)? InvocationReceiverHead(Expr target) => target switch
    {
        Expr.Call { Function: Expr.Resolve(var callee) } => (callee, 1, false),
        Expr.Resolve(var name) => (name, 2, false),
        Expr.DotCall { Args: not null } dotted when HeadNameOf(dotted.Target) is { } head => (head, 1, true),
        _ => null,
    };

    /// <summary>The ordinal of <paramref name="plan"/> among the registered link call receivers, or null when it is none.</summary>
    internal int? LinkReceiverOrdinal(Evaluator.InvocationPlan plan)
    {
        lock (gate)
            return linkReceivers.OrdinalOf(plan);
    }

    /// <summary>The ordinal of <paramref name="plan"/> among the registered dotted link receivers, or null when it is none.</summary>
    internal int? ReceiverHeadOrdinal(Evaluator.InvocationPlan plan)
    {
        lock (gate)
            return headReceivers.OrdinalOf(plan);
    }

    /// <summary>The ordinal of <paramref name="receiver"/> among the registered planned invocation receivers, or null.</summary>
    internal int? InvocationReceiverOrdinal(Evaluator.InvocationReceiverSuspension receiver)
    {
        lock (gate)
            return invocationReceivers.OrdinalOf(receiver);
    }

    /// <summary>
    /// The ordinal of a PLAIN supplied plan — one no supplied link's receiver registry holds — whose consuming lookup is
    /// about to be attributed (<see cref="OpenSelectionSite.PlainCallCallee"/>, <see cref="OpenSelectionSite.PlainRouteHead"/>,
    /// <see cref="OpenSelectionSite.PlainRouteRepeat"/>): registered by its first attribution, so ordinals follow the order those
    /// lookups began — the DEMAND order, which a plain supplied cell does not share with its allocation order. A plan
    /// attributed a second time keeps its ordinal: the comparison's normalization refuses that repeat at the two compared
    /// plain sites, and a member route's executions repeat it by design. Null, with <see cref="Overflowed"/> set, once the bound is
    /// reached.
    /// </summary>
    internal int? PlainPlanOrdinal(Evaluator.InvocationPlan plan)
    {
        lock (gate)
        {
            if (plainPlans.OrdinalOf(plan) is { } known)
                return known;
            if (plainPlans.Register(plan, MaxConsumptions))
                return plainPlans.OrdinalOf(plan);
            overflowed = true;
            return null;
        }
    }

    /// <summary>
    /// The ordinal of an <c>Invoke()</c> EXECUTION beginning its named callee lookup (<see cref="OpenSelectionSite.InvokeCallee"/>):
    /// every execution takes the next one, so the ordinals follow the order the executions began, and two executions of one
    /// plan never share one. Null, with <see cref="Overflowed"/> set, once <see cref="MaxConsumptions"/> executions were numbered.
    /// </summary>
    internal int? InvokeExecutionOrdinal()
    {
        lock (gate)
        {
            if (invokeExecutions < MaxConsumptions)
                return invokeExecutions++;
            overflowed = true;
            return null;
        }
    }

    /// <summary>The link receivers registered as plain cells outside an invocation plan (<see cref="NoteLinkReceiver"/>).</summary>
    internal int UnplannedLinkReceivers
    {
        get
        {
            lock (gate)
                return unplannedReceivers;
        }
    }

    /// <summary>
    /// Ordinals in registration order. A receiver registers at allocation and a plain plan at its first attributed
    /// lookup. Weak keys let a completed run release the cells. Callers hold the observer's gate.
    /// </summary>
    private sealed class Registry<TKey> where TKey : class
    {
        private readonly ConditionalWeakTable<TKey, StrongBox<int>> ordinals = new();
        private int count;

        internal bool Register(TKey key, int max)
        {
            if (count >= max)
                return false;
            ordinals.Add(key, new StrongBox<int>(count++));
            return true;
        }

        internal int? OrdinalOf(TKey key) => ordinals.TryGetValue(key, out var ordinal) ? ordinal.Value : null;
    }

    // ResolveAsync runs each synchronous resolution attempt wholly on one thread. Attempts on different
    // threads may overlap, so they cannot push and pop a single stack on the observer.
    private readonly Dictionary<int, AttributionScope> pending = [];

    // The open FLOW attributions (AttributeFlow), most recent last: keyed by their context's call-stack object, never by
    // a thread.
    private readonly List<AttributionScope> flows = [];

    /// <summary>
    /// Opens a scope in which the FIRST consumption of the selected member <paramref name="name"/> in the very context
    /// whose call stack is <paramref name="callStack"/>, on this thread, is attributed with <paramref name="lookup"/>
    /// (<see cref="TakeAttribution"/>). The caller runs, inside the scope, the ONE consuming law whose first consumption
    /// is that lookup (<c>Evaluator.ResolvePlannedCalleeObserved</c>: the callee law of a written name;
    /// <c>Evaluator.ResolvePlanReceiverObserved</c>: the receiver resolution of a dotted plan's route), so no production
    /// signature carries the observation; scopes nest, and disposing one restores the enclosing one.
    /// </summary>
    internal AttributionScope Attribute(AttributedLookup lookup, string name, object callStack)
    {
        lock (gate)
        {
            int thread = Environment.CurrentManagedThreadId;
            pending.TryGetValue(thread, out var enclosing);
            var scope = new AttributionScope(this, thread, enclosing, lookup, name, callStack);
            pending[thread] = scope;
            return scope;
        }
    }

    /// <summary>
    /// Opens a FLOW scope: the first consumption of the selected member <paramref name="name"/> in the very context whose
    /// call stack is <paramref name="callStack"/>, ON ANY THREAD, while the scope is open, is attributed with
    /// <paramref name="lookup"/> (<see cref="TakeAttribution"/>). For a computation that awaits between the scope and the
    /// consumption, so it may resume on another thread: a planned invocation's receiver read
    /// (<c>Evaluator.EvalAlgorithmReceiverObserved</c> and its async twin), whose first consuming step is the callee law
    /// of its written receiver call in its own context. The context's call-stack object identifies the scope, and only
    /// that computation runs in that context before its first lookup; nested flow scopes of one context and name are
    /// taken innermost first. The scope is taken <paramref name="lookups"/> times — twice for a NAME receiver, whose read
    /// consumes it for its identity and again for its value — and, with <paramref name="throughCarrier"/>, only in a
    /// context exactly ONE push below <paramref name="callStack"/> (<c>Evaluator.IsPushedOnce</c>): a dotted-call
    /// receiver is evaluated inside its memberless dot carrier, whose row looks the head up there. Disposing the scope
    /// closes it.
    /// </summary>
    internal AttributionScope AttributeFlow(AttributedLookup lookup, string name, object callStack, int lookups = 1, bool throughCarrier = false)
    {
        lock (gate)
        {
            var scope = new AttributionScope(this, thread: null, enclosing: null, lookup, name, callStack, lookups, throughCarrier);
            flows.Add(scope);
            return scope;
        }
    }

    /// <summary>
    /// The attribution of an open scope for a consumption of <paramref name="name"/> in the context whose call stack is
    /// <paramref name="callStack"/>. A lexical lookup takes one use at entry, first from this thread's scope
    /// (<see cref="Attribute"/>), then from the innermost matching flow scope (<see cref="AttributeFlow"/>).
    /// </summary>
    internal AttributedLookup? TakeAttribution(string name, object callStack)
    {
        lock (gate)
        {
            if (pending.TryGetValue(Environment.CurrentManagedThreadId, out var scope) && scope.Take(name, callStack) is { } taken)
                return taken;
            for (var index = flows.Count - 1; index >= 0; index--)
            {
                if (flows[index].Take(name, callStack) is { } flowTaken)
                    return flowTaken;
            }

            return null;
        }
    }

    /// <summary>
    /// A scope <see cref="Attribute"/> (on its thread) or <see cref="AttributeFlow"/> (<paramref name="thread"/> null)
    /// opened; disposing it restores the enclosing thread scope, or closes the flow scope.
    /// </summary>
    internal sealed class AttributionScope(OpenSelectionObservations observer, int? thread, AttributionScope? enclosing,
        AttributedLookup lookup, string name, object callStack, int lookups = 1, bool throughCarrier = false) : IDisposable
    {
        private int remaining = lookups;

        internal AttributedLookup? Take(string selected, object stack)
        {
            if (remaining == 0 || selected != name
                || !(throughCarrier ? Evaluator.IsPushedOnce(stack, callStack) : ReferenceEquals(stack, callStack)))
                return null;
            remaining--;
            return lookup;
        }

        public void Dispose()
        {
            lock (observer.gate)
            {
                if (thread is not { } owner)
                    observer.flows.Remove(this);
                else if (enclosing is null)
                    observer.pending.Remove(owner);
                else
                    observer.pending[owner] = enclosing;
            }
        }
    }

    /// <summary>
    /// Records one consumed selection, before its first note (<see cref="ObservedOpenSelection"/>), with the run's
    /// open-level counts at that moment. <paramref name="complete"/> is false when the caller's expansion stopped at
    /// <see cref="MaxStepsPerConsumption"/>.
    /// </summary>
    internal Entry? RecordConsumption(
        string record, Property member, string provider, IReadOnlyList<long>? memberSerials,
        List<ObservedOpenTargetStep> steps, bool complete, EvaluationObservations counts, AttributedLookup? lookup)
    {
        lock (gate)
        {
            if (consumptions.Count >= MaxConsumptions)
            {
                overflowed = true;
                return null;
            }

            if (!complete)
                overflowed = true;
            var entry = new Entry(this, lookup?.Site ?? OpenSelectionSite.Other, record, member, provider, [.. memberSerials ?? []], [.. steps],
                counts.OpenProviderLevelCount - lookup?.Resolved, counts.OpenLevelReuseCount - lookup?.Reused, complete, lookup?.Receiver, lookup?.InvokeTick);
            consumptions.Add(entry);
            return entry;
        }
    }

    internal sealed class Entry(
        OpenSelectionObservations observer, OpenSelectionSite site, string record, Property member, string provider, long[] memberSerials,
        ObservedOpenTargetStep[] steps, long? levelsResolved, long? levelsReused, bool complete, int? receiver, long? invokeTick)
    {
        private readonly string name = member.Name;
        private readonly PropertyExposure exposure = member.Exposure;
        private readonly string[] required = [.. member.RequiredAncestorParameters];

        private readonly List<ObservedOpenTargetStep> noted = [];
        private bool targetStepRefused;

        internal void RecordTargetRefusal()
        {
            lock (observer.gate)
                targetStepRefused = true;
        }

        internal void RecordNote(Evaluator.OpenTargetAdmission.Step step, Evaluator.OpenTargetAdmission occurrence)
        {
            lock (observer.gate)
            {
                if (noted.Count >= observer.MaxStepsPerConsumption)
                    observer.overflowed = true;
                else
                    noted.Add(StepOf(step, occurrence));
            }
        }

        internal ObservedOpenSelection Snapshot()
            => new(site, record, name, provider, exposure, required, memberSerials, steps, [.. noted],
                levelsResolved, levelsReused, complete, receiver, targetStepRefused, invokeTick);
    }
}
