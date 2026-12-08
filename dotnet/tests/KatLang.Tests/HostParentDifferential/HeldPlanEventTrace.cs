using KatLang.Evaluation;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

/// <summary>
/// THE HELD PLAN EVENTS (ledger R-1, the held member call, owner decision 2026-12-05; December 2026): the ordered decisions
/// one run makes about each HELD plan, a plain supplied dotted plan (an argument-bearing dot edge over a written head path,
/// <see cref="OpenSelectionObservations.HeadNameOf"/>, supplied in a context a retained cell marked, that is no supplied
/// link's receiver) on the member route or with no route. Each event is one of:
/// <list type="bullet">
/// <item><c>route</c>: its route's classification (<c>Evaluator.ComputePlanRoute</c>; Lean <c>classifyPlanRouteWith</c>);</item>
/// <item><c>exec</c>: an execution's selection of the member path again, its VALUE or an <c>Invoke()</c>
/// (<c>Evaluator.ResolvePlannedMember</c>; Lean <c>NeedPlan.calleeAlong</c> → <c>resolveCalleeAlg</c>), the decision C#
/// also records as <see cref="OpenSelectionSite.PlainRouteRepeat"/> when an <c>open</c> provides the head;</item>
/// <item><c>callee</c>: the CALLABLE projection of its callee cell (<c>Evaluator.ProjectSuspendedCallable</c>; Lean
/// <c>projectNeedWrittenAt</c>), which <c>.Algorithm</c> and a loop's setup make.</item>
/// </list>
/// Each is written <c>&lt;path&gt;#&lt;n&gt; &lt;kind&gt; &lt;attached|served&gt; &lt;verdict&gt; [&lt;name&gt;=&lt;count&gt;,…]</c>: the plan's path and
/// identity — its rank among the run's held plans in the order of their first events, so two plans of one path text stay
/// two (December 2026) — whether the run serves a detached evaluation (<see cref="EvaluationBudget.ServingDetached"/>; Lean
/// <c>CellRecords.serving</c>), the decision's verdict (<c>ok</c>, <c>refused &lt;member&gt;</c> for a <c>LocalOnlyProperty</c>
/// refusal, otherwise <c>error &lt;category&gt;</c>) and the zero-argument publications per binding name once the decision is
/// made. C# observes them through <see cref="EvaluationObservations.PlannedMemberSelected"/> and
/// <see cref="EvaluationObservations.SuppliedPathProjected"/> on the generic, optimized and suspending async routes, which
/// must agree (the async route without publications per name), and attributes each to its plan by reference: one
/// <see cref="Evaluator.InvocationPlan"/> per plan cell. Lean observes them with breakpoint replays
/// (<see cref="LeanDefinitions"/>), attributed to the CELL whose address the innermost enclosing evaluator call names, and
/// the generated artifact compares the two.
/// <para><b>The admission evidence of each event</b> (<c>heldPlanConsumptions</c>, December 2026). When an <c>open</c>
/// provides a held plan's head, each of its events consumes that selection: the route at
/// <see cref="OpenSelectionSite.PlainRouteHead"/>, each execution at <see cref="OpenSelectionSite.PlainRouteRepeat"/> and the
/// callee cell's projection at <see cref="OpenSelectionSite.Other"/>. The consumption an event's own lookup recorded is the
/// last one recorded before its callback (each callback closes a window; route and executions of one plan carry one plain
/// ordinal), and its evidence is written as <see cref="OpenConsumptionTrace"/> writes it, after the event's identity and
/// kind, in event order: <c>&lt;path&gt;#&lt;n&gt; &lt;kind&gt;|record|name|provider|exposure@reads|step;…</c>. Lean recomputes each
/// event's selection, state-free, in the event's own context.</para>
/// </summary>
public static class HeldPlanEventTrace
{
    /// <summary>One run's held plan events and the admission evidence of those that consumed an <c>open</c> selection.</summary>
    internal sealed record Trace(IReadOnlyList<string> Events, IReadOnlyList<string> Consumptions);

    /// <summary>The held plan events of <paramref name="hostCase"/>, required to be the same on every observed C# route.</summary>
    public static IReadOnlyList<string> Observe(HostParentCase hostCase) => ObserveTrace(hostCase.Id, hostCase.Program).Events;

    /// <summary>The held plan events and their admission evidence of <paramref name="hostCase"/> (see the type summary).</summary>
    internal static Trace ObserveTrace(HostParentCase hostCase) => ObserveTrace(hostCase.Id, hostCase.Program);

    /// <summary>The held plan events of <paramref name="program"/> (see the type summary); <paramref name="id"/> names it in a disagreement.</summary>
    internal static IReadOnlyList<string> Observe(string id, Expr program) => ObserveTrace(id, program).Events;

    /// <summary>
    /// The held plan events and their admission evidence of <paramref name="program"/>, required to be the same on the generic,
    /// optimized and suspending async routes (the async events without publications per name), each route's record checked
    /// (<see cref="Recorder.Violation"/>); <paramref name="id"/> names the program in a disagreement.
    /// </summary>
    internal static Trace ObserveTrace(string id, Expr program)
    {
        var generic = new Recorder(publications: true);
        Evaluator.RunCountedObserved(program, enableOptimizations: false,
            zeroArgPropertyResultCache: new ZeroArgPublicationObserver.PublicationRecorder(), observations: generic.Observations);
        var optimized = new Recorder(publications: true);
        Evaluator.RunCountedObserved(program, enableOptimizations: true,
            zeroArgPropertyResultCache: new ZeroArgPublicationObserver.PublicationRecorder(), observations: optimized.Observations);
        var asynchronous = new Recorder(publications: false);
        var cache = new SuspendingAsyncZeroArgPropertyResultCache();
        Task.Run(async () => await Evaluator.RunCountedObservedAsync(program, zeroArgPropertyResultCache: cache,
            observations: asynchronous.Observations)).GetAwaiter().GetResult();

        foreach (var (route, recorder) in new[] { ("generic", generic), ("optimized", optimized), ("async", asynchronous) })
            Require(id, recorder.Violation is null, $"the {route} route's record: {recorder.Violation}");
        var events = generic.Events;
        Require(id, events.SequenceEqual(optimized.Events, StringComparer.Ordinal),
            $"generic [{string.Join(", ", events)}] vs optimized [{string.Join(", ", optimized.Events)}]");
        Require(id, cache.SyncAccesses == 0 && cache.SyncInvocations == 0, "the async route used a synchronous cache member");
        Require(id, events.Select(WithoutPublications).SequenceEqual(asynchronous.Events, StringComparer.Ordinal),
            $"generic [{string.Join(", ", events)}] vs async [{string.Join(", ", asynchronous.Events)}]");
        var consumptions = generic.Consumptions;
        foreach (var (route, other) in new[] { ("optimized", optimized.Consumptions), ("async", asynchronous.Consumptions) })
        {
            Require(id, consumptions.SequenceEqual(other, StringComparer.Ordinal),
                $"generic consumptions [{string.Join(", ", consumptions)}] vs {route} [{string.Join(", ", other)}]");
        }

        return new(events, consumptions);
    }

    /// <summary>The <c>#guard</c> comparing Lean's held plan events of <paramref name="leanName"/> with <paramref name="events"/>.</summary>
    internal static string Guard(string leanName, IReadOnlyList<string> events, bool equal = true)
        => GuardOf("heldPlanEvents", leanName, events, equal);

    /// <summary>
    /// The <c>#guard</c> comparing Lean's admission evidence of the held plan events of <paramref name="leanName"/>
    /// (<c>heldPlanConsumptions</c>) with <paramref name="entries"/>.
    /// </summary>
    internal static string ConsumptionGuard(string leanName, IReadOnlyList<string> entries, bool equal = true)
        => GuardOf("heldPlanConsumptions", leanName, entries, equal);

    /// <summary>
    /// The <c>#guard</c> that Lean's events of <paramref name="leanName"/>, attributed by context and path text alone
    /// (<c>heldPlanEventsWith false</c>, the attribution before cell identity), are undetermined.
    /// </summary>
    internal static string TextAttributionGuard(string leanName) => $"#guard heldPlanEventsWith false {leanName} == none";

    private static string GuardOf(string function, string leanName, IReadOnlyList<string> entries, bool equal)
        => $"#guard {function} {leanName} {(equal ? "==" : "!=")} some [{string.Join(", ", entries.Select(LeanAstEncoder.QuoteString))}]";

    /// <summary>
    /// THE WITNESSES ONLY CELL IDENTITY ATTRIBUTES (December 2026): the cases whose held plans share their path text in one
    /// context (HP-25v/w: two written <c>Box.Mk(5)</c> supplied to one call), so that an event's context and path text match
    /// both plans. The artifact guards that attribution by context and path text alone is undetermined there
    /// (<see cref="TextAttributionGuard"/>) beside the equality guard of the attribution by cell. Reviewed by hand:
    /// <c>HeldPlanEventTraceTests</c> requires them to be exactly the cases whose events name two plans of one path.
    /// </summary>
    internal static IReadOnlyList<string> SharedTextWitnesses { get; } = ["HP-25v", "HP-25w"];

    /// <summary>Whether <paramref name="events"/> name two plans of one path text (two identities after one path).</summary>
    internal static bool NamesTwoPlansOfOnePath(IReadOnlyList<string> events)
        => events.Select(e => e[..e.IndexOf(' ', StringComparison.Ordinal)]).Distinct(StringComparer.Ordinal)
            .GroupBy(label => label[..label.LastIndexOf('#')], StringComparer.Ordinal).Any(group => group.Count() > 1);

    /// <summary>
    /// One-step mutations of witnesses' traces, each emitted as a <c>!=</c> guard beside the equality guard
    /// (<c>HostParentDifferentialTests.AppendHeldPlanEventMutationGuards</c>): W (HP-25o), WC1 (HP-25p), the callee projection
    /// (HP-25c), the repeated invocation through an <c>open</c> (HP-25t) and the two plans of one path text (HP-25v): merged
    /// into one plan, or with their executions attributed to each other's plans.
    /// </summary>
    internal static IReadOnlyList<(string Id, string Mutation, Func<IReadOnlyList<string>, IReadOnlyList<string>> Apply)> Mutations { get; } =
    [
        ("HP-25o", "the late execution attached", events => Edit(events, 1, " served ", " attached ")),
        ("HP-25o", "the late execution admitted (the route's admission reused)", events => Edit(events, 1, " refused Mk ", " ok ")),
        ("HP-25o", "no execution selects the member again", events => [events[0]]),
        ("HP-25o", "P not yet published at the execution", events => Edit(events, 1, " [P=1]", " []")),
        ("HP-25p", "the first selection attached", events => Edit(events, 0, " served ", " attached ")),
        ("HP-25c", "the execution before the callee projection", events => [events[0], events[2], events[1]]),
        ("HP-25t", "one execution per plan, not per invocation", events => [events[0], events[2]]),
        ("HP-25t", "the second execution refused at the member, not at the open's step", events => Edit(events, 2, " refused Sub ", " refused Mk ")),
        ("HP-25v", "the two plans merged into one (attributed by path text)", events => Relabel(events, "#2 ", "#1 ")),
        ("HP-25v", "the two executions attributed to each other's plans",
            events => Edit(Edit(events, 2, "#2 ", "#1 "), 3, "#1 ", "#2 ")),
    ];

    /// <summary>
    /// One-step mutations of witnesses' admission evidence (<c>heldPlanConsumptions</c>), each emitted as a <c>!=</c> guard
    /// (<c>HostParentDifferentialTests.AppendHeldPlanEventMutationGuards</c>): the callee projection's consumption left out
    /// (HP-25c), one consumption per plan instead of one per execution (HP-25t), and the second plan's consumptions
    /// attributed to the first or the executions' consumptions left out (HP-25w).
    /// </summary>
    internal static IReadOnlyList<(string Id, string Mutation, Func<IReadOnlyList<string>, IReadOnlyList<string>> Apply)> ConsumptionMutations { get; } =
    [
        ("HP-25c", "the callee projection's consumption left out", entries => [entries[0], entries[2]]),
        ("HP-25t", "one consumption per plan, not per execution", entries => [entries[0], entries[1]]),
        ("HP-25w", "the second plan's consumptions attributed to the first", entries => Relabel(entries, "#2 ", "#1 ")),
        ("HP-25w", "the executions' consumptions left out", entries => [.. entries.Where(entry => !entry.Contains(" exec|", StringComparison.Ordinal))]),
    ];

    private static IReadOnlyList<string> Edit(IReadOnlyList<string> events, int index, string from, string to)
    {
        var edited = events.ToArray();
        if (!edited[index].Contains(from, StringComparison.Ordinal))
            throw new InvalidOperationException($"Held plan event '{edited[index]}' has no '{from}' to mutate.");
        edited[index] = edited[index].Replace(from, to, StringComparison.Ordinal);
        return edited;
    }

    private static IReadOnlyList<string> Relabel(IReadOnlyList<string> events, string from, string to)
    {
        if (!events.Any(e => e.Contains(from, StringComparison.Ordinal)) && !events.Any(e => e.Contains(from.TrimEnd() + "|", StringComparison.Ordinal)))
            throw new InvalidOperationException($"No held plan entry has the identity '{from.TrimEnd()}' to mutate.");
        return [.. events.Select(e => e.Replace(from, to, StringComparison.Ordinal))];
    }

    /// <summary>An event without its publications (the async route keeps no publication per name).</summary>
    internal static string WithoutPublications(string text) => text[..text.LastIndexOf(" [", StringComparison.Ordinal)];

    private static void Require(string id, bool condition, string what)
    {
        if (!condition)
            throw new InvalidOperationException($"Held plan events disagree for '{id}': {what}.");
    }

    /// <summary>One run's recorder. Recording reads the plan, the budget, the cache and the open-selection record and changes nothing.</summary>
    private sealed class Recorder(bool publications)
    {
        private readonly Lock gate = new();
        private readonly List<Event> events = [];
        private readonly List<Evaluator.InvocationPlan> plans = [];
        private readonly OpenSelectionObservations selections = new();
        private int seen;

        private sealed record Event(Evaluator.InvocationPlan Plan, string Kind, string Text, ObservedOpenSelection? Consumption);

        internal IReadOnlyList<string> Events
        {
            get
            {
                lock (gate)
                    return [.. events.Select(e => $"{Label(e.Plan)} {e.Text}")];
            }
        }

        /// <summary>The admission evidence of the events whose own lookup consumed an <c>open</c> selection, in event order.</summary>
        internal IReadOnlyList<string> Consumptions
        {
            get
            {
                lock (gate)
                {
                    var owned = events.Where(e => e.Consumption is not null).ToList();
                    var ranks = OpenConsumptionTrace.Ranks(owned.Select(e => e.Consumption!));
                    return [.. owned.Select(e => $"{Label(e.Plan)} {e.Kind}|{OpenConsumptionTrace.Render(e.Consumption!, ranks)}")];
                }
            }
        }

        /// <summary>
        /// What makes the record unusable, or null: the open-selection record reached its bound; or a plan's events disagree
        /// on consuming an <c>open</c> selection — the head's selection is state-free in the plan's one context, so either
        /// each of its events consumed it or none did — or its route and executions consumed it under different plain
        /// ordinals (<see cref="OpenSelectionObservations.PlainPlanOrdinal"/>), which would mean a consumption was taken from
        /// another plan.
        /// </summary>
        internal string? Violation
        {
            get
            {
                lock (gate)
                {
                    if (selections.Overflowed)
                        return "the open-selection observation reached its bound";
                    foreach (var plan in plans)
                    {
                        var own = events.Where(e => ReferenceEquals(e.Plan, plan)).ToList();
                        if (own.Any(e => e.Consumption is null) && own.Any(e => e.Consumption is not null))
                            return $"{Label(plan)}'s events disagree on consuming its head's open selection: [{string.Join(", ", own.Select(e => $"{e.Kind}:{e.Consumption is not null}"))}]";
                        if (own.Where(e => e.Kind != "callee" && e.Consumption is not null).Select(e => e.Consumption!.Receiver).Distinct().Count() > 1)
                            return $"{Label(plan)}'s route and executions consumed under different plain ordinals";
                    }

                    return null;
                }
            }
        }

        // The open-selection record is attached for its registry of supplied link receivers (OpenSelectionObservations
        // .NoteLinkReceiver), which tells a link's receiver from a held plan, and for the consumptions each event's own lookup
        // records; it changes no evaluation.
        internal EvaluationObservations Observations => new()
        {
            OpenSelections = selections,
            PlannedMemberSelected = Selected,
            SuppliedPathProjected = Projected,
        };

        private void Selected(Evaluator.InvocationPlan plan, bool execution, EvalError? error)
        {
            lock (gate)
            {
                var fresh = TakeFresh();
                if (!IsHeld(plan))
                    return;
                if (!plans.Any(known => ReferenceEquals(known, plan)))
                    plans.Add(plan);
                var kind = execution ? "exec" : "route";
                events.Add(new(plan, kind, Text(kind, plan.Caller, error),
                    Own(plan, fresh, execution ? OpenSelectionSite.PlainRouteRepeat : OpenSelectionSite.PlainRouteHead)));
            }
        }

        private void Projected(NeedCell cell, Evaluator.EvalCtx caller, EvalError? error)
        {
            lock (gate)
            {
                var fresh = TakeFresh();
                if (plans.FirstOrDefault(plan => ReferenceEquals(plan.EstablishedCalleeCell, cell)) is { } owner)
                    events.Add(new(owner, "callee", Text("callee", caller, error), Own(owner, fresh, OpenSelectionSite.Other)));
            }
        }

        /// <summary>
        /// The consumptions recorded since the previous callback. Every member selection or failed selection of a plan and
        /// every supplied path's projection closes such a window, held or not, so a window holds what one decision consumed
        /// together with any lookup made between two decisions.
        /// </summary>
        private List<ObservedOpenSelection> TakeFresh()
        {
            var all = selections.Consumptions;
            var fresh = all.Skip(seen).ToList();
            seen = all.Count;
            return fresh;
        }

        /// <summary>
        /// The consumption the event's own lookup recorded: the decision's head lookup is its last consuming step before the
        /// callback (the receiver path's argumentless edges and the member select structurally), so it is the window's last
        /// consumption, at <paramref name="site"/> and of the plan's head name; null when the head's selection is no
        /// <c>open</c> selection.
        /// </summary>
        private static ObservedOpenSelection? Own(Evaluator.InvocationPlan plan, List<ObservedOpenSelection> fresh, OpenSelectionSite site)
        {
            var head = OpenSelectionObservations.HeadNameOf(((Expr.DotCall)plan.Source).Target);
            return fresh.Count > 0 && fresh[^1] is { } last && last.Site == site && last.Name == head ? last : null;
        }

        private bool IsHeld(Evaluator.InvocationPlan plan)
            => plan.Source is Expr.DotCall { Args: not null } dot
                && OpenSelectionObservations.HeadNameOf(dot.Target) is not null
                && plan.Caller.InputRecord is not null
                && selections.ReceiverHeadOrdinal(plan) is null
                && plan.RouteState is null or { Kind: Evaluator.PlanRouteKind.Member };

        /// <summary>The plan's path and identity: its rank among the held plans in the order of their first events.</summary>
        private string Label(Evaluator.InvocationPlan plan)
        {
            var dot = (Expr.DotCall)plan.Source;
            return $"{Evaluator.OpenExprName(dot.Target)}.{dot.Name}#{plans.FindIndex(known => ReferenceEquals(known, plan)) + 1}";
        }

        private string Text(string kind, Evaluator.EvalCtx ctx, EvalError? error)
        {
            var attachment = ctx.Budget.ServingDetached is null ? "attached" : "served";
            var text = $"{kind} {attachment} {Verdict(error)}";
            if (!publications)
                return text;
            var recorder = ctx.ZeroArgPropertyResultCache as ZeroArgPublicationObserver.PublicationRecorder
                ?? throw new InvalidOperationException("A synchronous held plan observation must run with its publication recorder.");
            return $"{text} [{string.Join(",", recorder.ByName.Where(entry => entry.Value > 0).Select(entry => $"{entry.Key}={entry.Value}"))}]";
        }

        private static string Verdict(EvalError? error)
            => error is null ? "ok"
                : error.UnwrapContext() is EvalError.LocalOnlyProperty refusal ? $"refused {refusal.PropertyName}"
                : $"error {DifferentialErrors.Observe(error).Category}";
    }

    /// <summary>
    /// The Lean half (emitted into <c>lean/CoreTests/HostParentDifferential.lean</c> after <see cref="OpenConsumptionTrace.LeanDefinitions"/>,
    /// whose <c>openHeadName?</c>, <c>suppliedLinkReceivers</c>, <c>openConsumptionOf?</c>, <c>openTrace</c> and
    /// <c>errCategory</c> it reads): the same events, observed with breakpoint replays of the plain run that also carry the
    /// cells their enclosing calls name, and the admission evidence of each.
    /// </summary>
    internal const string LeanDefinitions = """
        /-- THE HELD PLAN EVENTS (ledger R-1, the held member call, owner decision 2026-12-05; December 2026). A HELD plan is a
            plain supplied dotted plan — an argument-bearing dot form over a written head path (`openHeadName?`), supplied in a
            context a retained cell marked (`EvalCtx.inputRecord`), that is no supplied link's receiver
            (`suppliedLinkReceivers`) — whose final recorded route is the member route (`call`) or none. Its events are the
            decisions the run makes about it, each at the entry of the recursive call that makes it:
            * `route` — its route's classification (`NeedPlan.routeOf` → `classifyPlanRouteWith`), entered at its receiver's
              resolution (`resolveDotReceiver?` of the plan's receiver in the plan's own context) while the cell has no route;
            * `exec` — an execution's callee phase on the member route (`NeedPlan.executeAlong` → `NeedPlan.calleeAlong` →
              `resolveCalleeAlg` over the argumentless path `t.N` in the plan's own context): its VALUE and each `Invoke()`;
            * `callee` — the CALLABLE projection of its recorded callee cell (`projectNeedWrittenAt`), for `.Algorithm` or a loop.
            C#: `EvaluationObservations.PlannedMemberSelected` (route, exec) and `SuppliedPathProjected` (callee). -/
        structure HeldPlan where
          address : Nat
          path : String
          shape : NeedPlan.CallShape
          callee : Option Nat

        inductive HeldPlanEventKind where
          | route | exec | callee
          deriving BEq, Repr

        def HeldPlanEventKind.text : HeldPlanEventKind → String
          | .route => "route"
          | .exec => "exec"
          | .callee => "callee"

        def HeldPlanEventKind.all : List HeldPlanEventKind := [.route, .exec, .callee]

        /-- The held plans of a final heap, in allocation order, each with the shape its classification reads. -/
        def heldPlans (state : EvalState) : List HeldPlan :=
          let receivers := suppliedLinkReceivers state.needs
          (List.range state.needs.size).filterMap fun a =>
            if receivers.contains a then none else
            match state.needs[a]? with
            | some cell =>
              match cell.suspension with
              | .expression (.dotMember receiver member fallback (some args)) caller values =>
                match openHeadName? receiver, caller.inputRecord with
                | some _, some _ =>
                  if cell.route == none || cell.route == some .call then
                    some { address := a, path := openExprName receiver ++ "." ++ member,
                           shape := ⟨.dotMember receiver member fallback none, args, caller, values, .dot receiver member fallback⟩,
                           callee := cell.callee }
                  else none
                | _, _ => none
              | _ => none
            | none => none

        /-- A context's fingerprint: what tells the plan's own context from another one at a call entry. -/
        def heldPlanSameCtx (a b : EvalCtx) : Bool :=
          a.bindingContext == b.bindingContext && a.inputRecord == b.inputRecord &&
            a.callStack.length == b.callStack.length && a.detachedBefore == b.detachedBefore

        def HeldPlan.receiver (p : HeldPlan) : Expr :=
          match p.shape.form with
          | .dot receiver _ _ => receiver
          | .call => p.shape.callee

        /-- Whether the call entered in state `s` COULD be the plan's event of kind `k`: the call the decision begins with, in
            the plan's context (`heldPlanSameCtx`) over its path text, in the cell's route state; for `callee`, the projection of
            the plan's own recorded callee cell. Two plans of one path text supplied in one context both match a `route` or
            `exec` entry: which cell the entry belongs to is `heldPlanOwner?`'s. -/
        def HeldPlan.firesAt (p : HeldPlan) : HeldPlanEventKind → EvalCall → EvalState → Bool
          | .route, .resolveDotReceiver? r ctx, s =>
              heldPlanSameCtx ctx p.shape.caller && openExprName r == openExprName p.receiver &&
                (s.needs[p.address]?).any (fun cell => cell.route.isNone)
          | .exec, .resolveCalleeAlg f ctx, s =>
              ((s.needs[p.address]?).bind NeedCell.route) == some .call && heldPlanSameCtx ctx p.shape.caller &&
                (match f with | .dotMember _ _ _ none => true | _ => false) &&
                openExprName f == p.path
          | .callee, .projectNeedWrittenAt c _ _, _ => p.callee == some c
          | _, _, _ => false

        /-- The monotone clock the events are ordered by (`openDemandOrder`'s). -/
        def heldPlanClock (s : EvalState) : Nat := s.needs.size + s.nextBindingContext

        /-- CELL IDENTITY AT A CALL ENTRY (December 2026): the need cell an evaluator call is ABOUT — the cell whose VALUE it
            demands or computes (`demandNeedRecursive`, `evalSuppliedAt`), the plan whose argument view it reads
            (`argumentViewCells`, `evalArgumentViewBuiltin`), the plan a call reference names when it is invoked
            (`invokeCallReferenceValue`) or projected (`algorithmOfValue`), and the cell a projection, link or captured callee
            read starts from. A held plan's route is classified by `NeedPlan.routeOf` and its member route executed by
            `NeedPlan.execute` inside one of the first six over the plan's own address (`NeedDemand.suspendedValue`,
            `NeedPlan.viewCells`, `NeedPlan.invoke`, `EvalBody.algorithmOfValue`), whose first recursive request is the event's
            call. -/
        def heldCallAddress? : EvalCall → Option Nat
          | .demandNeedRecursive a => some a
          | .evalSuppliedAt a _ _ _ => some a
          | .argumentViewCells a => some a
          | .evalArgumentViewBuiltin _ a => some a
          | .invokeCallReferenceValue (.callRef a) => some a
          | .algorithmOfValue (.callRef a) _ _ _ => some a
          | .projectNeedCallable a => some a
          | .projectNeedWrittenAt a _ _ => some a
          | .linkCallable a => some a
          | .linkValue a => some a
          | .capturedCallee a => some a
          | _ => none

        /-- THE BREAKPOINT REPLAY WITH ENCLOSING CELLS: `openBreakAt`, except that the predicate also receives the cells the
            ENCLOSING recursive calls name (`heldCallAddress?`), innermost first. The list is passed down with each request
            and read by the predicate only, so the replay runs exactly what `openBreakAt` runs (`heldBreakAt_forget`), and like
            it approximates the ordinary evaluator at the same fuel (`heldBreakAt_approx`). -/
        def heldBreakAt (stop : List Nat → EvalCall → EvalState → Bool) (enclosing : List Nat) : Nat → EvalRec
          | 0 => fun _ => EvalM.incomplete
          | Nat.succ fuel => fun call =>
              (show EvalM call.Ret from do
                if stop enclosing call (← get) then EvalM.incomplete
                else evalStep (heldBreakAt stop ((heldCallAddress? call).toList ++ enclosing) fuel) call).normalizeIncomplete

        theorem heldBreakAt_succ_runState (stop : List Nat → EvalCall → EvalState → Bool) (enclosing : List Nat) (n : Nat)
            (c : EvalCall) (s : EvalState) :
            (heldBreakAt stop enclosing (n + 1) c).runState s =
              if stop enclosing c s then ((.error .fuelExhausted, {}) : Except Error c.Ret × EvalState)
              else ((evalStep (heldBreakAt stop ((heldCallAddress? c).toList ++ enclosing) n) c).normalizeIncomplete).runState s := by
          show (EvalM.normalizeIncomplete ((get : EvalM EvalState) >>= fun st =>
              if stop enclosing c st = true then (EvalM.incomplete : EvalM c.Ret)
              else evalStep (heldBreakAt stop ((heldCallAddress? c).toList ++ enclosing) n) c)).runState s = _
          rw [normalizeIncomplete_runState, EvalM.bind_runState, get_runState]
          cases h : stop enclosing c s with
          | true => dsimp only; rw [h]; rfl
          | false => dsimp only; rw [h]; rfl

        /-- A predicate that ignores the enclosing cells makes the replay `openBreakAt`, whose kernel theorems
            (`openBreakAt_prefix`, `openRunStops_firstStop`) then apply. -/
        theorem heldBreakAt_forget (stop : EvalCall → EvalState → Bool) :
            ∀ n enclosing, heldBreakAt (fun _ => stop) enclosing n = openBreakAt stop n
          | 0, _ => rfl
          | Nat.succ n, enclosing => by
            funext c
            apply EvalM.ext
            intro s
            rw [heldBreakAt_succ_runState, openBreakAt_succ_runState, heldBreakAt_forget stop n]

        open Lean.Order in
        /-- OUTCOME APPROXIMATION, as `openBreakAt_approx`: every answer of the replay is the ordinary answer at the same fuel
            (outcome and final state) or THE incomplete outcome. -/
        theorem heldBreakAt_approx (stop : List Nat → EvalCall → EvalState → Bool) :
            ∀ n enclosing, heldBreakAt stop enclosing n ⊑ evalFuel n
          | 0, _ => fun _ _ => .inl rfl
          | Nat.succ n, enclosing => fun c s => by
            unfold EvalM.IsIncompleteAt
            rw [heldBreakAt_succ_runState]
            cases h : stop enclosing c s with
            | true => exact .inl rfl
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              exact KatLang.EvaluatorCore.normalize_mono
                (KatLang.EvaluatorCore.evalStep_monotone _ _ (heldBreakAt_approx stop n _) c) s

        /-- ONE BIT: whether the replay of the public run of `root` with the breakpoint `stop` stops (`openReplayStops`'s). -/
        def heldReplayStops (root : Algorithm) (stop : List Nat → EvalCall → EvalState → Bool) : Bool :=
          ((openNameRun (heldBreakAt stop [] initialFuel) root).runState EvalState.empty).1.isIncomplete

        /-- THE PLAN AN EVENT BELONGS TO: among the plans whose event of kind `k` the call could be (`HeldPlan.firesAt`), the
            only one; or, with `identity`, the one whose cell the innermost enclosing call names (`heldCallAddress?`). Without
            `identity` — the attribution by context and path text alone, used until December 2026 — two candidates are
            undetermined, and so they are with it when no enclosing call names either. -/
        def heldPlanOwner? (identity : Bool) (plans : List HeldPlan) (k : HeldPlanEventKind) (enclosing : List Nat)
            (call : EvalCall) (s : EvalState) : Option Nat :=
          match plans.filter (fun p => p.firesAt k call s) with
          | [] => none
          | [p] => some p.address
          | candidates => if identity then enclosing.find? (fun a => candidates.any (·.address == a)) else none

        /-- An entry that two plans could own and `heldPlanOwner?` cannot attribute. -/
        def heldPlanAmbiguous (identity : Bool) (plans : List HeldPlan) (enclosing : List Nat) (call : EvalCall) (s : EvalState) :
            Bool :=
          HeldPlanEventKind.all.any fun k =>
            (plans.filter (fun p => p.firesAt k call s)).length ≥ 2 && (heldPlanOwner? identity plans k enclosing call s).isNone

        partial def heldPlanUnwrap : Error → Error
          | .withContext _ inner => heldPlanUnwrap inner
          | e => e

        def heldPlanVerdictOf {α : Type} : Except Error α → String
          | .ok _ => "ok"
          | .error e =>
            match heldPlanUnwrap e with
            | .localOnlyProperty _ name _ _ => "refused " ++ name
            | inner => "error " ++ errCategory inner

        /-- The decision an event makes, run from its entry state: the classification for `route`, the entered call
            otherwise; its verdict and the state it returns. -/
        def HeldPlan.decision (p : HeldPlan) (k : HeldPlanEventKind) (c : EvalCall) (s : EvalState) : String × EvalState :=
          match k with
          | .route =>
            let (outcome, after) := ((evalFuel initialFuel).planRoute.classify p.shape).runState s
            (heldPlanVerdictOf outcome, after)
          | _ =>
            let (outcome, after) := (evalFuel initialFuel c).runState s
            (heldPlanVerdictOf outcome, after)

        /-- The clock values in `[lo, hi]` at which some event fires, by bisection (one replay per interval). -/
        def heldPlanClocks (root : Algorithm) (fires : List Nat → EvalCall → EvalState → Bool) : Nat → Nat → Nat → Option (List Nat)
          | 0, _, _ => none
          | Nat.succ depth, lo, hi =>
            if hi < lo then some [] else
            if !heldReplayStops root (fun e c s => lo ≤ heldPlanClock s && heldPlanClock s ≤ hi && fires e c s) then some []
            else if lo == hi then some [lo]
            else do
              let mid := (lo + hi) / 2
              return (← heldPlanClocks root fires depth lo mid) ++ (← heldPlanClocks root fires depth (mid + 1) hi)

        def heldPlanPublished (cache : ZeroArgPropertyCache) (name : String) : Nat :=
          (cache.filter (·.1.propertyName == name)).length

        /-- One observed event: its plan, its kind, and `<kind> <attached|served> <verdict> [<name>=<count>,…]`. -/
        structure HeldPlanEvent where
          plan : HeldPlan
          kind : HeldPlanEventKind
          text : String

        /-- THE HELD PLAN EVENTS of one plain run, in order, with the run's final state. The attachment is read at the entry
            (`CellRecords.serving` empty; C# `EvaluationBudget.ServingDetached` null); the verdict (`ok`, `refused <member>` for
            `localOnlyProperty`, otherwise `error <category>`) and the zero-argument publications per property name
            (`zeroArgPropertyCache`) are those of the decision run from the entry state (`HeldPlan.decision`), so C# reads them
            once the decision is made. Every value is found with one-bit replays (`heldReplayStops`) among the final run's
            candidates; a verdict outside them is `none`. Each entry is attributed to ONE plan (`heldPlanOwner?`), and an entry
            two plans could own that `identity` cannot attribute makes the trace undetermined (`none`). Events are ordered by
            `heldPlanClock`, its firing values found by bisection. One clock's events must be ONE plan's, its route first — its
            executions and its callee projection need the recorded route (`NeedPlan.routeOf`) — and a clock with events of two
            plans, or with both an execution and a callee projection, is undetermined (`none`). Two events of one kind and plan
            at one clock would merge into one; C#'s trace then has one more, so such a case fails rather than passes. -/
        def heldPlanTrace (identity : Bool) (c : ProgramCase) : Option (EvalState × List HeldPlanEvent) := do
          let (outcome, state) := (runResultM c.expr c.rootRows).runState EvalState.empty
          guard (state.needs.size ≤ 1024)
          let plans := heldPlans state
          if plans.isEmpty then return (state, [])
          let root ← openRunRoot? c.expr
          guard (!heldReplayStops root (heldPlanAmbiguous identity plans))
          let fires := fun e call s => HeldPlanEventKind.all.any fun k => (heldPlanOwner? identity plans k e call s).isSome
          let clocks ← heldPlanClocks root fires 64 0 (heldPlanClock state)
          let names := (state.zeroArgPropertyCache.map (·.1.propertyName)).eraseDups.mergeSort (fun a b => decide (a ≤ b))
          let failure? : List String := match outcome with
            | .error e => match heldPlanUnwrap e with
              | .localOnlyProperty owner name _ _ => ["refused " ++ name, "refused " ++ owner]
              | inner => ["error " ++ errCategory inner]
            | .ok _ => []
          let mut out : Array HeldPlanEvent := #[]
          for t in clocks do
            let mut found : List (Nat × HeldPlanEventKind) := []
            for p in plans do
              for k in HeldPlanEventKind.all do
                let hit := fun e call s =>
                  heldPlanClock s == t && p.firesAt k call s && heldPlanOwner? identity plans k e call s == some p.address
                if !heldReplayStops root hit then continue
                found := found ++ [(p.address, k)]
                let attachment :=
                  if heldReplayStops root (fun e call s => hit e call s && s.cellInputs.serving.isEmpty) then "attached" else "served"
                let candidates := ["ok"] ++ failure? ++ (p.path.splitOn ".").map ("refused " ++ ·)
                let some verdict := candidates.find? (fun v => heldReplayStops root (fun e call s => hit e call s && (p.decision k call s).1 == v))
                  | failure
                let mut published := #[]
                for n in names do
                  let mut count := 0
                  while heldReplayStops root (fun e call s => hit e call s && heldPlanPublished (p.decision k call s).2.zeroArgPropertyCache n > count) do
                    count := count + 1
                  if count > 0 then published := published.push (n ++ "=" ++ toString count)
                out := out.push { plan := p, kind := k,
                                  text := k.text ++ " " ++ attachment ++ " " ++ verdict ++ " [" ++ String.intercalate "," published.toList ++ "]" }
            guard (found.length ≥ 1)
            guard (found.all (·.1 == (found.head?.map (·.1)).getD 0))
            guard (!(found.any (·.2 == .exec) && found.any (·.2 == .callee)))
          return (state, out.toList)

        /-- Each event with its plan's path and identity `<path>#<n>`: `n` is the plan's rank among the plans in the order of
            their first events (C# numbers its plan objects so). -/
        def heldPlanLabels (events : List HeldPlanEvent) : List (HeldPlanEvent × String) :=
          let order := (events.map (·.plan.address)).eraseDups
          events.map fun e => (e, e.plan.path ++ "#" ++ toString ((order.takeWhile (· != e.plan.address)).length + 1))

        /-- The held plan events as `<path>#<n> <kind> <attached|served> <verdict> [<name>=<count>,…]`, attributed by cell
            (`identity`) or by context and path text alone. -/
        def heldPlanEventsWith (identity : Bool) (c : ProgramCase) : Option (List String) := do
          let (_, events) ← heldPlanTrace identity c
          return (heldPlanLabels events).map fun (e, label) => label ++ " " ++ e.text

        /-- THE HELD PLAN EVENTS each comparable case guards: attributed by cell. -/
        def heldPlanEvents (c : ProgramCase) : Option (List String) := heldPlanEventsWith true c

        /-- The `open` selection an event consumed: its plan's head looked up in the plan's own context for `route` and `exec`
            (the receiver resolution and the callee phase over the member path begin with it), and in the callee cell's own
            recorded context for `callee` (its projection resolves the path from its head). The lookup is state-free
            (`MemberSettled.lookup_admissions_everywhere`), so `openConsumptionOf?` recomputes from the final state exactly the
            selection the event noted; `some none` for a structural selection, `none` (a failed guard) for an unreadable one. -/
        def heldPlanEvidence? (state : EvalState) (p : HeldPlan) (k : HeldPlanEventKind) :
            Option (Option OpenConsumptionObservation) :=
          let site : Option (Expr × EvalCtx) :=
            match k with
            | .callee =>
              match p.callee.bind (fun c => state.needs[c]?) with
              | some { suspension := .expression path caller _, .. } => some (path, caller)
              | _ => none
            | _ => some (p.receiver, p.shape.caller)
          match site with
          | none => none
          | some (path, caller) =>
            match openHeadName? path, caller.inputRecord, caller.callStack with
            | some name, some record, owner :: _ => openConsumptionOf? state record owner name caller
            | _, _, _ => none

        /-- THE ADMISSION EVIDENCE OF THE HELD PLAN EVENTS (December 2026), in event order: for each event whose head an
            `open` provides, `<path>#<n> <kind>|` and its consumption as `openTrace` writes it — so the plain plans'
            member-route executions and the callee cells' projections are compared at their own events. C#: the consumption
            each event's own lookup recorded (`HeldPlanEventTrace`). -/
        def heldPlanConsumptions (c : ProgramCase) : Option (List String) := do
          let (state, events) ← heldPlanTrace true c
          let mut labels := #[]
          let mut entries := #[]
          for (e, label) in heldPlanLabels events do
            match ← heldPlanEvidence? state e.plan e.kind with
            | none => continue
            | some entry =>
              labels := labels.push (label ++ " " ++ e.kind.text)
              entries := entries.push entry
          return (labels.toList.zip (openTrace entries.toList)).map fun (l, t) => l ++ "|" ++ t
        """;
}
