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
/// Each is written <c>&lt;path&gt; &lt;kind&gt; &lt;attached|served&gt; &lt;verdict&gt; [&lt;name&gt;=&lt;count&gt;,…]</c>: whether the run serves
/// a detached evaluation (<see cref="EvaluationBudget.ServingDetached"/>; Lean <c>CellRecords.serving</c>), the decision's
/// verdict (<c>ok</c>, <c>refused &lt;member&gt;</c> for a <c>LocalOnlyProperty</c> refusal, otherwise <c>error &lt;category&gt;</c>)
/// and the zero-argument publications per binding name once the decision is made. C# observes them through
/// <see cref="EvaluationObservations.PlannedMemberSelected"/> and <see cref="EvaluationObservations.SuppliedPathProjected"/> on
/// the generic, optimized and suspending async routes, which must agree (the async route without publications per name);
/// Lean observes them with breakpoint replays (<see cref="LeanDefinitions"/>), and the generated artifact compares the two.
/// </summary>
public static class HeldPlanEventTrace
{
    /// <summary>The held plan events of <paramref name="hostCase"/>, required to be the same on every observed C# route.</summary>
    public static IReadOnlyList<string> Observe(HostParentCase hostCase) => Observe(hostCase.Id, hostCase.Program);

    /// <summary>The held plan events of <paramref name="program"/> (see the type summary); <paramref name="id"/> names it in a disagreement.</summary>
    internal static IReadOnlyList<string> Observe(string id, Expr program)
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

        var events = generic.Events;
        Require(id, events.SequenceEqual(optimized.Events, StringComparer.Ordinal),
            $"generic [{string.Join(", ", events)}] vs optimized [{string.Join(", ", optimized.Events)}]");
        Require(id, cache.SyncAccesses == 0 && cache.SyncInvocations == 0, "the async route used a synchronous cache member");
        Require(id, events.Select(WithoutPublications).SequenceEqual(asynchronous.Events, StringComparer.Ordinal),
            $"generic [{string.Join(", ", events)}] vs async [{string.Join(", ", asynchronous.Events)}]");
        return events;
    }

    /// <summary>The <c>#guard</c> comparing Lean's held plan events of <paramref name="leanName"/> with <paramref name="events"/>.</summary>
    internal static string Guard(string leanName, IReadOnlyList<string> events, bool equal = true)
        => $"#guard heldPlanEvents {leanName} {(equal ? "==" : "!=")} some [{string.Join(", ", events.Select(LeanAstEncoder.QuoteString))}]";

    /// <summary>
    /// One-step mutations of witnesses' traces, each emitted as a <c>!=</c> guard beside the equality guard
    /// (<c>HostParentDifferentialTests.AppendHeldPlanEventMutationGuards</c>): W (HP-25o), WC1 (HP-25p), the callee projection
    /// (HP-25c) and the repeated invocation through an <c>open</c> (HP-25t).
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
    ];

    private static IReadOnlyList<string> Edit(IReadOnlyList<string> events, int index, string from, string to)
    {
        var edited = events.ToArray();
        if (!edited[index].Contains(from, StringComparison.Ordinal))
            throw new InvalidOperationException($"Held plan event '{edited[index]}' has no '{from}' to mutate.");
        edited[index] = edited[index].Replace(from, to, StringComparison.Ordinal);
        return edited;
    }

    /// <summary>An event without its publications (the async route keeps no publication per name).</summary>
    internal static string WithoutPublications(string text) => text[..text.LastIndexOf(" [", StringComparison.Ordinal)];

    private static void Require(string id, bool condition, string what)
    {
        if (!condition)
            throw new InvalidOperationException($"Held plan events disagree for '{id}': {what}.");
    }

    /// <summary>One run's recorder. Recording reads the plan, the budget and the cache and changes nothing.</summary>
    private sealed class Recorder(bool publications)
    {
        private readonly Lock gate = new();
        private readonly List<string> events = [];
        private readonly List<Evaluator.InvocationPlan> plans = [];
        private readonly OpenSelectionObservations selections = new();

        internal IReadOnlyList<string> Events
        {
            get
            {
                lock (gate)
                    return [.. events];
            }
        }

        // The open-selection record is attached for its registry of supplied link receivers (OpenSelectionObservations
        // .NoteLinkReceiver), which tells a link's receiver from a held plan; it changes no evaluation.
        internal EvaluationObservations Observations => new()
        {
            OpenSelections = selections,
            PlannedMemberSelected = Selected,
            SuppliedPathProjected = Projected,
        };

        private void Selected(Evaluator.InvocationPlan plan, bool execution, EvalError? error)
        {
            if (!IsHeld(plan))
                return;
            lock (gate)
            {
                if (!plans.Any(known => ReferenceEquals(known, plan)))
                    plans.Add(plan);
                events.Add(Text(plan, execution ? "exec" : "route", plan.Caller, error));
            }
        }

        private void Projected(NeedCell cell, Evaluator.EvalCtx caller, EvalError? error)
        {
            lock (gate)
            {
                if (plans.FirstOrDefault(plan => ReferenceEquals(plan.EstablishedCalleeCell, cell)) is { } owner)
                    events.Add(Text(owner, "callee", caller, error));
            }
        }

        private bool IsHeld(Evaluator.InvocationPlan plan)
            => plan.Source is Expr.DotCall { Args: not null } dot
                && OpenSelectionObservations.HeadNameOf(dot.Target) is not null
                && plan.Caller.InputRecord is not null
                && selections.ReceiverHeadOrdinal(plan) is null
                && plan.RouteState is null or { Kind: Evaluator.PlanRouteKind.Member };

        private string Text(Evaluator.InvocationPlan plan, string kind, Evaluator.EvalCtx ctx, EvalError? error)
        {
            var dot = (Expr.DotCall)plan.Source;
            var attachment = ctx.Budget.ServingDetached is null ? "attached" : "served";
            var text = $"{Evaluator.OpenExprName(dot.Target)}.{dot.Name} {kind} {attachment} {Verdict(error)}";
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
    /// whose <c>openHeadName?</c>, <c>suppliedLinkReceivers</c> and <c>errCategory</c> it reads): the same events, observed with
    /// breakpoint replays of the plain run.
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

        /-- Whether the call entered in state `s` is the plan's event of kind `k`. -/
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
        def heldPlanClocks (root : Algorithm) (fires : EvalCall → EvalState → Bool) : Nat → Nat → Nat → Option (List Nat)
          | 0, _, _ => none
          | Nat.succ depth, lo, hi =>
            if hi < lo then some [] else
            if !openReplayStops root (fun c s => fires c s && lo ≤ heldPlanClock s && heldPlanClock s ≤ hi) then some []
            else if lo == hi then some [lo]
            else do
              let mid := (lo + hi) / 2
              return (← heldPlanClocks root fires depth lo mid) ++ (← heldPlanClocks root fires depth (mid + 1) hi)

        def heldPlanPublished (cache : ZeroArgPropertyCache) (name : String) : Nat :=
          (cache.filter (·.1.propertyName == name)).length

        /-- THE HELD PLAN EVENTS of one plain run, in order: `<path> <kind> <attached|served> <verdict> [<name>=<count>,…]`.
            The attachment is read at the entry (`CellRecords.serving` empty; C# `EvaluationBudget.ServingDetached` null); the
            verdict (`ok`, `refused <member>` for `localOnlyProperty`, otherwise `error <category>`) and the zero-argument
            publications per property name (`zeroArgPropertyCache`) are those of the decision run from the entry state
            (`HeldPlan.decision`), so C# reads them once the decision is made. Every value is found with one-bit replays
            (`openReplayStops`) among the final run's candidates; a verdict outside them is `none`. Events are ordered by
            `heldPlanClock`, its firing values found by bisection. One clock's events must be ONE plan's, its route first —
            its executions and its callee projection need the recorded route (`NeedPlan.routeOf`) — and a clock with events of
            two plans, or with both an execution and a callee projection, is undetermined (`none`). Two events of one kind and
            plan at one clock would merge into one; C#'s trace then has one more, so such a case fails rather than passes. -/
        def heldPlanEvents (c : ProgramCase) : Option (List String) := do
          let (outcome, state) := (runResultM c.expr c.rootRows).runState EvalState.empty
          guard (state.needs.size ≤ 1024)
          let plans := heldPlans state
          if plans.isEmpty then return []
          let root ← openRunRoot? c.expr
          let fires := fun call s => plans.any fun p => HeldPlanEventKind.all.any fun k => p.firesAt k call s
          let clocks ← heldPlanClocks root fires 64 0 (heldPlanClock state)
          let names := (state.zeroArgPropertyCache.map (·.1.propertyName)).eraseDups.mergeSort (fun a b => decide (a ≤ b))
          let failure? : List String := match outcome with
            | .error e => match heldPlanUnwrap e with
              | .localOnlyProperty owner name _ _ => ["refused " ++ name, "refused " ++ owner]
              | inner => ["error " ++ errCategory inner]
            | .ok _ => []
          let mut out := #[]
          for t in clocks do
            let mut found : List (Nat × HeldPlanEventKind) := []
            for p in plans do
              for k in HeldPlanEventKind.all do
                let hit := fun call s => p.firesAt k call s && heldPlanClock s == t
                if !openReplayStops root hit then continue
                found := found ++ [(p.address, k)]
                let attachment :=
                  if openReplayStops root (fun call s => hit call s && s.cellInputs.serving.isEmpty) then "attached" else "served"
                let candidates := ["ok"] ++ failure? ++ (p.path.splitOn ".").map ("refused " ++ ·)
                let some verdict := candidates.find? (fun v => openReplayStops root (fun call s => hit call s && (p.decision k call s).1 == v))
                  | failure
                let mut published := #[]
                for n in names do
                  let mut count := 0
                  while openReplayStops root (fun call s => hit call s && heldPlanPublished (p.decision k call s).2.zeroArgPropertyCache n > count) do
                    count := count + 1
                  if count > 0 then published := published.push (n ++ "=" ++ toString count)
                out := out.push (p.path ++ " " ++ k.text ++ " " ++ attachment ++ " " ++ verdict ++ " [" ++ String.intercalate "," published.toList ++ "]")
            guard (found.length ≥ 1)
            guard (found.all (·.1 == (found.head?.map (·.1)).getD 0))
            guard (!(found.any (·.2 == .exec) && found.any (·.2 == .callee)))
          return out.toList
        """;
}
