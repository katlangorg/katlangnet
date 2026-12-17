using KatLang.Evaluation;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

/// <summary>
/// THE HELD PLAN EVENTS (the held member call, owner decision 2026-12-05; December 2026): the ordered decisions one run
/// makes about each HELD plan, a plain supplied dotted plan (an argument-bearing dot edge over a written head path,
/// <see cref="LinkReceiverObservations.HeadNameOf"/>, that is no supplied link's receiver) on the member route or with no
/// route. Each event is one of:
/// <list type="bullet">
/// <item><c>route</c>: its route's classification (<c>Evaluator.ComputePlanRoute</c>; Lean <c>classifyPlanRouteWith</c>);</item>
/// <item><c>exec</c>: an execution's selection of the member path again, its VALUE or an <c>Invoke()</c>
/// (<c>Evaluator.ResolvePlannedMember</c>; Lean <c>NeedPlan.calleeAlong</c> → <c>resolveCalleeAlg</c>);</item>
/// <item><c>callee</c>: the CALLABLE projection of its callee cell (<c>Evaluator.ProjectSuspendedCallable</c>; Lean
/// <c>projectNeedWrittenAt</c>), which <c>.Algorithm</c> and a loop's setup make.</item>
/// </list>
/// Each is written <c>&lt;path&gt;#&lt;n&gt; &lt;kind&gt; &lt;verdict&gt; [&lt;name&gt;=&lt;count&gt;,…]</c>: the plan's path and identity —
/// its rank among the run's held plans in the order of their first events, so two plans of one path text stay two
/// (December 2026) — the decision's verdict (<c>ok</c>, <c>refused &lt;member&gt;</c> for a <c>LocalOnlyProperty</c> refusal,
/// otherwise <c>error &lt;category&gt;</c>) and the zero-argument publications per binding name once the decision is made.
/// C# observes them through <see cref="EvaluationObservations.PlannedMemberSelected"/> and
/// <see cref="EvaluationObservations.SuppliedPathProjected"/> on the generic, optimized and suspending async routes, which
/// must agree (the async route without publications per name), and attributes each to its plan by reference: one
/// <see cref="Evaluator.InvocationPlan"/> per plan cell. Lean observes them with breakpoint replays
/// (<see cref="LeanDefinitions"/>), attributed to the CELL whose address the innermost enclosing evaluator call names, and
/// the generated artifact compares the two.
/// <para>Until 2026-12-13 a held plan was also one supplied in a context a retained cell marked, each event also recorded
/// whether the run served a detached evaluation (<c>attached</c> or <c>served</c>), and the <c>open</c> selection each event
/// consumed was compared as its admission evidence (<c>heldPlanConsumptions</c>). The marker, the serving owners and the
/// admission records were bookkeeping of detached evaluation, removed after the owner decision of 2026-12-12 (option B):
/// since then every plain supplied dotted plan is held, and an event is its kind, verdict and publications.</para>
/// </summary>
public static class HeldPlanEventTrace
{
    /// <summary>One run's held plan events.</summary>
    internal sealed record Trace(IReadOnlyList<string> Events);

    /// <summary>The held plan events of <paramref name="hostCase"/>, required to be the same on every observed C# route.</summary>
    public static IReadOnlyList<string> Observe(HostParentCase hostCase) => ObserveTrace(hostCase.Id, hostCase.Program).Events;

    /// <summary>The held plan events of <paramref name="hostCase"/> (see the type summary).</summary>
    internal static Trace ObserveTrace(HostParentCase hostCase) => ObserveTrace(hostCase.Id, hostCase.Program);

    /// <summary>The held plan events of <paramref name="program"/> (see the type summary); <paramref name="id"/> names it in a disagreement.</summary>
    internal static IReadOnlyList<string> Observe(string id, Expr program) => ObserveTrace(id, program).Events;

    /// <summary>
    /// The held plan events of <paramref name="program"/>, required to be the same on the generic,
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
        return new(events);
    }

    /// <summary>The <c>#guard</c> comparing Lean's held plan events of <paramref name="leanName"/> with <paramref name="events"/>.</summary>
    internal static string Guard(string leanName, IReadOnlyList<string> events, bool equal = true)
        => GuardOf("heldPlanEvents", leanName, events, equal);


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
    /// (<c>HostParentDifferentialTests.AppendHeldPlanEventMutationGuards</c>): W (HP-25o), the callee projection (HP-25c),
    /// the repeated invocation through an <c>open</c> (HP-25t) and the two plans of one path text (HP-25v): merged into one
    /// plan, or with their executions attributed to each other's plans. (The mutations of a served attachment and of a
    /// refused execution's verdict were retired with detached evaluation, owner decision 2026-12-12, option B: no witness
    /// has such an event any more; the attachment itself was removed from the events on 2026-12-13.)
    /// </summary>
    internal static IReadOnlyList<(string Id, string Mutation, Func<IReadOnlyList<string>, IReadOnlyList<string>> Apply)> Mutations { get; } =
    [
        ("HP-25o", "no execution selects the member again", events => [events[0]]),
        ("HP-25o", "P not yet published at the execution", events => Edit(events, 1, " [P=1]", " []")),
        ("HP-25c", "the execution before the callee projection", events => [events[0], events[2], events[1]]),
        ("HP-25t", "one execution per plan, not per invocation", events => [events[0], events[1]]),
        ("HP-25v", "the two plans merged into one (attributed by path text)", events => Relabel(events, "#2 ", "#1 ")),
        ("HP-25v", "the two executions attributed to each other's plans",
            events => Edit(Edit(events, 2, "#2 ", "#1 "), 3, "#1 ", "#2 ")),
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
        if (!events.Any(e => e.Contains(from, StringComparison.Ordinal)))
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

    /// <summary>One run's recorder. Recording reads the plan, the cache and the link-receiver registry and changes nothing.</summary>
    private sealed class Recorder(bool publications)
    {
        private readonly Lock gate = new();
        private readonly List<Event> events = [];
        private readonly List<Evaluator.InvocationPlan> plans = [];
        private readonly LinkReceiverObservations receivers = new();

        private sealed record Event(Evaluator.InvocationPlan Plan, string Text);

        internal IReadOnlyList<string> Events
        {
            get
            {
                lock (gate)
                    return [.. events.Select(e => $"{Label(e.Plan)} {e.Text}")];
            }
        }

        /// <summary>What makes the record unusable, or null: the link-receiver registry reached its bound.</summary>
        internal string? Violation
        {
            get
            {
                lock (gate)
                    return receivers.Overflowed ? "the link-receiver registry reached its bound" : null;
            }
        }

        // The link-receiver registry (LinkReceiverObservations.NoteLinkReceiver) tells a link's receiver from a held plan; it
        // changes no evaluation.
        internal EvaluationObservations Observations => new()
        {
            LinkReceivers = receivers,
            PlannedMemberSelected = Selected,
            SuppliedPathProjected = Projected,
        };

        private void Selected(Evaluator.InvocationPlan plan, bool execution, EvalError? error)
        {
            lock (gate)
            {
                if (!IsHeld(plan))
                    return;
                if (!plans.Any(known => ReferenceEquals(known, plan)))
                    plans.Add(plan);
                events.Add(new(plan, Text(execution ? "exec" : "route", plan.Caller, error)));
            }
        }

        private void Projected(NeedCell cell, Evaluator.EvalCtx caller, EvalError? error)
        {
            lock (gate)
            {
                if (plans.FirstOrDefault(plan => ReferenceEquals(plan.EstablishedCalleeCell, cell)) is { } owner)
                    events.Add(new(owner, Text("callee", caller, error)));
            }
        }

        private bool IsHeld(Evaluator.InvocationPlan plan)
            => plan.Source is Expr.DotCall { Args: not null } dot
                && LinkReceiverObservations.HeadNameOf(dot.Target) is not null
                && !receivers.IsLinkReceiver(plan)
                && plan.RouteState is null or { Kind: Evaluator.PlanRouteKind.Member };

        /// <summary>The plan's path and identity: its rank among the held plans in the order of their first events.</summary>
        private string Label(Evaluator.InvocationPlan plan)
        {
            var dot = (Expr.DotCall)plan.Source;
            return $"{Evaluator.OpenExprName(dot.Target)}.{dot.Name}#{plans.FindIndex(known => ReferenceEquals(known, plan)) + 1}";
        }

        private string Text(string kind, Evaluator.EvalCtx ctx, EvalError? error)
        {
            var text = $"{kind} {Verdict(error)}";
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
    /// The Lean half (emitted into <c>lean/CoreTests/HostParentDifferential.lean</c> after the shared observation definitions,
    /// whose <c>errCategory</c> it reads, over the maintained breakpoint replays of <c>KatLangArityLaws/BreakpointReplay.lean</c>):
    /// the same events, observed with breakpoint replays of the plain run that also carry the cells their enclosing calls name.
    /// </summary>
    internal const string LeanDefinitions = """
        /-- The receiver cells of the SUPPLIED `X.Algorithm` links of a heap (`NeedLink.receiverCell`): links written as an
            argument or an alias row — not a planned invocation's callee link (`NeedInvocationRole.link`, whose receiver
            keeps the invocation receiver evaluator) — whose written receiver is no parameter, so each receiver cell was
            allocated for that link alone and holds the written receiver itself. C#: `LinkReceiverObservations`. -/
        def suppliedLinkReceivers (needs : Array NeedCell) : List Nat :=
          needs.toList.filterMap fun link =>
            match link.receiver, link.suspension with
            | some r, .expression source _ _ =>
                match linkEdge? source with
                | some (.param _, _) => none
                | some _ => if link.invocation == .link then none else some r
                | none => none
            | _, _ => none

        /-- The written HEAD name of a receiver path: the name itself, or the name a chain of ARGUMENTLESS dot edges starts
            from (`Lib.Box`: `Lib`); none for every other receiver. C#: `LinkReceiverObservations.HeadNameOf`. -/
        def openHeadName? : Expr → Option Ident
          | .resolve name => some name
          | .dotMember receiver _ _ none => openHeadName? receiver
          | _ => none

        /-- THE HELD PLAN EVENTS (the held member call, owner decision 2026-12-05; December 2026). A HELD plan is a plain
            supplied dotted plan — an argument-bearing dot form over a written head path (`openHeadName?`) that is no
            supplied link's receiver (`suppliedLinkReceivers`) — whose final recorded route is the member route (`call`) or
            none. (Until 2026-12-13 it was also supplied in a context a retained cell marked, a marker removed with detached
            evaluation's bookkeeping.) Its events are the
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
                match openHeadName? receiver with
                | some _ =>
                  if cell.route == none || cell.route == some .call then
                    some { address := a, path := openExprName receiver ++ "." ++ member,
                           shape := ⟨.dotMember receiver member fallback none, args, caller, values, .dot receiver member fallback⟩,
                           callee := cell.callee }
                  else none
                | none => none
              | _ => none
            | none => none

        /-- A context's fingerprint: what tells the plan's own context from another one at a call entry. -/
        def heldPlanSameCtx (a b : EvalCtx) : Bool :=
          a.bindingContext == b.bindingContext && a.callStack.length == b.callStack.length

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

        /-- The monotone clock the events are ordered by: the cells allocated and the binding contexts minted. -/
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
              if stop enclosing c s then ((.incomplete, {}) : EvalOutcome c.Ret × EvalState)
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

        def heldPlanVerdictOf {α : Type} : EvalOutcome α → String
          | .ok _ => "ok"
          | .incomplete => "incomplete"
          | .error e =>
            match heldPlanUnwrap e with
            | .localOnlyProperty _ name _ => "refused " ++ name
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

        /-- One observed event: its plan, its kind, and `<kind> <verdict> [<name>=<count>,…]`. -/
        structure HeldPlanEvent where
          plan : HeldPlan
          kind : HeldPlanEventKind
          text : String

        /-- THE HELD PLAN EVENTS of one plain run, in order, with the run's final state. The verdict (`ok`,
            `refused <member>` for `localOnlyProperty`, otherwise `error <category>`) and the zero-argument publications per
            property name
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
          -- An incomplete run ends in the empty state: that it holds no plan is no evidence.
          guard (!outcome.isIncomplete && state.needs.size ≤ 1024)
          let plans := heldPlans state
          if plans.isEmpty then return (state, [])
          let root ← openRunRoot? c.expr
          guard (!heldReplayStops root (heldPlanAmbiguous identity plans))
          let fires := fun e call s => HeldPlanEventKind.all.any fun k => (heldPlanOwner? identity plans k e call s).isSome
          let clocks ← heldPlanClocks root fires 64 0 (heldPlanClock state)
          let names := (state.zeroArgPropertyCache.map (·.1.propertyName)).eraseDups.mergeSort (fun a b => decide (a ≤ b))
          let failure? : List String := match outcome with
            | .error e => match heldPlanUnwrap e with
              | .localOnlyProperty owner name _ => ["refused " ++ name, "refused " ++ owner]
              | inner => ["error " ++ errCategory inner]
            | .ok _ | .incomplete => []
          let mut out : Array HeldPlanEvent := #[]
          for t in clocks do
            let mut found : List (Nat × HeldPlanEventKind) := []
            for p in plans do
              for k in HeldPlanEventKind.all do
                let hit := fun e call s =>
                  heldPlanClock s == t && p.firesAt k call s && heldPlanOwner? identity plans k e call s == some p.address
                if !heldReplayStops root hit then continue
                found := found ++ [(p.address, k)]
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
                                  text := k.text ++ " " ++ verdict ++ " [" ++ String.intercalate "," published.toList ++ "]" }
            guard (found.length ≥ 1)
            guard (found.all (·.1 == (found.head?.map (·.1)).getD 0))
            guard (!(found.any (·.2 == .exec) && found.any (·.2 == .callee)))
          return (state, out.toList)

        /-- Each event with its plan's path and identity `<path>#<n>`: `n` is the plan's rank among the plans in the order of
            their first events (C# numbers its plan objects so). -/
        def heldPlanLabels (events : List HeldPlanEvent) : List (HeldPlanEvent × String) :=
          let order := (events.map (·.plan.address)).eraseDups
          events.map fun e => (e, e.plan.path ++ "#" ++ toString ((order.takeWhile (· != e.plan.address)).length + 1))

        /-- The held plan events as `<path>#<n> <kind> <verdict> [<name>=<count>,…]`, attributed by cell
            (`identity`) or by context and path text alone. -/
        def heldPlanEventsWith (identity : Bool) (c : ProgramCase) : Option (List String) := do
          let (_, events) ← heldPlanTrace identity c
          return (heldPlanLabels events).map fun (e, label) => label ++ " " ++ e.text

        /-- THE HELD PLAN EVENTS each comparable case guards: attributed by cell. -/
        def heldPlanEvents (c : ProgramCase) : Option (List String) := heldPlanEventsWith true c
        """;
}
