import Proofs.Application

/-! Relate the real kernel report to both live public outcomes, including the complete error chain. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution.Invocation

open Aeneas.Std

def Executes (w : Invocation) : Prop :=
  ∃ report, evaluation.execute w.program = .ok (.Ok report) ∧
    (∀ e, report.answer = .ArityMismatch e → e.minimum.val = w.minimum) ∧
    Live w.text (.Application w.app) report

def answer (w : Invocation) (r : evaluation.State) (a : evaluation.Answer) : evaluation.Report :=
  ⟨some w.head,r,a⟩

theorem matches_head (w : Invocation) (r : evaluation.State) (a : evaluation.Answer) :
    MatchesHead w.text (.Application w.app) (w.answer r a) :=
  ⟨w.ready.proc,congrArg (·.val) w.ready.params,w.ready.collecting,w.ready.kinds⟩

variable {w : Invocation} {s : EvalState} {r : evaluation.State}
    {v : evaluation.Value} {e : evaluation.Arity} {n : Nat}

theorem value_result (run : w.call = .ok (.Ok v,r)) (post : Coherent w r.publication s)
    (trace : Trace w.text (.Application w.app) (w.answer r (.Value v 1#usize)) s)
    (live : (evalCounted w.row w.caller []).runState .empty = (.ok (counted (value v)),s)) :
    w.Executes := by
  refine ⟨w.answer r (.Value v 1#usize),?_,(by intro e h; cases h),
    w.matches_head _ _,s,post.observed,post.tick,post.active,
    trace,?_,public_ok w.admitted (call_ordinary _ _) rfl v live⟩
  · unfold call Execution.fresh at run
    simp [evaluation.execute,evaluation.State.empty,program,run,answer]
  · simp

theorem arity_preserved (w : Invocation) (e : evaluation.Arity) :
    (arity w.id e).nestMissingOutput = arity w.id e := by
  cases h : e.level <;> simp only [arity,h] <;> rfl

theorem error_result (run : w.call = .ok (.Err (.Arity e),r)) (post : Coherent w r.publication s)
    (minimum : e.minimum.val = w.minimum)
    (trace : Trace w.text (.Application w.app) (w.answer r (.ArityMismatch e)) s)
    (live : (evalCounted w.row w.caller []).runState .empty = (.error (arity w.id e),s)) :
    w.Executes := by
  have observed := public_error w.admitted rfl live
  rw [arity_preserved] at observed
  refine ⟨w.answer r (.ArityMismatch e),?_,(by intro e' h; cases h; exact minimum),
    w.matches_head _ _,s,post.observed,post.tick,post.active,
    trace,observed⟩
  unfold call Execution.fresh at run
  simp [evaluation.execute,evaluation.State.empty,program,run,answer]

theorem inner_blame {site : Span} (blame : Blame w site 0 .Nested e) :
    arity w.id e = .withContext w.frame w.innerFailure := by
  simp only [arity,blame.1,blame.2.1,blame.2.2.2]
  rfl

theorem outer_blame (blame : Blame w w.app.site n .Root e) :
    arity w.id e = .withContext w.frame (w.outerFailure n) := by
  simp only [arity,blame.1,blame.2.1,blame.2.2.2]
  rfl

theorem site_of (r : evaluation.State) (a : syntax.Argument)
    (blame : Blame w a.expression.span 0 .Nested e) :
    nestedAt (w.answer r (.ArityMismatch e)) a :=
  ⟨e,rfl,blame.2.2.2,blame.2.2.1,blame.2.1⟩

def openingTrace (w : Invocation) := visits .Spread w.zero (spreads w.app.arguments.val)

def firstSpread (w : Invocation) := firstBad w.zero (spreads w.app.arguments.val)

theorem failed_formation {bad : syntax.Argument}
    (first : w.firstSpread = some bad) (events : r.events.val = w.openingTrace)
    (post : Coherent w r.publication s) (run : w.formArgs = .ok (.Err (.Arity e),r))
    (blame : Blame w bad.expression.span 0 .Nested e) (ext : Extends .empty s)
    (failed : (w.supply w.slots).runState .empty = (.error w.innerFailure,s)) :
    w.Executes := by
  apply error_result (e := e) _ post blame.1
  · rw [Trace]
    unfold firstSpread zero ps spreads at first
    simp only [first]
    exact ⟨⟨events,List.nodup_nil,ext.completions⟩,site_of r bad blame⟩
  · rw [inner_blame blame]
    exact call_error (formation_error failed)
  · unfold formArgs at run
    simp [call,evaluation.call,run]

variable {xs : List Slot} {u : EvalState}

theorem gate_trace (first : w.firstSpread = none)
    (positions : xs.map Slot.arg = w.supplyArgs w.app.arguments.val)
    (bad : needAcceptsCardinality w.ps xs.length = false) (events : r.events.val = w.openingTrace)
    (blame : Blame w w.app.site xs.length .Root e) (done : completed s = []) :
    Trace w.text (.Application w.app) (w.answer r (.ArityMismatch e)) s := by
  rw [Trace]
  unfold firstSpread zero ps spreads at first
  unfold supplyArgs at positions
  unfold ps at bad
  simp only [first,← positions,List.length_map,bad,Bool.false_eq_true,↓reduceIte]
  exact ⟨⟨events,List.nodup_nil,done⟩,e,rfl,blame.2.2.2,blame.2.2.1,blame.2.1⟩

theorem demand_trace {a : evaluation.Answer}
    (first : w.firstSpread = none) (positions : xs.map Slot.arg = w.supplyArgs w.app.arguments.val)
    (gate : needAcceptsCardinality w.ps xs.length = true)
    (events : r.events.val = w.openingTrace ++ .Body w.app.site.start ::
        visits .Demand w.zero (w.requested xs))
    (done : completed s = (attempted w.zero (w.requested xs)).map w.operand)
    (answerShape : match firstBad w.zero (w.requested xs) with
      | some bad => nestedAt (w.answer r a) bad
      | none => ∃ v k, (w.answer r a).answer = .Value v k) :
    Trace w.text (.Application w.app) (w.answer r a) s := by
  have nodup := attempts_unique gate positions
  rw [Trace]
  unfold firstSpread zero ps spreads at first
  unfold supplyArgs at positions
  unfold ps at gate
  simp only [first,← positions,List.length_map,gate,↓reduceIte]
  exact ⟨⟨events,nodup,done⟩,answerShape⟩

theorem finish_call (first : w.firstSpread = none)
    (positions : xs.map Slot.arg = w.supplyArgs w.app.arguments.val)
    (gate : needAcceptsCardinality w.ps xs.length = true)
    (supply : (w.supply w.slots).runState .empty = (.ok (xs.map (Slot.sourced w)),u))
    (events : r.events.val = w.openingTrace) (h : Applied w xs (w.remaining r) u w.call) :
    w.Executes := by
  obtain ⟨r',t,ev,post,done,run⟩ := h
  rw [remaining,events,List.append_assoc,List.singleton_append] at ev
  cases head : firstBad w.zero (w.requested xs) with
  | none =>
    rw [head] at run
    obtain ⟨v,out,live⟩ := run
    apply value_result out post (demand_trace first positions gate ev done ?_)
    · exact call_ok (resolved_ok supply live)
    · rw [head]
      exact ⟨v,1#usize,rfl⟩
  | some bad =>
    rw [head] at run
    obtain ⟨a,out,blame,live⟩ := run
    apply error_result out post blame.1 (demand_trace first positions gate ev done ?_)
    · rw [inner_blame blame]
      exact call_error (resolved_error supply live)
    · rw [head]
      exact site_of _ _ blame

theorem execution (w : Invocation) : w.Executes := by
  obtain ⟨r,s,trace,start,form⟩ := w.formation
  have events : r.events.val = w.openingTrace := trace
  cases failed : firstBad w.zero (spreads w.app.arguments.val) with
  | some bad =>
    rw [failed] at form
    obtain ⟨e,run,blame,ext,live⟩ := form
    exact failed_formation failed events start run blame ext live
  | none =>
    rw [failed] at form
    obtain ⟨ps,cells,run,eq,positions,original,supply⟩ := form
    rw [List.nil_append] at eq
    cases gate : needAcceptsCardinality w.ps ps.length with
    | false =>
      obtain ⟨a,t,out,blame,post,done,live⟩ := rejected run eq original start gate
      apply error_result out post blame.1 (gate_trace failed positions gate events blame done)
      rw [outer_blame blame]
      exact call_error (resolved_error supply live)
    | true =>
      exact finish_call failed positions gate supply events
        (applied run eq original start gate (call_bound events positions))

end Execution.Invocation
end RustM2
