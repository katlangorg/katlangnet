import Proofs.M4.SourceEvidenceClock
import Proofs.M4.GainAnswer

/-! Inspect the result of each evidence query on the production route.
A fixed lexical binding and a retained input can decide a marker without
asking the evidence tables. Every positive answer that does use a table
requires both the incoming and the returned evidence meter to be clear. -/

namespace RustM4.Configured.EvidenceClock

open Aeneas.Std katlang_kernel «structure» gain

variable {g : graph.Graph} {s : scope.Scopes} {f : Facts}
  {x y : Gains} {u v : Uses} {a b : Evidence} {behind : Bool} {needs : Slice Check}
  {site : graph.Instance} {word : graph.Name} {stop : budget.Stop}
  {answer : Bool} {receiver : graph.Node} {route : Route}

private theorem off_allocate {m next : budget.Meter} {amount : Usize} {flag : Bool}
    (call : budget.Meter.allocate m amount = .ok (flag,next))
    (off : m.failure = some stop) : flag = false ∧ next.failure = some stop := by
  simp [budget.Meter.allocate,budget.Meter.stop,lift,core.option.Option.is_none,off] at call
  split at call <;> simp [off] at call <;> obtain ⟨rfl,rfl⟩ := call <;>
    exact ⟨rfl,by first | rfl | exact off⟩

/-- An earlier stop survives a new reservation, even when the new
reservation would have exhausted storage. No table is advanced. -/
theorem source_evidence_off
    (call : a.settle g s f u behind needs = .ok (answer,b,v))
    (off : u.meter.failure = some stop) :
    answer = false ∧ b = a ∧ v.meter.failure = some stop := by
  have work := call
  rw [Evidence.settle] at work
  obtain ⟨⟨flag,clock⟩,alloc,_⟩ := returned work
  obtain ⟨rfl,kept⟩ := off_allocate alloc off
  have alt := Propagation.refused (arena := g) (s := s) (f := f) (behind := behind)
    (us := u) (needs := needs) a alloc
  cases Result.ok_injective (alt.symm.trans call)
  exact ⟨rfl,rfl,kept⟩

theorem source_evidence_both
    (call : a.settle g s f u behind needs = .ok (true,b,v)) :
    u.meter.failure = none ∧ v.meter.failure = none := by
  refine ⟨?_,source_evidence_positive call rfl⟩
  cases prior : u.meter.failure with
  | none => rfl
  | some stop => cases (source_evidence_off call prior).1

/-- Both the fixed-open case and the supply case consult the same
failure flag. An open cannot be certified with partial evidence. -/
theorem source_opened_complete {provider : graph.Instance}
    (call : x.opened_reason g s f site word provider = .ok (true,y)) :
    x.uses.meter.failure = none ∧ y.uses.meter.failure = none := by
  rw [Gains.opened_reason] at call
  obtain ⟨fixed,_,call⟩ := returned call
  cases fixed
  · rw [ite_eq_right Bool.false_ne_true] at call
    iterate 2 obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨flag,_,_⟩,step,call⟩ := returned call
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact source_evidence_both step
  · rw [ite_eq_left rfl] at call
    exact source_evidence_settled call

/-- An enclosing parameter can also be fixed by its binding alone.
That branch neither tests nor updates a cached answer. -/
theorem source_enclosing_complete
    (call : x.enclosing_reason g s f site word = .ok (true,y)) :
    (scope.deferred.Scopes.fixed_binding s g site = .ok true ∧ y = x) ∨
    (x.uses.meter.failure = none ∧ y.uses.meter.failure = none) := by
  rw [Gains.enclosing_reason] at call
  obtain ⟨fixed,binding,call⟩ := returned call
  cases fixed
  · rw [ite_eq_right Bool.false_ne_true] at call
    obtain ⟨visible,_,call⟩ := returned call
    cases visible
    · cases Result.ok_injective call
    rw [ite_eq_left rfl] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨flag,_,_⟩,step,call⟩ := returned call
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .inr (source_evidence_both step)
  · cases Result.ok_injective call
    exact .inl ⟨binding,rfl⟩

private theorem marker_path
    (call : x.marker_miss g s f site receiver route = .ok (answer,y)) :
    (y = x ∧ (answer = true →
      deferred.Facts.retains_input f g s site receiver route = .ok true)) ∨
    ∃ qs table used, x.free.settle g s f x.uses false qs = .ok (answer,table,used) ∧
      y = {x with free := table, uses := used} := by
  unfold Gains.marker_miss at call
  obtain ⟨retained,found,call⟩ := returned call
  cases retained
  · rw [ite_eq_right Bool.false_ne_true] at call
    obtain ⟨always,_,call⟩ := returned call
    cases always
    · cases Result.ok_injective call
      exact .inl ⟨rfl,by simp⟩
    rw [ite_eq_left rfl] at call
    obtain ⟨⟨fixed,qs⟩,_,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    cases fixed
    · cases Result.ok_injective call
      exact .inl ⟨rfl,by simp⟩
    rw [ite_eq_left rfl] at call
    obtain ⟨⟨flag,table,used⟩,step,call⟩ := returned call
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .inr ⟨_,_,_,step,rfl⟩
  · cases Result.ok_injective call
    exact .inl ⟨rfl,fun _ => found⟩

theorem source_marker_complete
    (call : x.marker_miss g s f site receiver route = .ok (true,y)) :
    (deferred.Facts.retains_input f g s site receiver route = .ok true ∧ y = x) ∨
    (x.uses.meter.failure = none ∧ y.uses.meter.failure = none) := by
  rcases marker_path call with ⟨same,found⟩ | ⟨_,_,_,step,rfl⟩
  · exact .inl ⟨found rfl,same⟩
  · exact .inr (source_evidence_both step)

theorem source_marker_off
    (call : x.marker_miss g s f site receiver route = .ok (answer,y))
    (off : x.uses.meter.failure = some stop) :
    y.uses.meter.failure = some stop := by
  rcases marker_path call with ⟨rfl,_⟩ | ⟨_,_,_,step,rfl⟩
  · exact off
  · exact (source_evidence_off step off).2.2

end RustM4.Configured.EvidenceClock
