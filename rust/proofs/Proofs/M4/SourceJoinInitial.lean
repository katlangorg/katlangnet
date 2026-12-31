import Proofs.M4.SourceJoinComparison

/-! Recover the exact tracker in an admitted submitted copy. The
first pass ran after checking the edited root. Its graph and tracker
are the ones used again when a clause of the original program joins. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

def InitialCopy (a : Analysis) (host : admission.joining.Submitted) :=
  host.bodies = alloc.vec.Vec.len a.program.bodies ∧
  ∃ root edited start prior, a.root = some root ∧
    admission.check_root edited root = .ok (.Admitted,host.program) ∧
    admission.declarations.Tracker.new = .ok start ∧
    admission.order.declarations host.program (.Body root) = .ok prior ∧
    admission.declarations.Tracker.add start host.program empty_access prior =
      .ok (none,host.compared)

theorem initial_copy {a : Analysis} {host : admission.joining.Submitted} {changes}
    (admitted : a.admission = some .Admitted)
    (submit : admission.joining.submit a changes = .ok host)
    (accepted : host.result = .Admitted) : InitialCopy a host := by
  rw [admission.joining.submit] at submit
  obtain ⟨g,_,submit⟩ := returned submit
  obtain ⟨start,empty,submit⟩ := returned submit
  obtain ⟨⟨v,h,c⟩,run,submit⟩ := returned submit
  cases Result.ok_injective submit
  change v = .Admitted at accepted
  subst v
  refine ⟨rfl,?_⟩
  rw [admission.joining.start,admitted] at run
  cases src : a.root with
  | none => simp [src] at run
  | some root =>
    simp only [src,bind_ok,uncurry_apply_pair,↓reduceIte] at run
    obtain ⟨it,_,run⟩ := returned run
    obtain ⟨⟨x,yes⟩,_,run⟩ := returned run
    cases yes
    · simp at run
    simp only [uncurry_apply_pair,↓reduceIte] at run
    obtain ⟨⟨result,y⟩,checked,run⟩ := returned run
    cases result <;> simp only [uncurry_apply_pair,bind_ok,↓reduceIte,Bool.false_eq_true] at run <;>
      try cases (Prod.mk.inj (Result.ok_injective run)).1
    obtain ⟨prior,scan,run⟩ := returned run
    simp only [lift,bind_ok] at run
    obtain ⟨⟨conflict,compared⟩,add,run⟩ := returned run
    cases conflict with
    | some => simp [uncurry_apply_pair,core.option.Option.is_some] at run
    | none =>
      obtain ⟨rfl,rfl⟩ : y = h ∧ compared = c := by
        simpa [uncurry_apply_pair,core.option.Option.is_some] using run
      exact ⟨root,x,start,prior,rfl,checked,empty,scan,add⟩

end RustM4.Clauses
