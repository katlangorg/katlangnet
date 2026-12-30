import Proofs.M4.SourceWaitingMemo

/-! Skipped source bodies have no host parent. Even on a first visit,
entering one can change only the memo and clock. -/

namespace RustM4.SourceAdmission.Waiting

open Aeneas.Std katlang_kernel RustM2 Structural Completion ParentGraph Ownership HostRules

variable {g : graph.Graph} {s : admission.order.Order} {d r : Network}
    {i : graph.Node} {j : graph.Instance} {a : graph.Algorithm}
    {v : Validation} {keep : graph.Instance → Bool} {R : Regions.Store}

theorem outside_scan (active : Active g i (selected g r))
    (seq : Admit.Walk.Sequence g (selected g r) (.Expr i) s)
    (read : g.bodies.val[j.val]? = some a) (wait : a.pending = true) :
    .Body j ∉ s.after.val := by
  obtain ⟨_,tour,_⟩ := seq.visit
  intro hit
  have inside := Labels.included active tour ((seq.same _ tour).mem_iff.mpr hit)
  simp [selected,available,read,wait] at inside

private theorem parent (empty : g.levels.val = []) (bounds : Remaining g)
    (read : g.bodies.val[j.val]? = some a) : a.parent = none := by
  cases eq : a.parent with
  | none => rfl
  | some k =>
    have small := (bounds.bodies _ (List.mem_of_getElem? read)).2.2.2.1 k (by simp [eq])
    simp [empty] at small

theorem passes (empty : g.levels.val = []) (bounds : Remaining g)
    (read : g.bodies.val[j.val]? = some a) (wait : a.pending = true)
    (path : HostRules.Path) (title : Option graph.Name) : Passes g keep ⟨.Body j,path,title⟩ :=
  .intro (.waiting read wait) (.waiting read wait) (by simp [parent empty bounds read])

theorem enter {root : Part} (empty : g.levels.val = []) (bounds : Remaining g)
    (read : g.bodies.val[j.val]? = some a) (wait : a.pending = true)
    (shared : Aligned s.shared) (reg : Regions.Storage g d root R s.after.val)
    (outside : .Body j ∉ s.after.val) (live : Live g keep R v)
    (k : Usize) (label : Option graph.Member) :
    ∃ z, admission.validation.Validation.enter v g s ⟨.Body j,k,label,0#usize⟩ = .ok z ∧
      Probe v z (.Body j) := by
  rw [←live.regions] at reg
  have get := (Admit.body_iff ..).mpr read
  have none := parent empty bounds read
  obtain ⟨b,z,call,law⟩ :=
    lookup shared reg outside live.memo (if a.module.isSome then 0#usize else k)
  refine ⟨z,?_,law⟩
  cases b <;> cases mod : a.module <;> simp [mod] at call <;>
    simp [admission.validation.Validation.enter,get,core.option.Option.is_some,mod,
      call,wait,none]

end RustM4.SourceAdmission.Waiting
