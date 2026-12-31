import Proofs.M4.SourceRestartCredit

/-! Restore the cache using the actual resource table, even when
the first traversal used all its request or text allowance. No
additional spelling is charged for completing a splice. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

variable {o : Origin} {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {units ids : List graph.Unit} {todo tasks : List Step} {x : Step}

private theorem pending_capacity {ps i} (prior : Capacity g i)
    (marks : SourceImage.Flags g ps h) : Capacity h i := by
  induction marks with
  | none => exact prior
  | next edit _ ih =>
    obtain ⟨after,links⟩ := marked prior.graph edit
    exact ih ⟨after,by rw [links]; exact prior.links⟩

private theorem charged_table {owner u} (step : Direct l k owner u) :
    k.limits = l.limits ∧ k.state.requests = l.state.requests := by
  cases step <;> exact ⟨rfl,rfl⟩

theorem Effect.reserve {extra : Nat} (step : Effect o l g n units todo x k h out ids tasks)
    (prior : Capacity g (spare 380 l + extra)) : Capacity h (spare 380 k + extra) := by
  cases step with
  | refused => exact prior
  | deferred tag run =>
    obtain ⟨_,_,marks,_⟩ := flag_write (Loading.postponed tag run)
    obtain ⟨_,rfl⟩ := Loading.pending tag run
    exact pending_capacity prior marks
  | fresh _ _ fetch => exact reserve_fetch prior fetch
  | cached _ _ _ _ hit =>
    cases hit with
    | over => exact prior
    | paid _ amount receipt edit edge =>
      obtain ⟨_,rfl,_⟩ := receipt
      obtain ⟨lim,req⟩ := charged_table edge
      change k.limits = l.limits at lim
      change k.state.requests = l.state.requests at req
      exact (prior.splice edit).less (Nat.add_le_add_right
        (spare_after_charge 380 lim req (by omega)) _)
  | @closed r _ _ _ _ _ _ _ _ receipt edit save =>
    obtain ⟨_,rfl,_⟩ := receipt
    cases save with
    | failed => exact prior.splice edit
    | saved _ _ add =>
      generalize r.context.owner = owner at add
      cases add <;> exact prior.splice edit

theorem Journey.second_index (path : Journey 380 o l g n units tasks) :
    Capacity g (spare 380 l + Resources.count o.table.resources.val) := by
  induction path with
  | beginAt first => exact first.second_index
  | advance _ _ _ _ _ _ _ change _ _ ih => exact change.reserve ih

end RustM4.SourceAdmission.SourceBranches
