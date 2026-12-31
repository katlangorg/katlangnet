import Proofs.M4.SourceCopyStack
import Proofs.M4.SourceCopyDestinations
import Proofs.M4.SourceResumeCopy

/-! The first copy has one root and can pay for its handle from
that body's reserve. Renewal can name a root more than once, so it
keeps a separate bound on the whole slice. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 modules.source CopyWalk

variable {a : Analysis} {i : graph.Instance}
  {b : Budget a.program (alloc.vec.Vec.deref a.deferred.text)}

theorem priced_copy {roots : Slice graph.Instance} (inside : roots.val ⊆ b.domain)
    (space : a.program.bodies.val.length + roots.val.length ≤ Usize.max)
    (room : Room a.program (reserve b.cost b.domain)) : CopyReturns a roots := by
  obtain ⟨d,h,run,_⟩ := copy_of source_copy_destinations inside space room
  exact ⟨d,h,run⟩

theorem single_copy (inside : i ∈ b.domain)
    (room : Room a.program (reserve b.cost b.domain)) : CopyReturns a (one_root i) := by
  refine priced_copy (b := b) ?_ ?_ room
  · change [i] ⊆ b.domain
    intro j mem
    cases List.mem_singleton.mp mem
    exact inside
  change a.program.bodies.val.length + 1 ≤ Usize.max
  have bound := room.bodies
  unfold reserve at bound
  cases eq : b.domain with
  | nil => rw [eq] at inside; cases inside
  | cons =>
    rw [eq,List.map_cons,List.sum_cons] at bound
    omega

theorem Priced.renew_from_budget (prior : Priced a)
    {mark : Attempt} {spreads : Bool}
    (ready : ∀ m, Modules.forget a.modules mark = .ok m →
      scope.Scopes.entered a.scopes i = .ok true →
      ∀ roots, SelectedRoots {a with
          facts := {a.facts with spreads}
          modules := m
          exposure := {a.exposure with complete := false}} roots →
        ∃ plan : Budget a.program (alloc.vec.Vec.deref a.deferred.text),
          roots.val ⊆ plan.domain ∧ a.program.bodies.val.length + roots.val.length ≤ Usize.max ∧
          Room a.program (reserve plan.cost plan.domain)) :
    Renewal a mark spreads i := by
  apply prior.renewal
  intro m clear active roots selected
  obtain ⟨plan,inside,space,room⟩ := ready m clear active roots selected
  refine priced_copy (b := plan) ?_ ?_ room
  · simpa only [deref_val] using inside
  simpa only [deref_val] using space

end RustM4.Clauses
