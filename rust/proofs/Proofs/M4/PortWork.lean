import Proofs.M4.PortChecks
import Proofs.M4.WorkSlots

namespace RustM4.Access.Ports

open Aeneas.Std katlang_kernel Root RustM2

abbrev Task := graph.Node × Slot
abbrev Work := walk.Pending Task

/-- All occupied cells are in range, including the inactive suffix.
Overwriting a cell on a later push and growing the buffer are both safe. -/
def Ready (x : Flow) (w : Work) :=
  ∀ t ∈ w.slots.val, Inside x t.2

variable {g : graph.Graph} {x y : Flow} {k : Slot} {n : graph.Node} {w u : Work}

theorem Ready.move (h : Ready x w) (a : Progress g x y) : Ready y w :=
  fun t hit => a.keep (h t hit)

theorem Ready.start (h : walk.Pending.new Task = .ok w) : Ready x w := by
  simp [walk.Pending.new] at h
  subst w
  simp [Ready]

theorem Ready.push (h : Ready x w) (valid : Inside x k)
    (call : walk.Pending.push w (n,k) = .ok u) : Ready x u := by
  exact HoldsCells.push (P := fun t : Task => Inside x t.2) h valid call

theorem Ready.pop (h : Ready x w) (call : walk.Pending.pop w = .ok (some (n,k),u)) :
    Inside x k ∧ Ready x u := by
  exact HoldsCells.pop (P := fun t : Task => Inside x t.2) h call

abbrev CarriesWork (x : Flow) (reader : Slot) (w : Work) (r : Result Work) :=
  Returns (fun u => Ready x w → Inside x reader → Ready x u) r

theorem push_many (x : Flow) (reader : Slot) :
    ∀ it w, CarriesWork x reader w (exposure.collect.Flow.bundle_loop it w reader) := by
  apply exposure.collect.Flow.bundle_loop.fixpoint_induct reader
    (motive := fun loop => ∀ it w, CarriesWork x reader w (loop it w))
  · frame_admissible
  · intro loop ih it w u run ready valid
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact ready
    | some n =>
      obtain ⟨v,push,run⟩ := returned run
      exact ih j v u run (ready.push valid push) valid

end RustM4.Access.Ports
