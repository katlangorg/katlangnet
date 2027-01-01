import Proofs.M4.SourceSelectingRegistering
import Proofs.M4.SourceScheduledRewritingState

/-! The clauses of the first operation. The size check at the entry bounds the stored lists of the loaded
program together. Detection keeps the clauses of all bodies and only appends lists. -/

namespace RustM4.Configured.SourceSelecting

open Aeneas Aeneas.Std Result katlang_kernel SourceChoosing

/-- **The first operation can count the votes of each clause family.** -/
theorem counted_first {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m : budget.Meter} {g : graph.Graph} {t : overlay.Map}
    (state : Schedule.Settled l a s f k m) (found : SourceScheduledRewriting.Detected a s g t) : Counted g := by
  obtain ⟨input,⟨old,start⟩,_⟩ := state
  have same := (SourceScheduledSettlement.opened start).1
  have few := lists_low input
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,edges,_⟩ := input
  rw [←same] at few edges
  have firm : Firm a.program := edges.entries
  exact counted_stable found.stable found.patterns firm (counted_low firm few)

end RustM4.Configured.SourceSelecting
