import Proofs.M4.SourceAssignmentRoots
import Proofs.M4.SourceOwnedOpen

/-! The stack invariant used for open lists also covers suspended
property and assignment frames. Popping either writer leaves the
root or the delimiter of the declaring scope in the pending jobs. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser

/-- A finished property is declared in a scope whose job is still parked. -/
theorem source_property_action (i : raw.Body) (spelling : source.Span) (pub : Bool)
    (marker : Option source.Span) (out : raw.Bundle) :
    Preserves (.Body (.Property i spelling pub marker out)) :=
  property_action i spelling pub marker out fun _ _ _ _ seen _ pop rest =>
    let ⟨_,back,_⟩ := SourceOwnedOpen.popped seen pop rest
    (back _ rfl).inside _

/-- A finished assignment is declared in a scope whose job is still parked. -/
theorem source_assignment_action (a : declarations.assignments.Assignment) :
    Preserves (.Body (.Assignment a)) :=
  assignment_action a fun _ _ _ _ seen _ pop rest =>
    let ⟨_,back,_⟩ := SourceOwnedOpen.popped seen pop rest
    (back _ rfl).inside _

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
