import Relations.M4.Differences

namespace RustM4.Written

open Aeneas.Std katlang_kernel

def Best (xs : List admission.Conflict) : Option admission.Conflict → Prop
  | none => xs = []
  | some c =>
    (∀ d ∈ xs, rank c.field ≤ rank d.field) ∧
    xs.find? (fun x => rank x.field == rank c.field) = some c

/-- Each rank and the order within a rank must be preserved. Only the
information available in a field, not ordering of handles, is relevant. -/
def Reports (n : Admit.Labels) (g : graph.Graph) (c : admission.Conflict)
    (f : KatLang.DeclarationField) : Prop :=
  Admit.means n g (.Declaration c) = some (.declarationConflict f) ∧ c.field = Admit.key f

end RustM4.Written
