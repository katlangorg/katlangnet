import Proofs.M4.IdleMarkers
import Proofs.M4.IdlePlans

/-! No lexical owner contributes a lifting target in the unscheduled
unit. Check the three consumer questions separately, over all retained
nodes rather than just the empty equation and body lists. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel Roles

variable {g : graph.Graph} {refs : References} {n : graph.Node}

def noRoles : Inputs :=
  ⟨fun _ => none,fun _ => none,fun _ => false,fun _ => 0,fun _ => false,fun _ => none⟩

private theorem stops (term : graph.Term) : continueAt term unseen.route = none := by
  cases term with
  | Dot _ _ _ list _ => cases list <;> rfl
  | _ => rfl

theorem Vacant.queries (h : Vacant g refs) (s : signature.Selection)
    (spell : Ownership.Spell) : Queries s g refs spell noRoles := by
  constructor
  · intro i present
    exact h.mark present.node
  · intro i present
    have low := present.node
    have outside : original refs i = none := by
      simp [original,h.places i low,h.sites,low]
    rw [Query,outside]
    exact ⟨rfl,rfl⟩
  intro i present
  have ref : observation refs i = some unseen := by
    simp [observation,h.places i present.node,h.at_node present.node]
  exact .last present ref ⟨(fun _ h => nomatch h),(fun _ _ _ h => nomatch h)⟩
    rfl (List.getElem?_eq_getElem present.node) (stops _)

end RustM4.Configured.Idle
