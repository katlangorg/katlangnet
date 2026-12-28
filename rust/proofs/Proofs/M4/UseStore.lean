import Relations.M4.RoleJobs
import Proofs.M4.DotRoles

namespace RustM4.Roles

open Aeneas.Std katlang_kernel «structure» signature

variable {s : signature.System} {g : graph.Graph} {n : graph.Node} {refs : References}
variable {u : Use} {inputs : Inputs}

def put (s : signature.System) (n : graph.Node) (u : Use) :=
  {s with uses := RustM3.write s.uses n u}

theorem putAt (here : s.uses.val[n.val]? = some u) :
    signature.System.at s n = .ok (u,put s n) := by
  have update : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Use) s.uses.slice n =
      .ok (s.uses.val[n.val]?,s.uses.slice.set_opt n) := RustM3.update _ _
  simp [signature.System.at,lift,alloc.vec.Vec.deref_mut,update,here]
  rfl

theorem putAgain (here : s.uses.val[n.val]? = some u) (v : Use) :
    signature.System.at (put s n v) n = .ok (v,put s n) := by
  have read : (put s n v).uses.val[n.val]? = some v := by
    have size := (List.getElem?_eq_some_iff.mp here).choose
    simp [put,RustM3.write_val,size]
  have same : put (put s n v) n = put s n := by
    funext w
    have eq : RustM3.write (RustM3.write s.uses n v) n w = RustM3.write s.uses n w := by
      apply alloc.vec.Vec.ext
      simp [RustM3.write_val]
    simp [put,eq]
  rw [putAt read,same]

theorem putSpec (refs : References) (g : graph.Graph) (inputs : Inputs) (term : graph.Term)
    (mode : Role) (here : s.uses.val[n.val]? = some u) :
    Updated g refs inputs s n term mode (put s n (placed g refs inputs n term mode u)) :=
  ⟨⟨u,here,RustM3.write_val ..⟩,rfl⟩

end RustM4.Roles
