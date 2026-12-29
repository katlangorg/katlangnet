import Proofs.M4.Pad

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {id : graph.Instance}
variable {a : graph.Algorithm} {j : Usize} {b : Bool}

def remap (s : scope.Scopes) (g : graph.Graph) (i : Usize) :=
  scope.Scopes.complete_loop s g i

def done (s : scope.Scopes) :=
  (s.levels,s.order,s.earlier,s.start,s.regions,s.unused,s.sites,s.properties,s.captures,s.inferred,s.excluded,
    s.indexed,s.module_reads)

theorem mapped (noneAt : s.order.val[j.val]? = none) : remap s g j = .ok (done s) := by
  unfold remap
  rw [scope.Scopes.complete_loop]
  simp [fetch,noneAt,done]

theorem mapping (read : s.order.val[j.val]? = some id) (body : g.bodies.val[id.val]? = some a)
    (bit : s.indexed.val[a.parameters.val]? = some b) :
    remap s g j = (do
      let t ← mark s g a.parameters b
      remap t g (RustM3.Layout.inc j)) := by
  have update : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice Bool) s.indexed.slice a.parameters =
      .ok (s.indexed.val[a.parameters.val]?,s.indexed.slice.set_opt a.parameters) := RustM3.update _ _
  unfold remap
  rw [scope.Scopes.complete_loop]
  cases b <;> simp [fetch,read,(Admit.body_iff g _ _).mpr body,
    lift,alloc.vec.Vec.deref_mut,update,bit,mark,flag,RustM3.Layout.inc]
  all_goals rfl

end RustM4.Ownership
