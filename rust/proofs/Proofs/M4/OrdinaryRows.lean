import Proofs.M4.Schedule

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

variable {w : Work} {ts : List scope.Task} {s : scope.Scopes} {g : graph.Graph}
variable {p : prelude.Prelude} {i : graph.Instance} {l : scope.Level}

theorem rows_plan (i : graph.Instance) (v : Vec scope.Row) :
    Stages v.val (fun x => some (outputTask i x)) (fun w => w)
      (fun w => scope.Builder.rows_loop w i v) := by
  constructor
  · intro w
    rw [scope.Builder.rows_loop]
    simp
  intro w j x nz hit
  rw [scope.Builder.rows_loop,ite_eq_left nz]
  unfold dec at hit
  simp [lift,fetch,hit,outputTask,schedule,dec]

theorem opens_plan (s : scope.Scopes) (p : prelude.Prelude) (i : graph.Instance)
    (v : Slice graph.Node) :
    Stages v.val (fun x => some (openTask i x)) (fun w => scope.Builder.mk s w p)
      (fun w => scope.Builder.opens_loop ⟨s,w,p⟩ i v) := by
  constructor
  · intro w
    rw [scope.Builder.opens_loop]
    simp
  intro w j x nz hit
  rw [scope.Builder.opens_loop,ite_eq_left nz]
  unfold dec at hit
  simp [lift,fetch,hit,openTask,schedule,dec]

theorem queue_rows (p : prelude.Prelude) (here : s.levels.val[i.val]? = some l)
    (stack : Stack w ts) (room : ts.length + l.written.val.length ≤ Usize.max) :
    ∃ z, scope.Builder.rows ⟨s,w,p⟩ i = .ok ⟨s,z,p⟩ ∧
      Stack z (l.written.val.map (outputTask i) ++ ts) := by
  obtain ⟨z,run,ok⟩ := (rows_plan i l.written).all (i := alloc.vec.Vec.len l.written)
    stack (by simp) room
  have found : scope.Scopes.level s i = .ok l := by simp [scope.Scopes.level,fetch,here]
  refine ⟨z,?_,by simpa using ok⟩
  simp only [scope.Builder.rows,found,bind_ok,run]

theorem queue_opens (s : scope.Scopes) (p : prelude.Prelude) (i : graph.Instance)
    {r : graph.Rows} {xs : List graph.Node} (stored : containsRows g r xs)
    (stack : Stack w ts) (room : ts.length + xs.length ≤ Usize.max) :
    ∃ z, scope.Builder.opens ⟨s,w,p⟩ g i r = .ok ⟨s,z,p⟩ ∧
      Stack z (xs.map (openTask i) ++ ts) := by
  obtain ⟨v,read,rfl⟩ := source_rows stored
  obtain ⟨z,run,ok⟩ := (opens_plan s p i v).all (i := Slice.len v) stack (by simp) room
  exact ⟨z,by rw [scope.Builder.opens,read,bind_ok];exact run,by simpa using ok⟩

end RustM4.Ownership
