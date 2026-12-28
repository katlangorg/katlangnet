import Proofs.M4.OrdinaryRows

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

variable {w : Work} {ts : List scope.Task} {s : scope.Scopes} {g : graph.Graph}
variable {p : prelude.Prelude} {i : graph.Instance} {l : scope.Level}
variable {a : graph.Algorithm} {counts : List Nat}

theorem addressed {ms : List graph.Member}
    (h : List.Forall₂ (HolderCost g) ms counts) (m : graph.Member) (mem : m ∈ ms) :
    ∃ p a, g.members.val[m.val]? = some p ∧ g.bodies.val[p.body.val]? = some a := by
  induction h with
  | nil => cases mem
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · obtain ⟨_,_,p,a,_⟩ := h
      exact ⟨_,_,p,a⟩
    exact ih later

theorem properties_plan (s : scope.Scopes) (p : prelude.Prelude) (i : graph.Instance)
    (v : Vec graph.Member) (h : List.Forall₂ (HolderCost g) v.val counts) :
    Stages v.val (propertyTask g i) (fun w => scope.Builder.mk s w p)
      (fun w => scope.Builder.properties_loop ⟨s,w,p⟩ g i v) := by
  constructor
  · intro w
    rw [scope.Builder.properties_loop]
    simp
  intro w j m nz hit
  obtain ⟨prop,b,read,body⟩ := addressed h m (List.mem_of_getElem? hit)
  have get : graph.Graph.property g m = .ok prop := by simp [graph.Graph.property,fetch,read]
  have yes := (Admit.body_iff g _ _).mpr body
  rw [scope.Builder.properties_loop,ite_eq_left nz]
  unfold dec at hit
  cases choice : b.assignment with
  | none =>
    simp [lift,fetch,hit,get,yes,scope.Builder.begin,propertyTask,read,body,beforeAssignment,
      dec,choice,schedule]
  | some d =>
    cases d <;> simp [lift,fetch,hit,get,yes,scope.Builder.begin,propertyTask,read,body,
      beforeAssignment,dec,choice,schedule]

theorem queue_children (p : prelude.Prelude) (here : s.levels.val[i.val]? = some l)
    (read : g.bodies.val[i.val]? = some a)
    (holders : List.Forall₂ (HolderCost g) a.properties.val counts)
    {opens : List graph.Node} (stored : containsRows g a.opens opens)
    (stack : Stack w ts)
    (room : ts.length + l.written.val.length + a.properties.val.length + opens.length ≤ Usize.max) :
    ∃ z, (do
      let x ← scope.Builder.rows ⟨s,w,p⟩ i
      let y ← scope.Builder.properties x g i
      scope.Builder.opens y g i a.opens) = .ok ⟨s,z,p⟩ ∧
        Stack z (orderTasks g i opens a.properties.val l.written.val ++ ts) := by
  obtain ⟨x,rows,rowStack⟩ := queue_rows p here stack (by omega)
  obtain ⟨y,mem,propStack⟩ := (properties_plan s p i a.properties holders).all
    (i := alloc.vec.Vec.len a.properties) rowStack (by simp) (by simp;omega)
  have bound := List.length_filterMap_le (f := propertyTask g i) (l := a.properties.val)
  obtain ⟨z,openings,all⟩ := queue_opens s p i stored propStack (by simp;omega)
  refine ⟨z,?_,by simpa [orderTasks] using all⟩
  have members : scope.Builder.properties ⟨s,x,p⟩ g i = .ok ⟨s,y,p⟩ := by
    rw [scope.Builder.properties,(Admit.body_iff g _ _).mpr read,bind_ok]
    exact mem
  simp [rows,members,openings]

end RustM4.Ownership
