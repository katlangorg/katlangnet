import Proofs.M4.Edits
import Proofs.M4.Index
import Proofs.M4.Priority
import Proofs.M4.SourceCopySlots

/-! Before `close` edits a copied body, `declarations` gives that body a new
member for every member of the original. It takes the list of members once,
before it adds the first. A body that is its own copy therefore gains as many
members as it had, and no more. The list may be empty or name a member twice. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 materialization.copy

/-- A body without a copy stands for itself, so the lookup always returns. -/
private theorem referred {c : Copies} (aligned : Ownership.Aligned c.bodies)
    (i : graph.Instance) : ∃ k, Copies.body c i = .ok k := by
  obtain ⟨o,found,_⟩ := Ownership.indexed aligned i 0#usize
  change ∃ k, Aeneas.Std.bind (scope.Index.get c.bodies i 0#usize) _ = .ok k
  rw [found,bind_ok]
  cases o <;> exact ⟨_,rfl⟩

/-- Each round adds behind the members that are stored, so those still to be
read stay where they were. The body that gains the members may be the one that
listed them. -/
private theorem repeated {c : Copies} (aligned : Ownership.Aligned c.bodies)
    {j : graph.Instance} {ms : List graph.Member} {it : Iter graph.Member}
    {g : graph.Graph} {b : graph.Algorithm} (left : Rest it ms)
    (target : g.bodies.val[j.val]? = some b)
    (members : ∀ m ∈ ms, ∃ p, g.members.val[m.val]? = some p)
    (room : g.members.val.length + ms.length ≤ Usize.max)
    (width : b.properties.val.length + ms.length ≤ Usize.max) :
    ∃ h v, Copies.declarations_loop it c g j = .ok h ∧
      h = {g with members := h.members, bodies := h.bodies} ∧
      g.members.val <+: h.members.val ∧
      h.members.val.length = g.members.val.length + ms.length ∧
      h.bodies.val.length = g.bodies.val.length ∧
      h.bodies.val[j.val]? = some {b with properties := v} ∧
      b.properties.val <+: v.val ∧
      v.val.length = b.properties.val.length + ms.length ∧
      ∀ k : graph.Instance, k ≠ j → h.bodies.val[k.val]? = g.bodies.val[k.val]? := by
  induction ms generalizing it g b with
  | nil =>
    rw [Copies.declarations_loop,exhausted left,bind_ok]
    exact ⟨g,b.properties,rfl,rfl,List.prefix_rfl,rfl,rfl,target,List.prefix_rfl,rfl,
      fun _ _ => rfl⟩
  | cons m ms ih =>
    obtain ⟨_,get,left⟩ := more left
    obtain ⟨p,read⟩ := members m List.mem_cons_self
    obtain ⟨body,copy⟩ := referred aligned p.body
    rw [List.length_cons] at room width
    obtain ⟨_,t,run,step⟩ :=
      Lowering.declare (p := {p with owner := j, body}) target (by omega) (by omega)
    obtain ⟨w,slot,grown⟩ := step.owner
    obtain ⟨h,v,loop,frame,old,count,size,last,first,total,other⟩ := ih left slot
      (fun n mem => (members n (List.mem_cons_of_mem _ mem)).imp fun _ seen => by
        rwa [step.members,List.getElem?_append_left (List.getElem?_eq_some_iff.mp seen).choose])
      (by simp [step.members];omega) (by simp [grown];omega)
    refine ⟨h,v,?_,frame.trans (congrArg (fun z : graph.Graph =>
        {z with members := h.members, bodies := h.bodies}) step.frame),
      .trans ⟨_,step.members.symm⟩ old,by simp [count,step.members];omega,
      size.trans step.length,last,.trans ⟨_,grown.symm⟩ first,by simp [total,grown];omega,
      fun k ne => (other k ne).trans (step.other k ne)⟩
    rw [Copies.declarations_loop,get,bind_ok]
    change Aeneas.Std.bind (graph.Graph.property g m) _ = _
    rw [(Admit.property_iff ..).mpr read,bind_ok,copy,bind_ok,run,bind_ok]
    exact loop

/-- `declarations` returns when the index of copies is aligned, both bodies and
the original's members are stored, and the new members fit. For each member
that the original lists, one member joins the end of the graph's table and one
the end of the copied body's list. Nothing else changes in any body or table. -/
theorem source_copy_members {g : graph.Graph} {i j : graph.Instance}
    {a b : graph.Algorithm} {c : Copies}
    (aligned : Ownership.Aligned c.bodies)
    (source : g.bodies.val[i.val]? = some a)
    (target : g.bodies.val[j.val]? = some b)
    (members : ∀ m ∈ a.properties.val, ∃ p, g.members.val[m.val]? = some p)
    (room : g.members.val.length + a.properties.val.length ≤ Usize.max)
    (width : b.properties.val.length + a.properties.val.length ≤ Usize.max) :
    ∃ h v, Copies.declarations c g i j = .ok h ∧
      h = {g with members := h.members, bodies := h.bodies} ∧
      g.members.val <+: h.members.val ∧
      h.members.val.length = g.members.val.length + a.properties.val.length ∧
      h.bodies.val.length = g.bodies.val.length ∧
      h.bodies.val[j.val]? = some {b with properties := v} ∧
      b.properties.val <+: v.val ∧
      v.val.length = b.properties.val.length + a.properties.val.length ∧
      ∀ k : graph.Instance, k ≠ j → h.bodies.val[k.val]? = g.bodies.val[k.val]? := by
  obtain ⟨h,v,run,post⟩ := repeated aligned
    (by simpa only [deref_val] using rest_start (alloc.vec.Vec.deref a.properties))
    target members room width
  refine ⟨h,v,?_,post⟩
  change Aeneas.Std.bind (graph.Graph.body g i) _ = _
  rw [(Admit.body_iff ..).mpr source,bind_ok]
  simp only [copy_all,core.slice.Slice.iter,bind_ok]
  exact run

end RustM4.Clauses
