import Proofs.M4.Index

/-! A host join compares only the copied declarations that the selected
clause still has. The written identity in the stored body decides, not
the handle or its position. Matching handles stay in their listed order
after those already kept, with every repetition. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2
open scoped Classical

/-- The loop returns on every readable suffix. Its room covers the whole
suffix, since every remaining handle can match. -/
theorem source_join_copies {it : Iter graph.Instance} {xs : List graph.Instance}
    {g : graph.Graph} {joined : scope.Index Unit} {kept : alloc.vec.Vec graph.Instance}
    (tail : Rest it xs)
    (valid : Ownership.Aligned joined)
    (readable : ∀ i ∈ xs, ∃ b, g.bodies.val[i.val]? = some b)
    (space : kept.val.length + xs.length ≤ Usize.max) :
    ∃ out, admission.joining.check_copy_loop it g.levels g.next_identity g.names g.nodes
      g.rows g.links g.patterns g.bodies g.members joined kept = .ok out ∧
      out.val = kept.val ++ xs.filter (fun i => decide
        (∃ b, g.bodies.val[i.val]? = some b ∧ Ownership.Entry joined b.written 0#usize ())) := by
  induction xs generalizing it kept with
  | nil =>
    rw [admission.joining.check_copy_loop,exhausted tail,bind_ok]
    exact ⟨kept,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨j,step,next⟩ := more tail
    obtain ⟨b,read⟩ := readable x List.mem_cons_self
    obtain ⟨answer,get,found⟩ := Ownership.indexed valid b.written 0#usize
    have later := fun i mem => readable i (List.mem_cons_of_mem x mem)
    simp only [List.length_cons] at space
    rw [admission.joining.check_copy_loop,step,bind_ok]
    cases answer with
    | none =>
      have miss := mt (found ()).mpr (by simp)
      obtain ⟨out,run,eq⟩ := ih (kept := kept) next later (by omega)
      exact ⟨out,by simp [graph.Graph.body,fetch,read,get,run],by simp [eq,read,miss]⟩
    | some =>
      have hit := (found ()).mp rfl
      obtain ⟨kept',pushed,grown⟩ := RustM2.push kept x (by omega)
      obtain ⟨out,run,eq⟩ := ih (kept := kept') next later (by simp [grown]; omega)
      exact ⟨out,by simp [graph.Graph.body,fetch,read,get,pushed,run],
        by simp [eq,grown,read,hit]⟩

end RustM4.Clauses
