import Proofs.M4.AliasNames

/-! Only the declarations that a loaded clause still has are compared
with the copies of a host. The scan records each one under its written
identity, with zero as the second key. The current identity and the
handle of a body are never keys. Handles that share a written identity
share one entry, so the index may grow by less than the scan. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2

theorem source_join_survivors {it : Iter graph.Instance} {xs : List graph.Instance}
    {g : graph.Graph} {found : scope.Index Unit}
    (tail : Rest it xs)
    (valid : Ownership.Aligned found)
    (readable : ∀ i ∈ xs, ∃ b, g.bodies.val[i.val]? = some b)
    (space : found.entries.val.length + xs.length ≤ Usize.max) :
    ∃ out, admission.joining.surviving_loop it g found = .ok out ∧
      Ownership.Aligned out ∧
      out.entries.val.length ≤ found.entries.val.length + xs.length ∧
      ∀ k : Usize, Ownership.Entry out k 0#usize () ↔
        Ownership.Entry found k 0#usize () ∨
        ∃ i ∈ xs, ∃ b, g.bodies.val[i.val]? = some b ∧ b.written = k := by
  induction xs generalizing it found with
  | nil =>
    refine ⟨found,?_,valid,by simp,by simp⟩
    rw [admission.joining.surviving_loop,exhausted tail,bind_ok]
    rfl
  | cons i xs ih =>
    obtain ⟨j,step,rest⟩ := more tail
    obtain ⟨b,stored⟩ := readable i List.mem_cons_self
    have read : graph.Graph.body g i = .ok b := by simp [graph.Graph.body,fetch,stored]
    simp only [List.length_cons] at space
    obtain ⟨_,u,put,ok,grown,added⟩ :=
      HostRules.Regions.put_name valid b.written (by omega)
    obtain ⟨out,run,final,size,each⟩ :=
      ih rest ok (fun k mem => readable k (List.mem_cons_of_mem i mem)) (by omega)
    refine ⟨out,?_,final,by simp only [List.length_cons]; omega,?_⟩
    · rw [admission.joining.surviving_loop,step,bind_ok]
      simp only [uncurry_apply_pair,read,put,bind_ok,run]
    intro k
    simp [each,added,stored,show b.written = k ↔ k = b.written from eq_comm,or_assoc]

end RustM4.Clauses
