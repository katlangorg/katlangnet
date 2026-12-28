import Proofs.M4.Demand

namespace RustM4.Lifting

open Aeneas.Std katlang_kernel Ownership RustM2

theorem once {t : scope.Index Unit} (ok : Aligned t)
    {seen} (known : Known t seen) (i : graph.Instance)
    (room : t.entries.val.length < Usize.max) :
    ∃ b u, scope.Index.insert t i 0#usize () = .ok (b,u) ∧ Aligned u ∧
      (b = true ↔ i ∉ seen) ∧ Known u (if b then i::seen else seen) ∧
      u.entries.val.length ≤ t.entries.val.length + 1 := by
  obtain ⟨b,u,insert,valid,new,add⟩ := Ownership.insert ok i 0#usize () room
  have yes : b = true ↔ i ∉ seen := by
    rw [new,known]
    exact not_congr ⟨fun ⟨x,h⟩ => h,fun h => ⟨(),h⟩⟩
  refine ⟨b,u,insert,valid,yes,?_⟩
  cases b
  · change u = t at add
    subst u
    exact ⟨known,by omega⟩
  obtain ⟨len,table⟩ := add
  refine ⟨?_,by simp [len]⟩
  intro k
  simp only [ite_true,List.mem_cons]
  rw [table,known]
  simp [or_comm]

theorem onRole (s : signature.Selection) (r : signature.Read) :
    ∃ tag, (match r.guard with
      | none => Result.ok signature.Role.Value
      | some k => Result.ok (signature.Role.Guarded k)) = .ok tag ∧
      signature.Selection.value s tag = .ok (active s r) := by
  cases test : r.guard with
  | none => exact ⟨.Value,rfl,by simp [active,role,test,enabled]⟩
  | some k => exact ⟨.Guarded k,rfl,by simp [active,role,test,enabled]⟩

theorem advance {α : Type} (xs : Vec α) {j : Usize} {x rest}
    (tail : xs.val.drop j.val = x::rest) :
    xs.val[j.val]? = some x ∧
    xs.val.drop (core.num.Usize.saturating_add j 1#usize).val = rest := by
  have more : j.val < xs.val.length := by
    by_contra! h
    rw [List.drop_eq_nil_of_le h] at tail
    cases tail
  have step := RustM3.add_val j 1#usize (by have := xs.property; simp; omega)
  rw [List.drop_eq_getElem_cons more] at tail
  obtain ⟨same,remaining⟩ := List.cons.inj tail
  subst x
  exact ⟨List.getElem?_eq_getElem more,by simpa [step] using remaining⟩

end RustM4.Lifting
