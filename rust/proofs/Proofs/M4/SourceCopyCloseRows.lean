import Proofs.M4.SourceCopyBundle

/-! A close copies the saved open targets first. The output handle
still reads the original list even if both handles name the same
nonempty bundle. A zero handle costs no slot. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel materialization.copy

def row_slots (r : graph.Rows) : Nat := if r = 0#usize then 0 else 1

variable {g : graph.Graph} {c : Copies}

private theorem one_list {r : graph.Rows} (aligned : Ownership.Aligned c.nodes)
    (read : r ≠ 0#usize → ∃ ns, g.rows.val[r.val]? = some ns)
    (room : g.rows.val.length + row_slots r ≤ Usize.max) :
    ∃ k h, Copies.bundle c g r = .ok (k,h) ∧ h = {g with rows := h.rows} ∧
      g.rows.val <+: h.rows.val ∧ h.rows.val.length = g.rows.val.length + row_slots r := by
  obtain ⟨k,h,call,out⟩ := source_copy_bundle aligned read (by
    intro nz
    simp [row_slots,nz] at room
    omega)
  refine ⟨k,h,call,?_⟩
  rcases out with ⟨zero,_,rfl⟩ | ⟨nz,_,shape,_,_,_,lists,_⟩
  · exact ⟨rfl,List.prefix_refl _,by simp [row_slots,zero]⟩
  exact ⟨shape,⟨_,lists.symm⟩,by simp [lists,row_slots,nz]⟩

theorem close_rows {o : materialization.Original} (aligned : Ownership.Aligned c.nodes)
    (opens : o.opens ≠ 0#usize → ∃ ns, g.rows.val[o.opens.val]? = some ns)
    (output : o.output ≠ 0#usize → ∃ ns, g.rows.val[o.output.val]? = some ns)
    (room : g.rows.val.length + row_slots o.opens + row_slots o.output ≤ Usize.max) :
    ∃ j a k b, Copies.bundle c g o.opens = .ok (j,a) ∧
      Copies.bundle c a o.output = .ok (k,b) ∧ b = {g with rows := b.rows} ∧
      g.rows.val <+: b.rows.val ∧
      b.rows.val.length = g.rows.val.length + row_slots o.opens + row_slots o.output := by
  obtain ⟨j,a,first,shape,lists,count⟩ := one_list aligned opens (by omega)
  have read : o.output ≠ 0#usize → ∃ ns, a.rows.val[o.output.val]? = some ns := by
    intro nz
    obtain ⟨ns,get⟩ := output nz
    obtain ⟨xs,eq⟩ := lists
    exact ⟨ns,by rw [←eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose,get]⟩
  obtain ⟨k,b,second,next,more,size⟩ := one_list aligned read (by omega)
  exact ⟨j,a,k,b,first,second,by rw [next,shape],lists.trans more,by rw [size,count]⟩

end RustM4.Clauses
