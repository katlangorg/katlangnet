import Relations.M4.Collation
import Proofs.M4.UniqueDemand

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM2

private theorem next {x : Vec U16} {xs : List U16} {a : U16} {i : Usize}
    (tail : x.val.drop i.val = a::xs) :
    i < Slice.len (alloc.vec.Vec.deref x) ∧ exposure.settle.code (alloc.vec.Vec.deref x) i = .ok a ∧
    x.val.drop (core.num.Usize.saturating_add i 1#usize).val = xs := by
  obtain ⟨hit,after⟩ := Lifting.advance x tail
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  exact ⟨by simpa [UScalar.lt_equiv] using lt,by simp [exposure.settle.code,fetch,hit],after⟩

private theorem compare (x y : Vec U16) {i : Usize} {xs ys}
    (left : x.val.drop i.val = xs) (right : y.val.drop i.val = ys)
    (lo : i.val ≤ x.val.length) (hi : i.val ≤ y.val.length) :
    exposure.settle.lexical_loop (alloc.vec.Vec.deref x) (alloc.vec.Vec.deref y) i =
      .ok (prior xs ys) := by
  induction xs generalizing i ys with
  | nil =>
    have len : x.val.length = i.val := by
      have := congrArg List.length left
      simp at this
      omega
    rw [exposure.settle.lexical_loop]
    have length := congrArg List.length right
    cases ys <;> simp [UScalar.lt_equiv,len,prior] at length ⊢ <;> omega
  | cons a xs ih =>
    obtain ⟨below,read,dropped⟩ := next left
    rw [exposure.settle.lexical_loop,ite_eq_left below]
    have inside : i.val < x.val.length := by simpa [UScalar.lt_equiv] using below
    cases ys with
    | nil =>
      have len : y.val.length = i.val := by
        have := congrArg List.length right
        simp at this
        omega
      simp [prior,UScalar.lt_equiv,len,Nat.not_lt_of_ge inside.le]
    | cons b ys =>
      obtain ⟨above,seen,rest⟩ := next right
      have also : i.val < y.val.length := by simpa [UScalar.lt_equiv] using above
      rw [ite_eq_left above,read,bind_ok,seen,bind_ok]
      by_cases same : a = b
      · have val := RustM3.add_val i 1#usize (by have := x.property; simp;omega)
        have smaller := ih dropped rest (by simp [val,inside]) (by simp [val,also])
        simp [prior,same,lift,smaller]
      simp only [prior,bne_iff_ne,ne_eq,same,not_false_eq_true,ite_true,ite_false]

theorem text (x y : Vec U16) :
    exposure.settle.lexical (alloc.vec.Vec.deref x) (alloc.vec.Vec.deref y) =
      .ok (prior x.val y.val) :=
  compare x y (i := 0#usize) (by simp) (by simp) (by simp) (by simp)

theorem names (g : graph.Graph) (a b : graph.Name) :
    exposure.settle.earlier g a b = .ok (namesBefore g a b) := by
  simp only [exposure.settle.earlier,fetch,deref_val,bind_ok,namesBefore]
  cases g.names.words.val[a.val]? with
  | none => cases g.names.words.val[b.val]? <;> rfl
  | some x =>
    cases g.names.words.val[b.val]? with
    | none => cases x <;> rfl
    | some y =>
      cases x <;> cases y <;> first | exact text _ _ | rfl

theorem before (g : graph.Graph) (a b : Requirement) :
    exposure.settle.before g a b = .ok (earlier g a b) := by
  rw [exposure.settle.before,earlier]
  split <;> first | rfl | exact names _ _ _

end RustM4.Access
