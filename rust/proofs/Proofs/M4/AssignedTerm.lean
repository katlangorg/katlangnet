import Proofs.M4.AssignedPattern

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel RustM2 Structural

variable {g : graph.Graph} {acc : Slice host.Access} {s : admission.written.Shapes}
  {l : Labels} {k : catalog.Key} {n : Nat}

theorem one (x : Usize) :
    ∃ r, alloc.vec.Vec.push blank.symbols x = .ok r ∧ r.val = [x] := by
  obtain ⟨r,add,eq⟩ := RustM2.push blank.symbols x (by simp [blank];have := room;omega)
  exact ⟨r,add,by simpa [blank] using eq⟩

theorem two (x y : Usize) :
    ∃ r, admission.written.tag blank x y = .ok r ∧ r.symbols.val = [x,y] ∧
      r.coefficients.val = [] := by
  obtain ⟨r,add,eq,nums⟩ := pair blank x y (by simp [blank];have := room;omega)
  exact ⟨r,add,by simpa [blank] using eq,by simp [nums,blank]⟩

theorem three (x y z : Usize) :
    ∃ k r, admission.written.tag blank x y = .ok k ∧
      alloc.vec.Vec.push k.symbols z = .ok r ∧ r.val = [x,y,z] ∧ k.coefficients.val = [] := by
  obtain ⟨k,get,eq,none⟩ := two x y
  obtain ⟨r,add,more⟩ := RustM2.push k.symbols z (by simp [eq];have := room;omega)
  exact ⟨k,r,get,add,by simp [more,eq],none⟩

theorem four (x y z w : Usize) :
    ∃ k r v, admission.written.tag blank x y = .ok k ∧
      alloc.vec.Vec.push k.symbols z = .ok r ∧ alloc.vec.Vec.push r w = .ok v ∧
        v.val = [x,y,z,w] ∧ k.coefficients.val = [] := by
  obtain ⟨k,r,get,add,eq,none⟩ := three x y z
  obtain ⟨v,push,more⟩ := RustM2.push r w (by simp [eq];have := room;omega)
  exact ⟨k,r,v,get,add,push,by simp [more,eq],none⟩

theorem op (k : lexer.Kind) :
    core.convert.num.FromUsizeU8.from (UScalar.cast .U8 (read_discriminant k)) = operator k := by
  apply UScalar.eq_of_val_eq
  rw [core.convert.num.FromUsizeU8.from_val_eq]
  cases k <;> rfl

theorem op_distinct (x y : lexer.Kind) : operator x = operator y ↔ x = y := by
  refine ⟨fun h => ?_,fun h => congrArg operator h⟩
  have eq : x.ctorIdx = y.ctorIdx := congrArg UScalar.val h
  have back := congrArg lexer.Kind.ofNat eq
  rwa [lexer.Kind.ofNat_ctorIdx,lexer.Kind.ofNat_ctorIdx] at back

def Expression (s : admission.written.Shapes) (g : graph.Graph) (n : graph.Node)
    (e : graph.Term) :=
  ∃ k, admission.written.Shapes.expression s g n = .ok k ∧
    ∀ l, Marked s l → fields k = term g l e

end RustM4.Written.Keys
