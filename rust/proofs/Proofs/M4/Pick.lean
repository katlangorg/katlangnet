import Proofs.M4.Sections

namespace RustM4.Access

open Aeneas.Std katlang_kernel

variable {i mid j hi : Usize} {l : Slice Requirement} {g : graph.Graph}
variable {a b : Requirement} {xs ys zs : List Requirement} {choose : Bool}

def Choice (g : graph.Graph) : List Requirement → List Requirement → Bool → Prop
  | [], [], _ => False
  | [], _::_, c => c = true
  | _::_, [], c => c = false
  | x::_, y::_, c => c = earlier g y x

theorem choseLeft (use : Choice g (a::xs) ys false) (rest : Interleave g xs ys zs) :
    Interleave g (a::xs) ys (a::zs) := by
  cases ys with
  | nil => exact .leftOnly rest
  | cons _ _ => exact .left (Eq.symm use) rest

theorem choseRight (use : Choice g xs (b::ys) true) (rest : Interleave g xs ys zs) :
    Interleave g xs (b::ys) (b::zs) := by
  cases xs with
  | nil => exact .rightOnly rest
  | cons _ _ => exact .right (Eq.symm use) rest

theorem pick (g : graph.Graph) (left : i.val ≤ mid.val)
    (between : mid.val ≤ j.val) (right : j.val ≤ hi.val) (limit : hi.val ≤ l.val.length)
    (active : i.val < mid.val ∨ j.val < hi.val) :
    ∃ c, exposure.settle.take_right g l i mid j hi = .ok c ∧
      Choice g (sectionOf l.val i.val mid.val) (sectionOf l.val j.val hi.val) c ∧
      (if c then j.val < hi.val else i.val < mid.val) := by
  have bound := between.trans (right.trans limit)
  rcases Nat.lt_or_eq_of_le right with r|r
  · rcases Nat.lt_or_eq_of_le left with lft|lft
    · refine ⟨earlier g l.val[j.val] l.val[i.val],?_,?_,by split <;> assumption⟩
      · simp [exposure.settle.take_right,UScalar.le_equiv,not_le.mpr r,not_le.mpr lft,fetch,
          List.getElem?_eq_getElem (lft.trans_le bound),
          List.getElem?_eq_getElem (r.trans_le limit),before]
      rw [head lft bound,head r limit];rfl
    refine ⟨true,?_,?_,r⟩
    · simp [exposure.settle.take_right,UScalar.le_equiv,not_le.mpr r,lft]
    rw [lft,empty,head r limit];rfl
  · have lft : i.val < mid.val := active.resolve_right (by omega)
    refine ⟨false,?_,?_,lft⟩
    · simp [exposure.settle.take_right,UScalar.le_equiv,r]
    rw [r,empty,head lft bound];rfl

end RustM4.Access
