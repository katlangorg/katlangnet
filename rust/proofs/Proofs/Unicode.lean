import Proofs.Primitives
import Relations.Lexical

/-! Source units are classified independently by the parity of the number of
UCD interval boundaries at or below them. The data (UCD 16.0.0) is an input
to the specification. Sortedness, lookup and termination are checked here. -/

namespace RustM3

open Aeneas.Std katlang_kernel

theorem spaceForSource : 4294967295 ≤ Usize.max := by
  rcases Usize.bounds_eq with h|h <;> rw [h] <;> simp [U32.max,U64.max,U32.numBits,U64.numBits]

theorem sub_val (x y : Usize) :
    (core.num.Usize.saturating_sub x y).val = x.val - y.val := by
  have hx := x.hBounds
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val, Nat.zero_max,
    BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hx)

theorem add_val (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    (core.num.Usize.saturating_add x y).val = x.val + y.val := by
  simp only [core.num.Usize.saturating_add, UScalar.saturating_add, UScalar.val, UScalar.max,
    BitVec.toNat_ofNat]
  simp only [Usize.max, Usize.numBits, UScalar.val] at h
  rw [min_eq_right h, Nat.mod_eq_of_lt (by omega)]

private theorem before {cuts : List U16} (u : U16) (ordered : cuts.Pairwise (· < ·))
    {i : Nat} (h : i < cuts.length) :
    i < rank cuts u ↔ ¬ u < cuts[i] := by
  unfold rank
  constructor
  · intro lt
    have := List.not_of_lt_findIdx lt
    simpa [UScalar.lt_equiv] using this
  intro le
  by_contra! hle
  have bound := lt_of_le_of_lt hle h
  have hs := ((List.findIdx_eq bound).mp rfl).1
  simp only [decide_eq_true_eq] at hs
  rcases hle.eq_or_lt with he|hl
  · apply le
    subst i
    exact hs
  · exact le (lt_trans (show u < cuts[_] from hs)
      (List.pairwise_iff_getElem.mp ordered _ _ bound h hl))

private theorem lookup (u : U16) (cuts : Slice U16) (ordered : cuts.val.Pairwise (· < ·))
    (lo hi : Usize) (left : lo.val ≤ rank cuts.val u) (right : rank cuts.val u ≤ hi.val)
    (bound : hi.val ≤ cuts.val.length) :
    unicode.member_loop u cuts lo hi = .ok (included cuts.val u) := by
  rw [unicode.member_loop]
  split
  next lt =>
    have l : lo.val < hi.val := lt
    have max := cuts.property
    obtain ⟨step, div, half⟩ := RustBinder.total (Usize.div_spec
      (core.num.Usize.saturating_sub hi lo) (y := 2#usize) (by simp))
    simp only [sub_val, show (2#usize).val = 2 by simp] at half
    let mid := core.num.Usize.saturating_add lo step
    have m : mid.val = lo.val + step.val := add_val lo step (by omega)
    have h : mid.val < cuts.val.length := by omega
    simp only [lift, bind_ok, div, RustM2.readAt]
    rw [List.getElem?_eq_getElem h]
    simp only
    split
    next less =>
      have rb := (before u ordered h).not.mpr (not_not.mpr less)
      exact lookup u cuts ordered lo mid left (by omega) (by omega)
    next ge =>
      have rb := (before u ordered h).mpr ge
      have inc := add_val mid 1#usize (by simp; omega)
      exact lookup u cuts ordered (core.num.Usize.saturating_add mid 1#usize) hi
        (by rw [inc]; simpa using rb) right bound
  next ge =>
    have l : ¬ lo.val < hi.val := ge
    obtain ⟨bit, rem, parity⟩ := RustBinder.total (Usize.rem_spec lo (y := 2#usize) (by simp))
    simp [rem, included, RustM2.eqval, parity, show rank cuts.val u = lo.val by omega]
termination_by hi.val - lo.val
decreasing_by
  all_goals dsimp only [mid] at *
  all_goals simp only [sub_val, show (2#usize).val = 2 by simp] at half
  all_goals try simp only [show (1#usize).val = 1 by simp] at *
  all_goals omega

theorem member (u : U16) (cuts : Slice U16) (ordered : cuts.val.Pairwise (· < ·)) :
    unicode.member u cuts = .ok (included cuts.val u) := by
  apply lookup u cuts ordered
  · simp
  · simp only [Slice.len_val, rank]
    exact List.findIdx_le_length
  · simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem letters : unicode.data.LETTERS.val.Pairwise (· < ·) := by
  apply List.IsChain.pairwise
  decide +kernel

private theorem digits : unicode.data.DIGITS.val.Pairwise (· < ·) := by
  apply List.IsChain.pairwise
  decide +kernel

theorem unicode_start (u : U16) : unicode.start u = .ok (initial u) := by
  unfold unicode.start initial
  rw [member u _ letters]
  simp only [UScalar.lt_equiv,UScalar.le_equiv,RustM2.eqval]
  split <;> repeat' split
  all_goals simp at *
  all_goals omega

theorem unicode_digit (u : U16) : unicode.digit u = .ok (decimalDigit u) := by
  unfold unicode.digit decimalDigit
  rw [member u _ digits]
  simp only [UScalar.lt_equiv,UScalar.le_equiv]
  split <;> repeat' split
  all_goals simp at *
  all_goals omega

end RustM3
