import Proofs.DecimalArithmetic

/-! A carry and the upper quantum clamp preserve the scaled integer.
The specification multiplies by a power of ten and checks precision once.
The machine instead stops before the first overflowing shift. -/

namespace RustM3.Decimal

open Aeneas.Std katlang_kernel

theorem shiftOverflow (c q : Nat) (high : q > 12287) (large : 10^33 ≤ c) :
    shift c q = .huge := by
  have p : 10^1 ≤ 10^(q-12287) := Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.mul_le_mul large p
  unfold shift
  simp only [ite_eq_right (show ¬c * 10^(q-12287) < 10^34 by omega)]

private theorem shiftStep (c q : Nat) (high : q > 12287) :
    shift c q = shift (c * 10) (q-1) := by
  unfold shift
  rw [show q-12287 = (q-1-12287)+1 by omega,pow_succ', ←Nat.mul_assoc]
  rw [min_eq_right (by omega : 12287 ≤ q),min_eq_right (by omega : 12287 ≤ q - 1)]

theorem shift_loop (c : U128) (q : Usize) (fits : c.val < 10^34) :
    ∃ r, decimal.finite_loop c q = .ok r ∧ observe r = shift c.val q.val := by
  rw [decimal.finite_loop]
  split
  next high =>
    have bound : q.val > 12287 := by simpa [UScalar.lt_equiv,decimal.MAX_QUANTUM] using high
    obtain ⟨d,divide,eq⟩ := RustBinder.total (U128.div_spec decimal.CARRY (y := 10#u128)
      (by simp))
    have value : d.val = 10^33 := by simpa [decimal.CARRY] using eq
    simp only [divide,bind_ok]
    split
    next large =>
      have lt : 10^33 ≤ c.val := by rw [← value]; exact large
      exact ⟨_,rfl,(shiftOverflow c.val q.val bound lt).symm⟩
    next small =>
      have lt : c.val < 10^33 := by rw [← value]; exact Nat.lt_of_not_ge small
      have := room128
      obtain ⟨next,mul,scaled⟩ := mul128 c (by omega)
      have recur := shift_loop next (core.num.Usize.saturating_sub q 1#usize) (by omega)
      rw [scaled,sub_val,show (1#usize).val = 1 by simp,←shiftStep _ _ bound] at recur
      simpa only [lift,mul,bind_ok] using recur
  next low =>
    have bound : q.val ≤ 12287 := by simpa [UScalar.lt_equiv,decimal.MAX_QUANTUM] using low
    refine ⟨_,rfl,?_⟩
    simp [observe,shift,Nat.sub_eq_zero_of_le bound,min_eq_left bound]
    exact fits
termination_by q.val
decreasing_by rw [sub_val]; simp; omega

theorem finish (c : U128) (q : Usize) (fits : c.val ≤ 10^34) (room : q.val < Usize.max) :
    ∃ r, decimal.finite c q = .ok r ∧ observe r = normalized c.val q.val := by
  unfold decimal.finite
  by_cases zero : c = 0#u128
  · simp [zero,normalized,observe]
  have nz : c.val ≠ 0 := by simpa [RustM2.eqval] using zero
  have carry : decimal.CARRY.val = 10^34 := by simp [decimal.CARRY]
  simp only [zero,ite_false,normalized,nz]
  split
  next big =>
    obtain ⟨d,divide,eq⟩ := RustBinder.total (U128.div_spec c (y := 10#u128) (by simp))
    have cv : c.val = 10^34 := by rw [big,carry]
    have value : d.val = 10^33 := by simpa [cv] using eq
    have inc := add_val q 1#usize (by simp; omega)
    have recur := shift_loop d (core.num.Usize.saturating_add q 1#usize) (by omega)
    simpa [value,inc,cv,divide,lift] using recur
  next low =>
    have diff : c.val ≠ 10^34 := by rw [←carry]; exact mt RustM2.eqval.mpr low
    rw [ite_eq_right diff]
    simpa using shift_loop c q (by omega)

end RustM3.Decimal
