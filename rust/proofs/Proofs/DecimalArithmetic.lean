import Relations.Decimal
import Proofs.Unicode

/-! Arithmetic and range invariants of the literal judgement. -/

namespace RustM3.Decimal

open Aeneas.Std katlang_kernel

theorem small_digit (u : U16) :
    (core.num.U16.saturating_sub u 48#u16).val = u.val - 48 := by
  have b := u.hBounds
  simp only [core.num.U16.saturating_sub, UScalar.saturating_sub, Nat.zero_max,
    show (48#u16).val = 48 by simp]
  exact (BitVec.toNat_ofNat (u.val - 48) 16).trans
    (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) b))

theorem mul128 (x : U128) (bound : x.val * 10 ≤ U128.max) :
    ∃ y, U128.checked_mul x 10#u128 = some y ∧ y.val = x.val * 10 := by
  obtain ⟨y,h,hv⟩ := RustBinder.total (U128.mul_spec (x := x) (y := 10#u128)
    (by simpa using bound))
  change UScalar.mul x 10#u128 = .ok y at h
  exact ⟨y,by simp only [U128.checked_mul, core.num.checked_mul_UScalar,h]; rfl,by simpa using hv⟩

theorem add128 (x y : U128) (bound : x.val + y.val ≤ U128.max) :
    ∃ z, U128.checked_add x y = some z ∧ z.val = x.val + y.val := by
  obtain ⟨z,h,hv⟩ := RustBinder.total (U128.add_spec (x := x) (y := y) bound)
  exact ⟨z,by simp only [U128.checked_add, core.num.checked_add_UScalar,h]; rfl,hv⟩

theorem room128 : 10^35 < U128.max := by rw [U128.max_eq]; decide

theorem exponent (acc : Usize) (d : U16) (n : Nat) (eq : acc.val = min n 4194304)
    (digit : d.val < 10) :
    ∃ x, decimal.exponent_step acc d = .ok x ∧ x.val = min (10*n + d.val) 4194304 := by
  unfold decimal.exponent_step
  split
  next big =>
    refine ⟨_,rfl,?_⟩
    have big' : 4194304 ≤ acc.val := by simpa [UScalar.le_equiv] using big
    omega
  next small =>
    have sm : acc.val < 4194304 := by simpa [UScalar.le_equiv] using small
    have space := spaceForSource
    obtain ⟨x,h,hx⟩ := RustBinder.total (Usize.mul_spec (x := acc) (y := 10#usize)
      (by simp; omega))
    change UScalar.mul acc 10#usize = .ok x at h
    have times : Usize.checked_mul acc 10#usize = some x := by
      simp only [Usize.checked_mul, core.num.checked_mul_UScalar,h]; rfl
    simp at hx
    have plus := add_val x (core.convert.num.FromUsizeU16.from d) (by simp; omega)
    simp only [core.convert.num.FromUsizeU16.from_val_eq] at plus
    simp only [times,lift,bind_ok]
    split <;> refine ⟨_,rfl,?_⟩ <;> simp [UScalar.lt_equiv] at * <;> omega

end RustM3.Decimal
