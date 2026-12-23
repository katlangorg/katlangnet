import Proofs.DecimalMeasure
import Proofs.DecimalRound
import Proofs.DecimalFinite

/-! Composition at the text boundary. The specification keeps unbounded
exponents. Beyond 2^22 either sign dominates the entire source, so no
saturation is observable even in the quantum of a written zero. -/

namespace RustM3.Decimal

open Aeneas.Std katlang_kernel

private theorem huge (c q : Nat) (big : q ≥ 12321) (nz : c > 0) : shift c q = .huge := by
  have large : 10^34 ≤ c * 10^(q-12287) := calc
    _ ≤ 10^(q-12287) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_left _ nz
  simp [shift]; exact large

private theorem atTop (c q : Nat) (big : q ≥ 12321) :
    normalized c q = if c = 0 then .tiny else .huge := by
  unfold normalized
  split
  · rfl
  · split
    · exact huge _ _ (by omega) (by decide)
    · exact huge _ _ big (by omega)

private theorem grows (ds : List Nat) (places power : Nat) (big : 4194304 ≤ power)
    (bound : places ≤ 2097152) :
    represent ds (6176 + power) places =
      if ds = [] then .finite 0 12287 else
        if evenRound ds (ds.length - (ds.length - 34)) = 0 then .tiny else .huge := by
  unfold represent
  have small : places - (6176 + power) = 0 := by omega
  have high : min (6176 + power - places) 12287 = 12287 := by omega
  simp only [small,high,Nat.max_zero,Nat.not_lt_of_ge (Nat.sub_le ds.length 34),ite_false]
  split
  · rfl
  · exact atTop _ _ (by omega)

private theorem shrinks (ds : List Nat) (places power : Nat) (big : 4194304 ≤ power)
    (bound : ds.length ≤ 2097152) :
    represent ds 6176 (places + power) = if ds = [] then .finite 0 0 else .tiny := by
  have small : 6176 - (places + power) = 0 := by omega
  have tiny : ds.length < max (ds.length - 34) (places + power - 6176) := by omega
  simp [represent,small,tiny]

theorem saturation {p : Parts} {d : decimal.Dimensions} (m : Measures d p) :
    magnitude p = represent p.ds d.positive.val d.negative.val := by
  rw [m.positive,m.negative]
  unfold magnitude
  rcases Nat.le_total p.power 4194304 with h|h
  · rw [min_eq_left h]; split <;> rfl
  rw [min_eq_right h]
  split
  · rw [shrinks _ _ _ h m.len,shrinks _ _ _ (le_refl _) m.len]
  · rw [grows _ _ _ h m.places,grows _ _ _ (le_refl _) m.places]

private theorem preserved {p : Parts} {us : List U16} {q : Parts} (e : p.exponent = true)
    (h : parts p us = some q) : p.ds = q.ds := by
  induction us generalizing p with
  | nil => simp [parts] at h; rw [h]
  | cons u us ih =>
    rw [parts] at h
    obtain ⟨step,one,rest⟩ := Option.bind_eq_some_iff.mp h
    have forward := ih (p := step)
    unfold extend at one
    split_ifs at one <;> simp [e] at one <;> subst step <;> exact forward (by first | rfl | exact e) rest

private theorem digits_agree {p : Parts} {us : List U16} {q : Parts} (e : p.exponent = false)
    (h : parts p us = some q) : significant p.ds us = q.ds := by
  induction us generalizing p with
  | nil => simp [parts] at h; simp [significant,h]
  | cons u us ih =>
    rw [parts] at h
    obtain ⟨step,one,rest⟩ := Option.bind_eq_some_iff.mp h
    have forward := ih (p := step)
    unfold extend at one
    simp only [e,Bool.false_eq_true,ite_false] at one
    have held := preserved (p := step) (q := q) (us := us)
    rw [significant]
    split_ifs at one <;> cases one
    all_goals first
      | rw [ite_eq_left (by omega)]; exact held rfl rest
      | rw [ite_eq_right (by omega),ite_eq_left (by omega)]; exact forward rfl rest
      | rw [ite_eq_right (by omega),ite_eq_right (by omega)]; exact forward (by first | rfl | exact e) rest

private theorem larger (x y : Usize) :
    ∃ choice, (if x > y then Result.ok x else Result.ok y) = .ok choice ∧
      choice.val = max x.val y.val := by
  split
  next greater => exact ⟨_,rfl,(max_eq_left (le_of_lt (show y.val < x.val from greater))).symm⟩
  next small => exact ⟨_,rfl,(max_eq_right (Nat.le_of_not_gt small)).symm⟩

theorem conversion (text : Slice U16) (bound : text.val.length ≤ 2097152) :
    ∃ r, decimal.convert text = .ok r ∧ observe r = literal text.val := by
  obtain ⟨size,run,shape⟩ := measure text bound
  simp only [decimal.convert,run,bind_ok,literal]
  generalize partsEq : parts {} text.val = ps at shape ⊢
  cases shape with
  | none => exact ⟨_,rfl,rfl⟩
  | @some d p m =>
    have digits := digits_agree (p := {}) rfl partsEq
    simp only [saturation m,represent]
    have empty : d.significant = 0#usize ↔ p.ds = [] := by simp [RustM2.eqval,m.size]
    by_cases zero : p.ds = []
    · simp only [empty.mpr zero,zero,ite_true,lift,bind_ok]
      split
      next over =>
        have q : 12287 < d.positive.val - d.negative.val := by
          simpa [UScalar.lt_equiv,sub_val,decimal.MAX_QUANTUM] using over
        exact ⟨_,rfl,by simp [observe,decimal.MAX_QUANTUM,min_eq_right (le_of_lt q)]⟩
      next fits =>
        have q : d.positive.val - d.negative.val ≤ 12287 := by
          simpa [UScalar.lt_equiv,sub_val,decimal.MAX_QUANTUM] using fits
        exact ⟨_,rfl,by simp [observe,sub_val,min_eq_left q]⟩
    have nz := mt empty.mp zero
    obtain ⟨discard,chosen,exactCount⟩ := larger
      (core.num.Usize.saturating_sub d.significant decimal.PRECISION)
      (core.num.Usize.saturating_sub d.negative d.positive)
    simp only [nz,zero,ite_false,lift,bind_ok,chosen]
    simp only [sub_val,decimal.PRECISION,m.size,show (34#usize).val = 34 by simp] at exactCount
    rw [← exactCount,←m.size]
    split
    next tiny =>
      exact ⟨_,rfl,by rw [ite_eq_left (show d.significant.val < discard.val from tiny)]; rfl⟩
    next enough =>
      have fits : discard.val ≤ d.significant.val := Nat.le_of_not_gt enough
      rw [ite_eq_right (not_lt_of_ge fits)]
      have room := spaceForSource
      have positive : d.positive.val ≤ 4200480 := by rw [m.positive]; split <;> omega
      have lim := m.len
      have len := m.size
      have plus := add_val d.positive discard (by omega)
      have cap : (core.num.Usize.saturating_sub d.significant discard).val ≤ 34 := by
        rw [sub_val]; omega
      obtain ⟨c,rounded,view,prec⟩ := rounding text _ cap bound
      change c.val = evenRound (significant [] text.val) _ at view
      rw [digits,sub_val] at view
      have result := finish c (core.num.Usize.saturating_sub
        (core.num.Usize.saturating_add d.positive discard) d.negative) prec
        (by rw [sub_val,plus]; omega)
      rw [sub_val,plus,view] at result
      simpa only [lift,bind_ok,rounded] using result

end RustM3.Decimal
