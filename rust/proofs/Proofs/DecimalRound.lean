import Proofs.DecimalArithmetic

/-! Rounding proof for the retained prefix, next digit and all remaining
digits. The view computes directly on lists. It is independent of the four
machine fields maintained by the scan. -/

namespace RustM3.Decimal

open Aeneas.Std katlang_kernel

theorem digits_append (ds : List Nat) (d : Nat) :
    digitsValue (ds ++ [d]) = 10 * digitsValue ds + d := by
  simp [digitsValue]

theorem digits_bound {ds : List Nat} (good : ∀ x ∈ ds, x < 10) :
    digitsValue ds < 10 ^ ds.length := by
  induction ds using List.reverseRecOn with
  | nil => simp [digitsValue]
  | append_singleton ds d ih =>
    simp at good
    have := ih (fun x mem => good x (.inl mem))
    have ld := good d (.inr rfl)
    rw [digits_append]
    simp only [List.length_append,List.length_cons,List.length_nil,pow_succ]
    omega

theorem kept_bound {ds : List Nat} (good : ∀ x ∈ ds, x < 10) (k : Nat) :
    digitsValue (ds.take k) < 10 ^ k := by
  refine lt_of_lt_of_le (digits_bound (fun d hd => good _ (List.mem_of_mem_take hd))) ?_
  exact Nat.pow_le_pow_right (by decide) (by simp)

private structure Retained (s : decimal.Round) (ds : List Nat) (k : Nat) : Prop where
  seen : s.seen.val = ds.length
  value : s.coefficient.val = digitsValue (ds.take k)
  guard : s.guard.val = guardDigit (ds.drop k)
  sticky : s.sticky = inexactTail (ds.drop k)
  good : ∀ x ∈ ds, x < 10

private theorem next_tail (ds : List Nat) (k d : Nat) (lt : k < ds.length) :
    guardDigit ((ds ++ [d]).drop k) = guardDigit (ds.drop k) ∧
    inexactTail ((ds ++ [d]).drop k) = (inexactTail (ds.drop k) || d != 0) := by
  rw [List.drop_append_of_le_length (Nat.le_of_lt lt)]
  have nonempty : ds.drop k ≠ [] := by simp; omega
  cases h : ds.drop k with
  | nil => contradiction
  | cons x xs => simp [guardDigit,inexactTail]

private theorem retain (s : decimal.Round) (ds : List Nat) (k : Usize)
    (r : Retained s ds k.val) (cap : k.val ≤ 34) (n : ds.length < 2097152)
    (digit : U16) (digitBound : digit.val < 10) :
    ∃ t, decimal.keep_digit s digit k = .ok (some t) ∧ Retained t (ds ++ [digit.val]) k.val := by
  have room := spaceForSource
  have seen := add_val s.seen 1#usize (by rw [r.seen]; simp; omega)
  have length : (core.num.Usize.saturating_add s.seen 1#usize).val = (ds ++ [digit.val]).length := by
    simp [seen,r.seen]
  have good : ∀ x ∈ ds ++ [digit.val], x < 10 := by
    intro x h
    rcases List.mem_append.mp h with old|here
    · exact r.good _ old
    · simpa [List.mem_singleton.mp here] using digitBound
  unfold decimal.keep_digit
  split
  next more =>
    have lt : ds.length < k.val := by rw [← r.seen]; exact more
    have coeff := r.value
    have enough := List.take_of_length_le (le_of_lt lt)
    rw [enough] at coeff
    have small : s.coefficient.val < 10 ^ 34 := by
      rw [coeff]
      exact lt_of_lt_of_le (digits_bound r.good) (Nat.pow_le_pow_right (by decide) (by omega))
    have big := room128
    obtain ⟨prod,times,mult⟩ := mul128 s.coefficient (by omega)
    obtain ⟨sum,plus,add⟩ := add128 prod (core.convert.num.FromU128U16.from digit) (by simp; omega)
    have all : (ds ++ [digit.val]).length ≤ k.val := by simp; omega
    simp only [lift,bind_ok,times,plus]
    refine ⟨_,rfl,⟨length,?_,?_,?_,good⟩⟩
    · simp [add,mult,coeff,List.take_of_length_le all,digits_append,Nat.mul_comm]
    · simpa only [List.drop_eq_nil_of_le all,List.drop_eq_nil_of_le (le_of_lt lt)] using r.guard
    · simpa only [List.drop_eq_nil_of_le all,List.drop_eq_nil_of_le (le_of_lt lt)] using r.sticky
  next atOrPast =>
    have past : k.val ≤ ds.length := by rw [← r.seen]; exact Nat.le_of_not_gt atOrPast
    have unchanged : digitsValue ((ds ++ [digit.val]).take k.val) = s.coefficient.val := by
      rw [List.take_append_of_le_length past,r.value]
    split
    next atGuard =>
      have e : ds.length = k.val := r.seen.symm.trans (congrArg UScalar.val atGuard)
      have found : (ds ++ [digit.val]).drop k.val = [digit.val] := by simp [← e]
      simp only [bind_ok,lift]
      refine ⟨_,rfl,⟨length,unchanged.symm,by rw [found]; rfl,?_,good⟩⟩
      rw [found,r.sticky,← e,List.drop_length]
      rfl
    next later =>
      have strict : k.val < ds.length := by
        have := mt RustM2.eqval.mpr later
        rw [r.seen] at this
        omega
      obtain ⟨guard,sticky⟩ := next_tail ds k.val digit.val strict
      split <;> rename_i nz <;> simp only [bind_ok,lift] <;>
        refine ⟨_,rfl,⟨length,unchanged.symm,r.guard.trans guard.symm,?_,good⟩⟩
      all_goals simp [bne_iff_ne,RustM2.eqval] at nz
      all_goals rw [sticky]; simp [nz,r.sticky,bne_iff_ne]

private theorem roundUnit (s : decimal.Round) (ds : List Nat) (k : Usize)
    (r : Retained s ds k.val) (cap : k.val ≤ 34) (n : ds.length < 2097152) (u : U16) :
    ∃ t, decimal.keep_unit s u k = .ok (some t) ∧
      Retained t (if 48 ≤ u.val ∧ u.val ≤ 57 then appendDigit ds u.val else ds) k.val := by
  unfold decimal.keep_unit
  simp only [UScalar.le_equiv,show (48#u16).val = 48 by simp,show (57#u16).val = 57 by simp]
  by_cases valid : 48 ≤ u.val ∧ u.val ≤ 57
  · have step := retain s ds k r cap n (core.num.U16.saturating_sub u 48#u16)
      (by rw [small_digit]; omega)
    rw [small_digit] at step
    simp only [valid.1,valid.2,and_self,ite_true,bind_ok,lift,RustM2.eqval,r.seen,
      show (48#u16).val = 48 by simp,show (0#usize).val = 0 by simp,
      List.length_eq_zero_iff,appendDigit]
    by_cases zero : u.val = 48
    · by_cases empty : ds = []
      · simp only [zero,empty,ite_true,and_self] at *
        exact ⟨_,rfl,r⟩
      · simpa [zero,empty] using step
    · simpa [zero] using step
  · rw [ite_eq_right valid]
    split
    · rw [ite_eq_right (by omega)]
      exact ⟨s,by simp,r⟩
    · exact ⟨s,by simp,r⟩

private theorem finish (s : decimal.Round) (ds : List Nat) (k : Nat)
    (r : Retained s ds k) (cap : k ≤ 34) :
    ∃ c, decimal.finish_rounding s = .ok (some c) ∧
      c.val = evenRound ds k ∧ c.val ≤ 10^34 := by
  have b : s.coefficient.val < 10^34 := by
    rw [r.value]
    exact lt_of_lt_of_le (kept_bound r.good k) (Nat.pow_le_pow_right (by decide) cap)
  have room := room128
  obtain ⟨inc,plus,eq⟩ := add128 s.coefficient 1#u128 (by simp; omega)
  obtain ⟨rem,operation,parity⟩ := RustBinder.total
    (U128.rem_spec s.coefficient (y := 2#u128) (by simp))
  simp at eq parity
  simp only [decimal.finish_rounding,evenRound,←r.value,←r.guard,←r.sticky,
    plus,operation,bind_ok]
  split <;> repeat' split
  all_goals refine ⟨_,rfl,?_,?_⟩
  all_goals simp [UScalar.lt_equiv,RustM2.eqval,increment] at *
  all_goals first | omega | grind

private theorem roundingLoop (xs : List U16) (it : RustM2.Iter U16) (rest : RustM2.Rest it xs)
    (s : decimal.Round) (ds : List Nat) (k : Usize) (r : Retained s ds k.val)
    (cap : k.val ≤ 34) (n : ds.length + xs.length ≤ 2097152) :
    ∃ c, decimal.rounded_loop it k s = .ok (some c) ∧
      c.val = evenRound (significant ds xs) k.val ∧ c.val ≤ 10^34 := by
  induction xs generalizing it s ds with
  | nil =>
    rw [decimal.rounded_loop,RustM2.exhausted rest,significant]
    simpa using finish s ds k.val r cap
  | cons u us ih =>
    obtain ⟨jt,get,tail⟩ := RustM2.more rest
    simp only [List.length_cons] at n
    rw [decimal.rounded_loop,get,significant]
    by_cases exp : u = 101#u16
    · simpa [exp] using finish s ds k.val r cap
    obtain ⟨t,run,h⟩ := roundUnit s ds k r cap (by omega) u
    have ne : u.val ≠ 101 := by simpa [RustM2.eqval] using exp
    simp [exp,ne,run]
    split <;> rename_i cond
    · rw [ite_eq_left cond] at h
      apply ih jt tail t _ h
      unfold appendDigit
      split <;> simp <;> omega
    · rw [ite_eq_right cond] at h
      exact ih jt tail t ds h (by omega)

theorem rounding (text : Slice U16) (k : Usize) (cap : k.val ≤ 34)
    (n : text.val.length ≤ 2097152) :
    ∃ c, decimal.rounded text k = .ok (some c) ∧
      c.val = evenRound (significant [] text.val) k.val ∧ c.val ≤ 10^34 := by
  simp only [decimal.rounded,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  apply roundingLoop _ _ (RustM2.rest_start text) _ _ _ _ cap (by simpa)
  exact ⟨by simp,by simp [digitsValue],by simp [guardDigit],by simp [inexactTail],by simp⟩

end RustM3.Decimal
