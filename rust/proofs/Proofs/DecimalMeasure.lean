import Proofs.DecimalArithmetic

/-! Extracted lexical conversion measures a sequence, including the digits
past the saturation point. A non-ASCII digit anywhere is a refusal. -/

namespace RustM3.Decimal

open Aeneas.Std katlang_kernel

private structure Meter (s : decimal.Scan) (p : Parts) : Prop where
  size : s.significant.val = p.ds.length
  places : s.places.val = p.places
  fraction : s.fraction = p.fraction
  exp : s.exponent = p.exponent
  sign : s.negative = p.negative
  power : s.power.val = min p.power 4194304

private theorem patternValue (n : Nat) :
    (⟨BitVec.ofNat 16 n⟩ : U16).val = n % 65536 := by
  exact BitVec.toNat_ofNat n 16

private theorem readUnit (s : decimal.Scan) (p : Parts) (u : U16) (m : Meter s p)
    (len : p.ds.length < 2097152) (f : p.places < 2097152) :
    ∃ o, decimal.measure_unit s u = .ok o ∧ Option.Rel Meter o (extend p u.val) := by
  have space := spaceForSource
  obtain ⟨ds,places,frac,exp,sign,pow⟩ := m
  have size := add_val s.significant 1#usize (by simp; omega)
  have pl := add_val s.places 1#usize (by simp; omega)
  unfold decimal.measure_unit
  split
  · exact ⟨_,rfl,by simp [extend]; exact .some ⟨ds,places,frac,exp,sign,pow⟩⟩
  · exact ⟨_,rfl,by simp [extend]; exact .some ⟨ds,places,frac,exp,sign,pow⟩⟩
  · exact ⟨_,rfl,by simp [extend]; exact .some ⟨ds,places,rfl,exp,sign,pow⟩⟩
  · exact ⟨_,rfl,by simp [extend]; exact .some ⟨ds,places,frac,rfl,sign,pow⟩⟩
  · exact ⟨_,rfl,by simp [extend]; exact .some ⟨ds,places,frac,exp,rfl,pow⟩⟩
  · rename_i h
    have other : u.val ≠ 95 ∧ u.val ≠ 43 ∧ u.val ≠ 46 ∧ u.val ≠ 101 ∧ u.val ≠ 45 := by
      simp [RustM2.eqval,patternValue] at *
      omega
    obtain ⟨a,b,c,d,e⟩ := other
    simp only [UScalar.le_equiv,show (48#u16).val = 48 by simp,show (57#u16).val = 57 by simp]
    by_cases valid : 48 ≤ u.val ∧ u.val ≤ 57
    · simp only [extend,a,b,c,d,e,or_self,ite_false,valid,and_self,ite_true]
      cases he : s.exponent
      · have pe : p.exponent = false := exp.symm.trans he
        simp only [pe,Bool.false_eq_true,ite_false]
        cases hf : s.fraction <;>
          simp only [bind_ok,lift,ite_true,Bool.false_eq_true,ite_false] <;>
          split <;> try split
        all_goals
          refine ⟨_,rfl,.some ⟨?_,?_,hf.symm.trans frac,rfl,sign,pow⟩⟩
        all_goals
          simp_all [appendDigit,bne_iff_ne,RustM2.eqval,UScalar.lt_equiv]
        all_goals grind
      · obtain ⟨v,hv,eq⟩ := exponent s.power (core.num.U16.saturating_sub u 48#u16)
          p.power pow (by rw [small_digit]; omega)
        rw [small_digit] at eq
        have pe : p.exponent = true := exp.symm.trans he
        simp only [pe,ite_true,lift,bind_ok,hv]
        exact ⟨_,rfl,.some ⟨ds,places,frac,rfl,sign,eq⟩⟩
    · simp only [extend,a,b,c,d,e,valid,or_self,ite_false]
      split
      · rw [ite_eq_right (by omega)]
        exact ⟨_,rfl,.none⟩
      · exact ⟨_,rfl,.none⟩

private theorem growth {p q : Parts} {u : Nat} (h : extend p u = some q) :
    q.ds.length ≤ p.ds.length + 1 ∧ q.places ≤ p.places + 1 := by
  unfold extend at h
  split_ifs at h <;> simp at h <;> subst q <;> simp [appendDigit]
  split <;> cases p.fraction <;> simp

structure Measures (d : decimal.Dimensions) (p : Parts) : Prop where
  size : d.significant.val = p.ds.length
  positive : d.positive.val = if p.negative then 6176 else 6176 + min p.power 4194304
  negative : d.negative.val = if p.negative then p.places + min p.power 4194304 else p.places
  len : p.ds.length ≤ 2097152
  places : p.places ≤ 2097152

private theorem loop (it : RustM2.Iter U16) (xs : List U16) (tail : RustM2.Rest it xs)
    (s : decimal.Scan) (p : Parts) (m : Meter s p)
    (len : p.ds.length + xs.length ≤ 2097152) (f : p.places + xs.length ≤ 2097152) :
    ∃ o, decimal.measure_loop it s = .ok o ∧ Option.Rel Measures o (parts p xs) := by
  induction xs generalizing it s p with
  | nil =>
    simp at len f
    rw [decimal.measure_loop,RustM2.exhausted tail,parts]
    have room := spaceForSource
    have pos := add_val decimal.BIAS s.power (by simp [decimal.BIAS,m.power]; omega)
    simp only [decimal.BIAS] at pos
    have neg := add_val s.places s.power (by rw [m.places,m.power]; omega)
    simp [m.sign,lift]
    split <;> rename_i sign <;>
      refine ⟨_,rfl,.some ⟨m.size,?_,?_,len,f⟩⟩
    all_goals simp [sign,pos,neg,m.places,m.power,decimal.BIAS]
  | cons u us ih =>
    simp only [List.length_cons] at len f
    obtain ⟨jt,get,rest⟩ := RustM2.more tail
    obtain ⟨o,one,rel⟩ := readUnit s p u m (by omega) (by omega)
    rw [decimal.measure_loop,get,parts]
    simp [one]
    generalize h : extend p u.val = step at rel ⊢
    cases rel with
    | none => exact ⟨_,rfl,.none⟩
    | some seen =>
      have := growth h
      exact ih jt rest _ _ seen (by omega) (by omega)

theorem measure (text : Slice U16) (limit : text.val.length ≤ 2097152) :
    ∃ o, decimal.measure text = .ok o ∧ Option.Rel Measures o (parts {} text.val) := by
  simp only [decimal.measure,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  apply loop _ _ (RustM2.rest_start text)
  · exact ⟨by simp,by simp,rfl,rfl,rfl,by simp⟩
  · simpa
  · simpa

end RustM3.Decimal
