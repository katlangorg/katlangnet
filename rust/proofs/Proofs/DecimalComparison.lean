import Proofs.DecimalConversion

/-! Numeric pattern equality compares scaled natural values. In particular
the sign of either zero is irrelevant, but the tree retains its quantum. -/

namespace RustM3.Decimal

open Aeneas.Std katlang_kernel

def Finite (m : decimal.Magnitude) : Prop :=
  m.coefficient.val < 10^34 ∧ m.quantum.val ≤ 12287

def Canonical (c q : Nat) : Prop :=
  c % 10 ≠ 0 ∨ c = 0 ∧ q = 6176

private theorem reduceLoop (n : Nat) (c : U128) (q : Usize)
    (pos : c.val ≠ 0) (bound : c.val < 10^n) (room : q.val + n ≤ Usize.max) :
    ∃ a b, decimal.reduced_loop c q = .ok (a,b) ∧
      a.val * 10^b.val = c.val * 10^q.val ∧ a.val % 10 ≠ 0 := by
  induction n generalizing c q with
  | zero => simp at bound; omega
  | succ n ih =>
    rw [pow_succ] at bound
    rw [decimal.reduced_loop]
    simp only [core.num.U128.is_multiple_of, UScalar.is_multiple_of, bind_ok, beq_iff_eq,
      show (10#u128).val = 10 by simp]
    split
    next exactDiv =>
      obtain ⟨d,div,divEq⟩ := RustBinder.total (U128.div_spec c (y := 10#u128) (by simp))
      simp at divEq
      have inc := add_val q 1#usize (by simp; omega)
      simp at inc
      obtain ⟨a,b,run,eq,rest⟩ := ih d (core.num.Usize.saturating_add q 1#usize)
        (by omega) (by omega) (by omega)
      refine ⟨a,b,by simp [div,lift,run],?_,rest⟩
      rw [eq,inc,pow_succ',←Nat.mul_assoc,show d.val * 10 = c.val by omega]
    next no =>
      exact ⟨c,q,rfl,rfl,no⟩

theorem reduce (m : decimal.Magnitude) (valid : Finite m) :
    ∃ r, decimal.reduced m = .ok r ∧ unscaled r = unscaled m ∧
      Canonical r.coefficient.val r.quantum.val := by
  unfold decimal.reduced
  split
  next zero =>
    exact ⟨_,rfl,by simp [unscaled,zero],.inr ⟨rfl,by simp [decimal.BIAS]⟩⟩
  next nz =>
    have pos : m.coefficient.val ≠ 0 := by simpa [RustM2.eqval] using nz
    obtain ⟨a,b,h,eq,no⟩ := reduceLoop 34 m.coefficient m.quantum pos valid.1
      (by have := valid.2; have := spaceForSource; omega)
    rw [h]
    simp [unscaled,Canonical,eq,no]

private theorem smaller {a b x y : Nat} (lt : x < y)
    (left : Canonical a x) (right : Canonical b y)
    (h : a * 10^x = b * 10^y) : False := by
  obtain ⟨n,eq⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt lt)
  have size : a = b * 10^n * 10 := by
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 10^x)
    rw [h,eq,pow_add,pow_succ]
    ring
  have multiple : a % 10 = 0 := by omega
  obtain ⟨zero,fixed⟩ := left.resolve_left (by simp [multiple])
  have other : b = 0 := by simpa [zero] using h.symm
  have fixed' := right.resolve_left (by simp [other])
  omega

theorem unique {a b x y : Nat} (left : Canonical a x) (right : Canonical b y)
    (h : a * 10^x = b * 10^y) : a = b ∧ x = y := by
  rcases Nat.lt_trichotomy x y with lt|eq|gt
  · exact False.elim (smaller lt left right h)
  · subst y
    exact ⟨Nat.eq_of_mul_eq_mul_right (by positivity) h,rfl⟩
  · exact False.elim (smaller gt right left h.symm)

theorem equality (left right : decimal.Magnitude) (l : Finite left) (r : Finite right) :
    decimal.equal left right = .ok (decide (unscaled left = unscaled right)) := by
  obtain ⟨a,fa,va,ca⟩ := reduce left l
  obtain ⟨b,fb,vb,cb⟩ := reduce right r
  have iff : unscaled a = unscaled b ↔
      a.coefficient.val = b.coefficient.val ∧ a.quantum.val = b.quantum.val :=
    ⟨unique ca cb, fun ⟨c,q⟩ => by simp [unscaled,c,q]⟩
  simp only [decimal.equal,fa,fb,bind_ok,←va,←vb]
  split <;> simp_all [RustM2.eqval]

private theorem shift_finite {c q a b : Nat} (h : shift c q = .finite a b) :
    a < 10^34 ∧ b ≤ 12287 := by
  dsimp only [shift] at h
  split at h
  next fits =>
    obtain ⟨hl,hr⟩ := Reading.finite.inj h
    rw [←hl,←hr]
    exact ⟨fits,min_le_right _ _⟩
  next => contradiction

private theorem normalized_finite {c q a b : Nat} (h : normalized c q = .finite a b) :
    a < 10^34 ∧ b ≤ 12287 := by
  unfold normalized at h
  split at h
  · contradiction
  · split at h <;> exact shift_finite h

private theorem represented_finite {ds : List Nat} {x y a b : Nat} (h : represent ds x y = .finite a b) :
    a < 10^34 ∧ b ≤ 12287 := by
  dsimp only [represent] at h
  split at h
  · cases h; exact ⟨by decide,min_le_right _ _⟩
  · split at h
    · contradiction
    · exact normalized_finite h

theorem finite_reading {xs : List U16} {a b : Nat} (h : literal xs = .finite a b) :
    a < 10^34 ∧ b ≤ 12287 := by
  unfold literal at h
  split at h
  · contradiction
  · unfold magnitude at h
    split at h <;> exact represented_finite h

theorem admitted {text : Slice U16} {m : decimal.Magnitude}
    (size : text.val.length ≤ 2097152) (ok : decimal.convert text = .ok (.Ok m)) : Finite m := by
  obtain ⟨r,run,spec⟩ := conversion text size
  rw [ok] at run
  have e : core.result.Result.Ok m = r := by simpa using run
  subst r
  exact finite_reading spec.symm

end RustM3.Decimal
