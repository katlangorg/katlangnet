import Relations.M4.Written

/-! Proofs about the Charon/Aeneas translation of lower.rs and graph.rs.
The only library assumptions are the pinned Aeneas models, including
platform-sized indices. These lemmas do not assume a 64-bit platform. -/

namespace RustM4

open Aeneas.Std katlang_kernel

theorem offset (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    (core.num.Usize.saturating_add x y).val = x.val + y.val := by
  simp only [core.num.Usize.saturating_add, UScalar.saturating_add, UScalar.val, UScalar.max,
    BitVec.toNat_ofNat]
  simp only [Usize.max, Usize.numBits, UScalar.val] at h
  rw [min_eq_right h, Nat.mod_eq_of_lt (by omega)]

theorem arm_total (r : lower.Region) (b : raw.Clause) (space : Fits r b) :
    ∃ a, lower.Region.arm r b = .ok a ∧ WrittenArm r b a := by
  unfold Fits at space
  simp only [lower.Region.arm, lower.Region.signature, lower.Region.body, lower.Region.locate,
    lift, bind_ok]
  exact ⟨_, rfl, offset _ _ space.1, offset _ _ space.2, rfl, rfl, rfl, rfl⟩

theorem arm_exact (r : lower.Region) (b : raw.Clause) (space : Fits r b) (a : graph.Arm) :
    lower.Region.arm r b = .ok a ↔ WrittenArm r b a := by
  obtain ⟨y, eq, hy⟩ := arm_total r b space
  rw [eq]
  constructor
  · intro h
    cases Result.ok_injective h
    exact hy
  intro ha
  apply congrArg Result.ok
  cases a
  cases y
  simp only [WrittenArm] at ha hy
  obtain ⟨a1,a2,a3,a4,a5,a6⟩ := ha
  obtain ⟨b1,b2,b3,b4,b5,b6⟩ := hy
  congr 1
  · exact UScalar.eq_of_val_eq (b2.trans a2.symm)
  · exact UScalar.eq_of_val_eq (b1.trans a1.symm)
  · exact b3.trans a3.symm
  · exact b4.trans a4.symm
  · exact b5.trans a5.symm
  · exact b6.trans a6.symm

theorem stored_number (a b : graph.Number) :
    graph.Number.same_representation a b = .ok (decide (a.val = b.val)) := by
  simp [graph.Number.same_representation, UScalar.eq_equiv]

theorem stored_injective {a b : graph.Number} {s t : Bool} {c q d e : Nat}
    (l : Representable c q) (r : Representable d e)
    (x : FiniteRecord s c q a) (y : FiniteRecord t d e b) :
    SameWrittenNumber a b ↔ s = t ∧ c = d ∧ q = e := by
  unfold FiniteRecord at x y
  unfold Representable at l r
  unfold SameWrittenNumber
  cases s <;> cases t <;> simp at x y ⊢ <;> omega

private theorem joined (a b : U128) : (a ||| b).val = (a.val ||| b.val) :=
  BitVec.toNat_or ..

private theorem joined_fields (s : Bool) (x y : Nat) (h : Representable x y) :
    ((if s then 2^127 else 0) ||| (y <<< 113) ||| x) =
      (if s then 2^127 else 0) + y * 2^113 + x := by
  unfold Representable at h
  have hc : x < 2^113 := by omega
  rw [Nat.or_assoc, ← Nat.shiftLeft_add_eq_or_of_lt hc, Nat.shiftLeft_eq]
  have hq : y * 2^113 + x < 2^127 := by omega
  cases s
  · simp
  · simp only [↓reduceIte, Nat.add_assoc]
    simpa only [Nat.mul_one] using (Nat.two_pow_add_eq_or_of_lt hq 1).symm

private theorem field (q : Usize) (h : q.val ≤ 12287) :
    ∃ z, (UScalar.cast .U128 q <<< 113#i32) = .ok z ∧ z.val = q.val <<< 113 := by
  let x := UScalar.cast .U128 q
  refine ⟨⟨x.bv <<< 113⟩, rfl, ?_⟩
  have eq : x.val = q.val := UScalar.cast_val_mod_pow_of_inBounds_eq .U128 q
    (show q.val < 2^128 from by omega)
  change (x.bv <<< 113).toNat = _
  rw [BitVec.toNat_shiftLeft, UScalar.bv_toNat, eq]
  apply Nat.mod_eq_of_lt
  change q.val <<< 113 < 2^128
  rw [Nat.shiftLeft_eq]
  omega

set_option maxRecDepth 4096 in
theorem stored_record (m : decimal.Magnitude) (s : Bool)
    (ok : Representable m.coefficient.val m.quantum.val) :
    ∃ n, lower.stored m s = .ok n ∧ FiniteRecord s m.coefficient.val m.quantum.val n := by
  obtain ⟨q,shift,hq⟩ := field m.quantum ok.2
  have sg : ∃ sign, (if s then 1#u128 <<< 127#i32 else Result.ok 0#u128) = .ok sign ∧
      sign.val = (if s then 2^127 else 0) := by
    cases s
    · exact ⟨0#u128, rfl, rfl⟩
    · exact ⟨⟨BitVec.ofNat 128 (2^127)⟩, rfl, rfl⟩
  obtain ⟨sign, hs, hv⟩ := sg
  refine ⟨sign ||| q ||| m.coefficient, ?_, ?_⟩
  · simp only [lower.stored,bind_ok,hs,lift,shift]
  · unfold FiniteRecord
    rw [joined, joined, hv, hq]
    exact joined_fields s _ _ ok

set_option maxRecDepth 4096 in
theorem literal_record (doc : raw.Document) (i : lexer.NumberId) (s : Bool)
    (m : decimal.Magnitude) (get : doc.numbers.val[i.val]? = some m)
    (ok : Representable m.coefficient.val m.quantum.val) :
    ∃ n, lower.number doc i s = .ok n ∧ FiniteRecord s m.coefficient.val m.quantum.val n := by
  have read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice decimal.Magnitude)
      (alloc.vec.Vec.deref doc.numbers) i = .ok (some m) := by
    change Result.ok (alloc.vec.Vec.deref doc.numbers).val[i.val]? = _
    have d : (alloc.vec.Vec.deref doc.numbers).val = doc.numbers.val := Slice.from_val _ _
    rw [d, get]
  obtain ⟨n,run,bits⟩ := stored_record m s ok
  exact ⟨n,by rw [lower.number,read,bind_ok];exact run,bits⟩

end RustM4
