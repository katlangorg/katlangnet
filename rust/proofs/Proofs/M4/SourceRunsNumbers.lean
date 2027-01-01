import Proofs.M4.SourceRunsBase

/-! Numbers of the kernel. The copy works on natural numbers and stops
where the real bound depends on the platform. -/

namespace RustM4.SourceRuns

open Aeneas Aeneas.Std

theorem usize_max : 4294967295 ≤ UScalar.max .Usize := by
  rw [UScalar.max_USize_eq]; exact usize_room (Nat.le_refl _)

theorem usize_top : UScalar.max .Usize ≤ 18446744073709551615 := by
  rw [UScalar.max_USize_eq]
  rcases Usize.bounds_eq with e | e <;> rw [e]
  · rw [U32.max_eq]; omega
  · rw [U64.max_eq]

theorem below {ty : UScalarTy} {n : Nat} (h : n ≤ UScalar.max ty) : n < 2 ^ ty.numBits := by
  have : 0 < 2 ^ ty.numBits := Nat.pow_pos (by decide)
  rw [UScalar.max] at h
  omega

theorem small {ty : UScalarTy} (x : UScalar ty) : x.val < 2 ^ ty.numBits := x.bv.isLt

theorem lit_usize (n : Nat) (h : n ≤ UScalar.cMax .Usize) : Num n (Usize.ofNat n h) := rfl
theorem lit_u8 (n : Nat) (h : n ≤ UScalar.cMax .U8) : Num n (U8.ofNat n h) := rfl
theorem lit_u16 (n : Nat) (h : n ≤ UScalar.cMax .U16) : Num n (U16.ofNat n h) := rfl
theorem lit_u64 (n : Nat) (h : n ≤ UScalar.cMax .U64) : Num n (U64.ofNat n h) := rfl
theorem lit_u128 (n : Nat) (h : n ≤ UScalar.cMax .U128) : Num n (U128.ofNat n h) := rfl

theorem val_same {ty : UScalarTy} (n : Nat) (x : UScalar ty) (h : Num n x) : n = x.val := h.symm

theorem step_scalar {γ' γ : Type} (T : γ' → γ → Prop) {ty : UScalarTy} (n : Nat) (x : UScalar ty)
    (h : Num n x) (f' : Nat → γ') (f : BitVec ty.numBits → γ)
    (t : ∀ n b, Num n (UScalar.mk b : UScalar ty) → T (f' n) (f b)) :
    T (f' n) (@UScalar.rec ty (fun _ => γ) f x) := by
  cases x with
  | mk b => exact t n b h

theorem test_bits {ty : UScalarTy} (n : Nat) (b : BitVec ty.numBits) (h : Num n (UScalar.mk b : UScalar ty))
    (m : Nat) (k : m < 2 ^ ty.numBits) : Nat.beq n m = true ↔ b = BitVec.ofNat ty.numBits m := by
  have h : b.toNat = n := h
  rw [Nat.beq_eq,← h]
  constructor
  · intro e; apply BitVec.eq_of_toNat_eq; rw [e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt k]
  · intro e; rw [e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt k]

theorem test_nat (a' a b' b : Nat) (h : a' = a) (k : b' = b) : Nat.beq a' b' = true ↔ a = b := by
  rw [Nat.beq_eq,h,k]

/-- Stop when a number leaves the range that every platform has. -/
noncomputable def fits (n : Nat) : Option Nat :=
  @Bool.rec (fun _ => Option Nat) none (some n) (Nat.ble n 4294967295)

theorem fits_some {n m : Nat} (h : fits n = some m) : n ≤ 4294967295 ∧ m = n := by
  unfold fits at h
  cases c : Nat.ble n 4294967295 with
  | false => rw [c] at h; cases h
  | true => rw [c] at h; cases h; exact ⟨Nat.le_of_ble_eq_true c,rfl⟩

theorem usize_satAdd (a' : Nat) (a : Usize) (h : Num a' a) (b' : Nat) (b : Usize) (k : Num b' b) :
    Runs Num (fits (Nat.add a' b')) (lift (core.num.Usize.saturating_add a b)) := by
  intro m e
  obtain ⟨le,rfl⟩ := fits_some e
  cases h; cases k
  refine ⟨_,rfl,?_⟩
  have le : a.val + b.val ≤ UScalar.max .Usize := Nat.le_trans le usize_max
  unfold Num core.num.Usize.saturating_add UScalar.saturating_add
  rw [Nat.min_eq_right le]
  change (BitVec.ofNat _ (a.val + b.val)).toNat = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (below le)]
  rfl

theorem satSub {ty : UScalarTy} (a' : Nat) (a : UScalar ty) (h : Num a' a) (b' : Nat) (b : UScalar ty)
    (k : Num b' b) : Num (Nat.sub a' b') (UScalar.saturating_sub a b) := by
  cases h; cases k
  unfold Num UScalar.saturating_sub
  rw [Nat.max_eq_right (Nat.zero_le _)]
  change (BitVec.ofNat _ (a.val - b.val)).toNat = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (small a))]
  rfl

theorem usize_satSub (a' : Nat) (a : Usize) (h : Num a' a) (b' : Nat) (b : Usize) (k : Num b' b) :
    Num (Nat.sub a' b') (core.num.Usize.saturating_sub a b) := satSub a' a h b' b k
theorem u16_satSub (a' : Nat) (a : U16) (h : Num a' a) (b' : Nat) (b : U16) (k : Num b' b) :
    Num (Nat.sub a' b') (core.num.U16.saturating_sub a b) := satSub a' a h b' b k
theorem u64_satSub (a' : Nat) (a : U64) (h : Num a' a) (b' : Nat) (b : U64) (k : Num b' b) :
    Num (Nat.sub a' b') (core.num.U64.saturating_sub a b) := satSub a' a h b' b k

/-- A checked result: certain, certainly out of range, or not known. -/
noncomputable def known (n : Nat) : Option (Option Nat) :=
  @Bool.rec (fun _ => Option (Option Nat))
    (@Bool.rec (fun _ => Option (Option Nat)) none (some none) (Nat.ble 18446744073709551616 n))
    (some (some n)) (Nat.ble n 4294967295)

theorem known_cases {n : Nat} {o : Option Nat} (h : known n = some o) :
    (n ≤ 4294967295 ∧ o = some n) ∨ (18446744073709551615 < n ∧ o = none) := by
  unfold known at h
  cases c : Nat.ble n 4294967295 with
  | true => rw [c] at h; cases h; exact .inl ⟨Nat.le_of_ble_eq_true c,rfl⟩
  | false =>
    rw [c] at h
    cases d : Nat.ble 18446744073709551616 n with
    | true => rw [d] at h; cases h; exact .inr ⟨Nat.le_of_ble_eq_true d,rfl⟩
    | false => rw [d] at h; cases h

theorem usize_checkedMul (a' : Nat) (a : Usize) (h : Num a' a) (b' : Nat) (b : Usize) (k : Num b' b) :
    Runs (Opt Num) (known (Nat.mul a' b')) (lift (Usize.checked_mul a b)) := by
  intro o e
  cases h; cases k
  refine ⟨_,rfl,?_⟩
  have s := core.num.checked_mul_UScalar_bv_spec a b
  change Opt Num o (core.num.checked_mul_UScalar a b)
  have low := usize_max
  have high := usize_top
  rcases known_cases e with ⟨le,rfl⟩ | ⟨le,rfl⟩
  · have le : a.val * b.val ≤ 4294967295 := le
    cases c : core.num.checked_mul_UScalar a b with
    | none => rw [c] at s; exact absurd (Nat.lt_of_lt_of_le s le) (Nat.not_lt.mpr low)
    | some z => rw [c] at s; exact .some _ _ s.2.1
  · have le : 18446744073709551615 < a.val * b.val := le
    cases c : core.num.checked_mul_UScalar a b with
    | none => exact .none
    | some z => rw [c] at s; exact absurd (Nat.lt_of_lt_of_le le s.1) (Nat.not_lt.mpr high)

theorem usize_checkedAdd (a' : Nat) (a : Usize) (h : Num a' a) (b' : Nat) (b : Usize) (k : Num b' b) :
    Runs (Opt Num) (known (Nat.add a' b')) (lift (Usize.checked_add a b)) := by
  intro o e
  cases h; cases k
  refine ⟨_,rfl,?_⟩
  have s := core.num.checked_add_UScalar_bv_spec a b
  change Opt Num o (core.num.checked_add_UScalar a b)
  have low := usize_max
  have high := usize_top
  rcases known_cases e with ⟨le,rfl⟩ | ⟨le,rfl⟩
  · have le : a.val + b.val ≤ 4294967295 := le
    cases c : core.num.checked_add_UScalar a b with
    | none => rw [c] at s; exact absurd (Nat.lt_of_lt_of_le s le) (Nat.not_lt.mpr low)
    | some z => rw [c] at s; exact .some _ _ s.2.1
  · have le : 18446744073709551615 < a.val + b.val := le
    cases c : core.num.checked_add_UScalar a b with
    | none => exact .none
    | some z => rw [c] at s; exact absurd (Nat.lt_of_lt_of_le le s.1) (Nat.not_lt.mpr high)

noncomputable def wide (n : Nat) : Option Nat :=
  @Bool.rec (fun _ => Option Nat) none (some n) (Nat.ble n 340282366920938463463374607431768211455)

theorem u128_checkedMul (a' : Nat) (a : U128) (h : Num a' a) (b' : Nat) (b : U128) (k : Num b' b) :
    Opt Num (wide (Nat.mul a' b')) (U128.checked_mul a b) := by
  cases h; cases k
  have s := core.num.checked_mul_UScalar_bv_spec a b
  change Opt Num (wide (a.val * b.val)) (core.num.checked_mul_UScalar a b)
  rw [UScalar.max_UScalarTy_U128_eq,U128.max_eq] at s
  unfold wide
  cases c : core.num.checked_mul_UScalar a b with
  | none =>
    rw [c] at s
    cases d : Nat.ble (a.val * b.val) 340282366920938463463374607431768211455 with
    | false => exact .none
    | true => exact absurd (Nat.le_of_ble_eq_true d) (Nat.not_le.mpr s)
  | some z => rw [c] at s; rw [Nat.ble_eq_true_of_le s.1]; exact .some _ _ s.2.1

theorem u128_checkedAdd (a' : Nat) (a : U128) (h : Num a' a) (b' : Nat) (b : U128) (k : Num b' b) :
    Opt Num (wide (Nat.add a' b')) (U128.checked_add a b) := by
  cases h; cases k
  have s := core.num.checked_add_UScalar_bv_spec a b
  change Opt Num (wide (a.val + b.val)) (core.num.checked_add_UScalar a b)
  rw [UScalar.max_UScalarTy_U128_eq,U128.max_eq] at s
  unfold wide
  cases c : core.num.checked_add_UScalar a b with
  | none =>
    rw [c] at s
    cases d : Nat.ble (a.val + b.val) 340282366920938463463374607431768211455 with
    | false => exact .none
    | true => exact absurd (Nat.le_of_ble_eq_true d) (Nat.not_le.mpr s)
  | some z => rw [c] at s; rw [Nat.ble_eq_true_of_le s.1]; exact .some _ _ s.2.1

/-! ### Conversions -/

theorem widen {ty ty' : UScalarTy} (a : UScalar ty) (le : a.val < 2 ^ ty'.numBits) :
    Num a.val (UScalar.mk (a.bv.setWidth ty'.numBits) : UScalar ty') := by
  change (a.bv.setWidth ty'.numBits).toNat = _
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt le

theorem usize_ge {n : Nat} (h : n ≤ 4294967295) : n < 2 ^ UScalarTy.Usize.numBits :=
  below (Nat.le_trans h usize_max)

theorem from_u8 (a' : Nat) (a : U8) (h : Num a' a) : Num a' (core.convert.num.FromUsizeU8.from a) := by
  cases h
  have := small a
  exact widen a (usize_ge (by have : a.val < 256 := this; omega))
theorem from_u16 (a' : Nat) (a : U16) (h : Num a' a) : Num a' (core.convert.num.FromUsizeU16.from a) := by
  cases h
  have := small a
  exact widen a (usize_ge (by have : a.val < 65536 := this; omega))
theorem from_u16u8 (a' : Nat) (a : U8) (h : Num a' a) : Num a' (core.convert.num.FromU16U8.from a) := by
  cases h
  have := small a
  exact widen a (by have : a.val < 256 := this; change _ < 65536; omega)
theorem from_u128u16 (a' : Nat) (a : U16) (h : Num a' a) :
    Num a' (core.convert.num.FromU128U16.from a) := by
  cases h
  have := small a
  exact widen a (by have : a.val < 65536 := this; change _ < 340282366920938463463374607431768211456; omega)

/-- The kernel only casts between equal widths or to wider numbers. -/
noncomputable def castTo (top n : Nat) : Option Nat :=
  @Bool.rec (fun _ => Option Nat) none (some n) (Nat.ble n top)

theorem cast_same {ty ty' : UScalarTy} (top : Nat) (le : top < 2 ^ ty'.numBits) (a' : Nat)
    (a : UScalar ty) (h : Num a' a) : Runs Num (castTo top a') (lift (UScalar.cast ty' a)) := by
  intro m e
  cases h
  unfold castTo at e
  cases c : Nat.ble a.val top with
  | false => rw [c] at e; cases e
  | true =>
    rw [c] at e; cases e
    refine ⟨_,rfl,?_⟩
    have := widen (ty' := ty') a (Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true c) le)
    unfold Num UScalar.cast
    exact this

theorem cast_u8 {ty : UScalarTy} (a' : Nat) (a : UScalar ty) (h : Num a' a) :
    Runs Num (castTo 255 a') (lift (UScalar.cast .U8 a)) := cast_same 255 (by decide) a' a h
theorem cast_u16 {ty : UScalarTy} (a' : Nat) (a : UScalar ty) (h : Num a' a) :
    Runs Num (castTo 65535 a') (lift (UScalar.cast .U16 a)) := cast_same 65535 (by decide) a' a h
theorem cast_u64 {ty : UScalarTy} (a' : Nat) (a : UScalar ty) (h : Num a' a) :
    Runs Num (castTo 18446744073709551615 a') (lift (UScalar.cast .U64 a)) := cast_same 18446744073709551615 (by decide) a' a h
theorem cast_u128 {ty : UScalarTy} (a' : Nat) (a : UScalar ty) (h : Num a' a) :
    Runs Num (castTo 340282366920938463463374607431768211455 a') (lift (UScalar.cast .U128 a)) :=
  cast_same 340282366920938463463374607431768211455 (by decide) a' a h

/-- Grace votes add full-width weights even on a 32-bit target. -/
theorem u64_checkedAdd (a' : Nat) (a : U64) (h : Num a' a) (b' : Nat) (b : U64) (k : Num b' b) :
    Opt Num (castTo 18446744073709551615 (Nat.add a' b')) (U64.checked_add a b) := by
  cases h; cases k
  have s := core.num.checked_add_UScalar_bv_spec a b
  change Opt Num (castTo 18446744073709551615 (a.val + b.val)) (core.num.checked_add_UScalar a b)
  rw [UScalar.max_UScalarTy_U64_eq,U64.max_eq] at s
  unfold castTo
  cases c : core.num.checked_add_UScalar a b with
  | none =>
    rw [c] at s
    cases d : Nat.ble (a.val + b.val) 18446744073709551615 with
    | false => exact .none
    | true => exact absurd (Nat.le_of_ble_eq_true d) (Nat.not_le.mpr s)
  | some z => rw [c] at s; rw [Nat.ble_eq_true_of_le s.1]; exact .some _ _ s.2.1

/-! ### Arithmetic that may fail -/

theorem usize_plus (a' : Nat) (a : Usize) (h : Num a' a) (b' : Nat) (b : Usize) (k : Num b' b) :
    Runs Num (fits (Nat.add a' b')) (a + b : Result Usize) := by
  intro m e
  obtain ⟨le,rfl⟩ := fits_some e
  cases h; cases k
  obtain ⟨c,q,v⟩ := usize_add a b le
  exact ⟨c,q,v⟩

noncomputable def minus (a b : Nat) : Option Nat :=
  @Bool.rec (fun _ => Option Nat) none (some (Nat.sub a b)) (Nat.ble b a)

theorem usize_minus (a' : Nat) (a : Usize) (h : Num a' a) (b' : Nat) (b : Usize) (k : Num b' b) :
    Runs Num (minus a' b') (a - b : Result Usize) := by
  intro m e
  cases h; cases k
  unfold minus at e
  cases c : Nat.ble b.val a.val with
  | false => rw [c] at e; cases e
  | true =>
    rw [c] at e; cases e
    obtain ⟨z,q,v,_⟩ := RustBinder.total (Usize.sub_spec (x := a) (y := b) (Nat.le_of_ble_eq_true c))
    exact ⟨z,q,by unfold Num; rw [v]; rfl⟩

noncomputable def over (a b : Nat) : Option Nat :=
  @Bool.rec (fun _ => Option Nat) (some (Nat.div a b)) none (Nat.beq b 0)
noncomputable def rest (a b : Nat) : Option Nat :=
  @Bool.rec (fun _ => Option Nat) (some (Nat.mod a b)) none (Nat.beq b 0)

theorem scalar_div {ty : UScalarTy} (a' : Nat) (a : UScalar ty) (h : Num a' a) (b' : Nat)
    (b : UScalar ty) (k : Num b' b) : Runs Num (over a' b') (a / b : Result (UScalar ty)) := by
  intro m e
  cases h; cases k
  unfold over at e
  cases c : Nat.beq b.val 0 with
  | true => rw [c] at e; cases e
  | false =>
    rw [c] at e; cases e
    have nz : b.val ≠ 0 := fun q => by rw [q] at c; cases c
    have : (b.bv != 0) = true := by
      rw [bne_iff_ne]; intro q; exact nz (by change b.bv.toNat = 0; rw [q]; simp)
    refine ⟨⟨BitVec.udiv a.bv b.bv⟩,?_,?_⟩
    · change UScalar.div a b = _
      unfold UScalar.div; rw [ite_eq_left this]
    · change (BitVec.udiv a.bv b.bv).toNat = _
      rw [BitVec.udiv_eq,BitVec.toNat_udiv]; rfl

theorem scalar_rem {ty : UScalarTy} (a' : Nat) (a : UScalar ty) (h : Num a' a) (b' : Nat)
    (b : UScalar ty) (k : Num b' b) : Runs Num (rest a' b') (a % b : Result (UScalar ty)) := by
  intro m e
  cases h; cases k
  unfold rest at e
  cases c : Nat.beq b.val 0 with
  | true => rw [c] at e; cases e
  | false =>
    rw [c] at e; cases e
    have nz : b.val ≠ 0 := fun q => by rw [q] at c; cases c
    have : (b.val != 0) = true := by rw [bne_iff_ne]; exact nz
    refine ⟨⟨BitVec.umod a.bv b.bv⟩,?_,?_⟩
    · change UScalar.rem a b = _
      unfold UScalar.rem; rw [ite_eq_left this]
    · change (BitVec.umod a.bv b.bv).toNat = _
      rw [BitVec.umod_eq,BitVec.toNat_umod]; rfl

theorem u128_multiple (a' : Nat) (a : U128) (h : Num a' a) (b' : Nat) (b : U128) (k : Num b' b) :
    Runs Eq (some (Nat.beq (Nat.mod a' b') 0)) (core.num.U128.is_multiple_of a b) := by
  cases h; cases k
  unfold core.num.U128.is_multiple_of UScalar.is_multiple_of
  refine runs_ok Eq _ _ ?_
  change Nat.beq (a.val % b.val) 0 = _
  cases a.val % b.val <;> rfl

theorem run_massert (c' : Bool) (c : Prop) (inst : Decidable c) (h : c' = true ↔ c) :
    Runs Eq (@Bool.rec (fun _ => Option Unit) none (some ()) c') (@massert c inst) := by
  intro m e
  cases c' with
  | false => cases e
  | true => cases e; exact ⟨(),by unfold massert; rw [ite_eq_left (h.mp rfl)],rfl⟩

/-! ### Texts -/

noncomputable def sameList (l : List Nat) : List Nat → Bool :=
  @List.rec Nat (fun _ => List Nat → Bool)
    (fun m => @List.rec Nat (fun _ => Bool) true (fun _ _ _ => false) m)
    (fun x _ go m => @List.rec Nat (fun _ => Bool) false
      (fun y m _ => @Bool.rec (fun _ => Bool) false (go m) (Nat.beq x y)) m) l

theorem sameList_iff (l : List Nat) : ∀ m, sameList l m = true ↔ l = m := by
  induction l with
  | nil => intro m; cases m <;> simp [sameList]
  | cons x l ih =>
    intro m
    cases m with
    | nil => simp [sameList]
    | cons y m =>
      change @Bool.rec (fun _ => Bool) false (sameList l m) (Nat.beq x y) = true ↔ _
      cases c : Nat.beq x y with
      | false =>
        have : x ≠ y := fun e => by rw [e,Nat.beq_refl] at c; cases c
        simp [this]
      | true =>
        have e : x = y := Nat.eq_of_beq_eq_true c
        change sameList l m = true ↔ _
        rw [ih m,e]
        simp

theorem Items.nums {ty : UScalarTy} {l' : List Nat} {l : List (UScalar ty)} (h : Items Num l' l) :
    l' = l.map UScalar.val := by
  induction h with
  | nil => rfl
  | cons a' a h l' l _ ih => rw [ih]; cases h; rfl

theorem text_same (v' : Vect Nat) (v : Slice U16) (h : Slc Num v' v) (w' : Vect Nat) (w : Slice U16)
    (k : Slc Num w' w) : Runs Eq (some (sameList v'.items w'.items))
      (core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU16 v w) := by
  intro b' e
  cases e
  have cmp : ∀ x y, WP.spec (core.cmp.PartialEqU16.ne x y) (fun n => n = true ↔ ¬x = y) := by
    intro x y
    change WP.spec (.ok (decide (¬ x = y))) _
    simp [WP.spec_ok]
  obtain ⟨b,run,eq⟩ := RustBinder.total
    (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU16 v w cmp)
  refine ⟨b,run,?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [sameList_iff,eq,(Lists.items h).nums,(Lists.items k).nums,
    List.map_inj_right (fun _ _ => UScalar.eq_of_val_eq),Slice.ext_iff]

/-! ### Bits of a stored decimal -/

noncomputable def shl (a n : Nat) : Option Nat :=
  @Bool.rec (fun _ => Option Nat) none
    (some (Nat.mod (Nat.shiftLeft a n) 340282366920938463463374607431768211456)) (Nat.ble (Nat.succ n) 128)

theorem u128_shift (a' : Nat) (a : U128) (h : Num a' a) (n : Nat) (s : I32) (k : s.val = Int.ofNat n) :
    Runs Num (shl a' n) (a <<< s : Result U128) := by
  intro m e
  cases h
  unfold shl at e
  cases c : Nat.ble (Nat.succ n) 128 with
  | false => rw [c] at e; cases e
  | true =>
    rw [c] at e; cases e
    have lt : n < 128 := Nat.le_of_ble_eq_true c
    have pos : s.val ≥ 0 := by rw [k]; exact Int.natCast_nonneg n
    have same : IScalar.toNat s = n := by change s.val.toNat = n; rw [k]; rfl
    refine ⟨⟨a.bv.shiftLeft n⟩,?_,?_⟩
    · change UScalar.shiftLeft_IScalar a s = _
      unfold UScalar.shiftLeft_IScalar UScalar.shiftLeft
      rw [ite_eq_left pos,same,ite_eq_left (show n < UScalarTy.U128.numBits from lt)]
    · change (a.bv.shiftLeft n).toNat = _
      rw [BitVec.shiftLeft_eq,BitVec.toNat_shiftLeft]
      rfl

theorem u128_or (a' : Nat) (a : U128) (h : Num a' a) (b' : Nat) (b : U128) (k : Num b' b) :
    Num (Nat.lor a' b') (a ||| b) := by
  cases h; cases k
  change (a.bv ||| b.bv).toNat = _
  rw [BitVec.toNat_or]
  rfl

end RustM4.SourceRuns
