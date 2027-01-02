import Proofs.M4.RewriteParts

/-! The body loop installs aliases and may stop partway through edits.
Each returned graph preserves the fields read by physical placement. -/

namespace RustM4.Access.Placement.Keep

open Aeneas.Std katlang_kernel Root

private theorem suffix : ∀ self arena map b patterns t,
    Keeps arena (rewrite.Rewrites.suffix self arena map b patterns t) := by
  intro self arena map b patterns t
  unfold rewrite.Rewrites.suffix
  repeat' first | apply part | keep_step

private theorem composedLoop (first tail) : ∀ arena j,
    Keeps arena (rewrite.Rewrites.composed_loop arena first tail j) := by
  apply rewrite.Rewrites.composed_loop.fixpoint_induct first tail
    (motive := fun loop => ∀ arena j, Keeps arena (loop arena j))
  · frame_admissible
  · intro loop ih arena j out call
    dsimp only at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨n,_,call⟩ := returned call
    cases n with
    | none => cases Result.ok_injective call; exact .refl _
    | some item =>
      obtain ⟨g,insert,call⟩ := returned call
      obtain ⟨k,_,call⟩ := returned call
      have prior : Frame arena g := putNode _ _ _ _ insert
      exact prior.trans (ih _ k out call)

private theorem composed : ∀ self arena map b patterns t,
    Keeps arena (rewrite.Rewrites.composed self arena map b patterns t) := by
  intro self arena map b patterns t
  unfold rewrite.Rewrites.composed
  repeat' first | apply part | apply suffix | apply composedLoop | keep_step

set_option maxHeartbeats 680000 in
private theorem share : ∀ self arena map builder choices owner d,
    Keeps arena (rewrite.Rewrites.share self arena map builder choices owner d) := by
  intro self arena map builder choices owner d
  unfold rewrite.Rewrites.share
  repeat' first | apply build | apply composed | keep_step

set_option maxHeartbeats 680000 in
private theorem demanded : ∀ self arena map scopes choices «at» meter,
    Keeps arena (rewrite.Rewrites.demanded self arena map scopes choices «at» meter) := by
  intro self arena map scopes choices «at» meter
  unfold rewrite.Rewrites.demanded
  repeat' first | apply share | keep_step

private theorem insertCall : ∀ self arena map id demand callee arguments,
    Keeps arena (rewrite.Rewrites.insert_call self arena map id demand callee arguments) := by
  intro self arena map id demand callee arguments
  unfold rewrite.Rewrites.insert_call
  repeat' first | apply invoke | keep_step

set_option maxHeartbeats 4000000 in
private theorem receiver : ∀ arena map choices n out,
    Keeps arena (rewrite.Rewrites.lifted_receiver arena map choices n out) := by
  intro arena map choices n out
  unfold rewrite.Rewrites.lifted_receiver
  repeat' first | apply spread | apply rows | apply copied | keep_step

set_option maxHeartbeats 1200000 in
theorem occurrence : ∀ self arena map scopes choices «at» meter,
    Keeps arena (rewrite.Rewrites.occurrence self arena map scopes choices «at» meter) := by
  intro self arena map scopes choices «at» meter
  unfold rewrite.Rewrites.occurrence
  repeat' first
    | apply forward
    | apply children
    | apply demanded
    | apply insertCall
    | apply receiver
    | apply spread
    | keep_step

set_option maxHeartbeats 1200000 in
private theorem bodyLoop (scopes b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4 o i5 order) : ∀
    self arena map i6 i7 i8 i9 i10 i11 i12 i13 o1 o2 j,
    Keeps arena (rewrite.Rewrites.body_loop1 self arena map scopes b v v1 i v2 v3 v4 v5 v6 v7 i1 t
      i2 v8 v9 v10 v11 i3 i4 o i5 i6 i7 i8 i9 i10 i11 i12 i13 o1 o2 order j) := by
  intro self arena map i6 i7 i8 i9 i10 i11 i12 i13 o1 o2 j
  generalize eq : j.val = k
  induction k generalizing self arena map i6 i7 i8 i9 i10 i11 i12 i13 o1 o2 j with
  | zero =>
    have zero : ¬ j > 0#usize := by simp [UScalar.lt_equiv,eq]
    rw [rewrite.Rewrites.body_loop1.eq_def,ite_eq_right zero]
    keep_step
  | succ k step =>
    have low : 0#usize < j := by simp [UScalar.lt_equiv,eq]
    have dec : (core.num.Usize.saturating_sub j 1#usize).val = k := by
      simp [RustM3.sub_val,eq]
    have ih := fun self arena map i6 i7 i8 i9 i10 i11 i12 i13 o1 o2 =>
      step self arena map i6 i7 i8 i9 i10 i11 i12 i13 o1 o2 _ dec
    rw [rewrite.Rewrites.body_loop1.eq_def,ite_eq_left low]
    simp only [lift,bind_ok]
    repeat' first | apply ih | apply occurrence | keep_step

private theorem laterRows (map i) : ∀ iter arena i1,
    Keeps arena (rewrite.Rewrites.body_loop2 iter arena map i i1) := by
  apply rewrite.Rewrites.body_loop2.fixpoint_induct map i
    (motive := fun loop => ∀ iter arena i1, Keeps arena (loop iter arena i1))
  · frame_admissible
  · intro loop ih iter arena i1
    dsimp only
    repeat' first | apply ih | apply publish | keep_step

set_option maxHeartbeats 680000 in
theorem rewritten : ∀ self arena map scopes choices id meter,
    Keeps arena (rewrite.Rewrites.body self arena map scopes choices id meter) := by
  intro self arena map scopes choices id meter
  unfold rewrite.Rewrites.body
  repeat' first
    | apply install
    | apply earlierRows
    | apply publish
    | apply bodyLoop
    | apply laterRows
    | keep_step

set_option maxHeartbeats 680000 in
theorem aliasBody : ∀ arena map facts selected id,
    Keeps arena (rewrite.alias arena map facts selected id) := by
  intro arena map facts selected id
  unfold rewrite.alias
  repeat' keep_step

end RustM4.Access.Placement.Keep

namespace RustM4.Access.Placement.Pass

open Aeneas.Std katlang_kernel

theorem rewritten : ∀ self arena map scopes choices id meter,
    Preserves arena (rewrite.Rewrites.body self arena map scopes choices id meter) :=
  fun self arena map scopes choices id meter => Keep.stable (Keep.rewritten self arena map scopes choices id meter)

theorem aliasBody : ∀ arena map facts selected id,
    Preserves arena (rewrite.alias arena map facts selected id) :=
  fun arena map facts selected id => Keep.stable (Keep.aliasBody arena map facts selected id)

end RustM4.Access.Placement.Pass
