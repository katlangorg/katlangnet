import Proofs.M4.SourceScheduledReadingsLimit

/-! No function of a rewrite changes the work limit of its meter. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas.Std katlang_kernel

set_option maxHeartbeats 1000000

/-! ## The arguments of a forwarding row keep the limit of their meter -/

limit_loop rewrite.forward.Rewrites.sources_loop (arena self scopes id meter builder cursor) fixed
  (arena self scopes id) over (meter builder cursor) at meter [budget.Meter.spend]
limit_fun rewrite.forward.Rewrites.sources (self arena scopes id d meter) at meter
  [rewrite.forward.Rewrites.sources_loop]
limit_fun rewrite.Rewrites.demanded (self arena map scopes choices «at» meter) at meter
  [budget.Meter.spend,rewrite.forward.Rewrites.sources]
limit_loop rewrite.forward.Rewrites.ordinary_loop0 (meter items plain i) fixed (items) over (meter
  plain i) at meter [budget.Meter.spend]
/-- One loop returns the fields of its meter one by one. -/
private instance (priority := high) : Priced (alloc.vec.Vec rewrite.forward.Omission × Usize ×
    Usize × Usize × Usize × Usize × Usize × Usize × Usize × Option budget.Stop × Option Usize ×
    scope.Index Unit) := ⟨fun ⟨_,a,b,c,d,e,f,g,h,i,j,_⟩ => ⟨a,b,c,d,e,f,g,h,i,j⟩⟩

limit_loop rewrite.forward.Rewrites.ordinary_loop1 (v scopes parent meter items i names) fixed
  (scopes parent items) over (v meter i names) at meter [budget.Meter.allocate]
limit_fun rewrite.forward.Rewrites.ordinary (self arena scopes parent patterns meter) at meter
  [budget.Meter.allocate,rewrite.forward.Rewrites.ordinary_loop0,
  rewrite.forward.Rewrites.ordinary_loop1]
limit_loop rewrite.forward.Ordinary.remaining_loop (i i1 i2 items meter seen count i3) fixed (i i1
  i2 items) over (meter seen count i3) at meter [budget.Meter.spend]
limit_fun rewrite.forward.Ordinary.remaining (self items meter) at meter
  [rewrite.forward.Ordinary.remaining_loop]
limit_fun rewrite.forward.Rewrites.refused_ordinary (self arena scopes owner d meter) at meter
  [budget.Meter.allocate,rewrite.forward.Rewrites.ordinary,rewrite.forward.Ordinary.remaining]
limit_loop rewrite.forward.Rewrites.arguments_loop (v b o v1 v2 i i1 t c v3 arena scopes owner meter
  own missing b1 supplied first items i2) fixed (v b o v1 i i1 t c v3 arena scopes owner own first
  items) over (v2 meter missing b1 supplied i2) at meter [budget.Meter.allocate,budget.Meter.spend]
limit_fun rewrite.forward.Rewrites.arguments (self arena scopes owner d meter) at meter
  [rewrite.forward.Rewrites.refused_ordinary,rewrite.forward.Rewrites.arguments_loop]

/-! ## The rewrite keeps the limit of its meter -/

limit_fun rewrite.forward.Rewrites.forward (self arena map scopes choices «at» meter) at meter
  [budget.Meter.allocate,rewrite.forward.Rewrites.arguments]

theorem Limit.rewrite_Rewrites_occurrence : ∀ self arena map scopes choices «at» meter,
    Fixed (bill meter) (rewrite.Rewrites.occurrence self arena map scopes choices «at» meter) := by
  intro self arena map scopes choices «at» meter
  unfold rewrite.Rewrites.occurrence
  limit_walk [Limit.rewrite_Rewrites_demanded,
    Limit.rewrite_forward_Rewrites_forward,
    Limit.budget_Meter_allocate]

limit_loop rewrite.Rewrites.install_loop (arena self id meter cursor) fixed (arena id)
  over (self meter cursor) at meter [budget.Meter.allocate]

theorem Limit.rewrite_Rewrites_install : ∀ self arena choices id meter,
    Fixed (bill meter) (rewrite.Rewrites.install self arena choices id meter) := by
  intro self arena choices id meter
  unfold rewrite.Rewrites.install
  limit_walk [Limit.rewrite_Rewrites_install_loop]

/-- The occurrence loop passes and returns individual meter fields.
Reassemble all ten to use the same limit and storage invariant. -/
private instance (priority := high) : Priced (rewrite.Rewrites × graph.Graph × overlay.Map ×
    Usize × Usize × Usize × Usize × Usize × Usize × Usize × Usize ×
    Option budget.Stop × Option Usize) :=
  ⟨fun ⟨_,_,_,a,b,c,d,e,f,g,h,i,j⟩ => ⟨a,b,c,d,e,f,g,h,i,j⟩⟩

theorem Limit.rewrite_Rewrites_body_loop1 : ∀ scopes b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8
    v9 v10 v11 i3 i4 o i5 order self arena map i6 i7 i8 i9 i10 i11 i12 i13 o1 o2 j,
    Fixed ⟨i6,i7,i8,i9,i10,i11,i12,i13,o1,o2⟩
      (rewrite.Rewrites.body_loop1 self arena map scopes b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8
        v9 v10 v11 i3 i4 o i5 i6 i7 i8 i9 i10 i11 i12 i13 o1 o2 order j) := by
  intro scopes b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4 o i5 order
    self arena map i6 i7 i8 i9 i10 i11 i12 i13 o1 o2 j
  generalize eq : j.val = k
  induction k generalizing self arena map i6 i7 i8 i9 i10 i11 i12 i13 o1 o2 j with
  | zero =>
    have zero : ¬ j > 0#usize := by simp [UScalar.lt_equiv,eq]
    rw [rewrite.Rewrites.body_loop1.eq_def,ite_eq_right zero]
    exact .ok _ (.refl _)
  | succ k step =>
    have low : 0#usize < j := by simp [UScalar.lt_equiv,eq]
    have dec : (core.num.Usize.saturating_sub j 1#usize).val = k := by
      simp [RustM3.sub_val,eq]
    have ih := fun self arena map i6 i7 i8 i9 i10 i11 i12 i13 o1 o2 =>
      step self arena map i6 i7 i8 i9 i10 i11 i12 i13 o1 o2 _ dec
    rw [rewrite.Rewrites.body_loop1.eq_def,ite_eq_left low]
    simp only [lift,bind_ok]
    limit_walk [ih,Limit.rewrite_Rewrites_occurrence]

limit_fun rewrite.Rewrites.body (self arena map scopes choices id meter) at meter
  [rewrite.Rewrites.install,rewrite.Rewrites.body_loop1]
limit_loop rewrite.prepared_loop (iter arena map scopes facts b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8
  v9 v10 v11 i3 i4 o meter result) fixed (scopes facts b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10
  v11 i3 i4 o) over (iter arena map meter result) at meter [budget.Meter.spend,
  rewrite.Rewrites.body]
limit_fun rewrite.prepared (arena map scopes facts choices meter result) at meter
  [rewrite.prepared_loop]

theorem Limit.rewrite_apply : ∀ arena map scopes facts choices meter,
    Fixed (bill meter) (rewrite.apply arena map scopes facts choices meter) := by
  intro arena map scopes facts choices meter
  unfold rewrite.apply
  limit_walk [Limit.rewrite_prepared]

end RustM4.Configured.SourceScheduledReadings
