import Proofs.M4.SourceScheduledReadingsLimitExposure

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
limit_fun rewrite.Rewrites.occurrence (self arena map scopes choices «at» meter) at meter
  [rewrite.Rewrites.demanded,rewrite.forward.Rewrites.forward]
limit_loop rewrite.Rewrites.body_loop1 (self arena map scopes b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8
  v9 v10 v11 i3 i4 o i5 meter order j) fixed (scopes b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10
  v11 i3 i4 o i5 order) over (self arena map meter j) at meter [rewrite.Rewrites.occurrence]
limit_fun rewrite.Rewrites.body (self arena map scopes choices id meter) at meter
  [rewrite.Rewrites.body_loop1]
limit_loop rewrite.prepared_loop (iter arena map scopes facts b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8
  v9 v10 v11 i3 i4 o meter result) fixed (scopes facts b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10
  v11 i3 i4 o) over (iter arena map meter result) at meter [budget.Meter.spend,
  rewrite.Rewrites.body]
limit_fun rewrite.prepared (arena map scopes facts choices meter result) at meter
  [rewrite.prepared_loop]
limit_fun rewrite.apply (arena map scopes facts choices meter) at meter [rewrite.prepared]

end RustM4.Configured.SourceScheduledReadings
