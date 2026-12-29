import Proofs.M4.NoticeFlow

/-! A forwarding demand may add a fault. Arranging columns, sharing
arguments, constructing the application and marking the occurrence
preserve the resulting index. -/

namespace RustM4.Reporting.Forward.Flow

open Aeneas.Std katlang_kernel

variable {s : scope.Scopes}

theorem examine (self arena owner d meter) (heads : Heads arena s) (prior : Backed s self) :
    Preserves s (rewrite.forward.Rewrites.arguments self arena s owner d meter) := by
  rintro ⟨_,_,_⟩ call
  exact built heads prior call

set_option maxHeartbeats 1500000 in
theorem forward (self arena map choices place meter)
    (heads : Heads arena s) (prior : Backed s self) :
    Preserves s (rewrite.forward.Rewrites.forward self arena map s choices place meter) := by
  unfold rewrite.forward.Rewrites.forward
  repeat' first | (apply examine; assumption; assumption) | flow_step

private theorem suffix (self arena map builder sig parts) (prior : Backed s self) :
    Preserves s (rewrite.Rewrites.suffix self arena map builder sig parts) := by
  unfold rewrite.Rewrites.suffix
  repeat' first | (apply register; assumption) | flow_step

private theorem composed (self arena map builder sig parts) (prior : Backed s self) :
    Preserves s (rewrite.Rewrites.composed self arena map builder sig parts) := by
  unfold rewrite.Rewrites.composed
  repeat' first | (apply suffix; assumption) | flow_step

set_option maxHeartbeats 650000 in
private theorem share (self arena map builder choices owner d) (prior : Backed s self) :
    Preserves s (rewrite.Rewrites.share self arena map builder choices owner d) := by
  unfold rewrite.Rewrites.share
  repeat' first | (apply register; assumption) | (apply composed; assumption) | flow_step

set_option maxHeartbeats 650000 in
private theorem demanded (self arena map choices place meter) (prior : Backed s self) :
    Preserves s (rewrite.Rewrites.demanded self arena map s choices place meter) := by
  unfold rewrite.Rewrites.demanded
  repeat' first | (apply share; assumption) | flow_step

private theorem insertCall (self arena map owner demand callee arguments) (prior : Backed s self) :
    Preserves s (rewrite.Rewrites.insert_call self arena map owner demand callee arguments) := by
  unfold rewrite.Rewrites.insert_call
  repeat' flow_step

set_option maxHeartbeats 1000000 in
theorem occurrence (self arena map choices place meter)
    (heads : Heads arena s) (prior : Backed s self) :
    Preserves s (rewrite.Rewrites.occurrence self arena map s choices place meter) := by
  unfold rewrite.Rewrites.occurrence
  repeat' first
    | (apply forward; assumption; assumption)
    | (apply demanded; assumption)
    | (apply insertCall; assumption)
    | flow_step

end RustM4.Reporting.Forward.Flow
