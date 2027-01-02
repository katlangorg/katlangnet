import Proofs.M4.DetectionPlacement

/-! Installing the selected signature and building a forwarding application
can change the formal list and expressions, never their physical owner. -/

namespace RustM4.Access.Placement.Keep

open Aeneas.Std katlang_kernel Root

set_option maxHeartbeats 350000 in
theorem install : ∀ self arena choices id meter,
    Keeps arena (rewrite.Rewrites.install self arena choices id meter) := by
  intro self arena choices id meter
  unfold rewrite.Rewrites.install
  repeat' keep_step

theorem earlierRows (map i) : ∀ iter arena i1,
    Keeps arena (rewrite.Rewrites.body_loop0 iter arena map i i1) := by
  apply rewrite.Rewrites.body_loop0.fixpoint_induct map i
    (motive := fun loop => ∀ iter arena i1, Keeps arena (loop iter arena i1))
  · frame_admissible
  · intro loop ih iter arena i1
    dsimp only
    repeat' first | apply ih | apply publish | keep_step

private theorem generated : ∀ arena map term origin,
    Keeps arena (rewrite.generated arena map term origin) := by
  intro arena map term origin
  unfold rewrite.generated
  repeat' first | apply node | keep_step

theorem putNode : ∀ arena container n, Keeps arena (rewrite.put arena container n) := by
  intro arena container n
  unfold rewrite.put
  repeat' keep_step

set_option maxHeartbeats 1200000 in
private theorem emit : ∀ self arena map kind own parent,
    Keeps arena (rewrite.Builder.emit self arena map kind own parent) := by
  intro self arena map kind own parent
  unfold rewrite.Builder.emit
  repeat' first | apply generated | apply putNode | apply rows | keep_step

set_option maxHeartbeats 680000 in
private theorem grouped : ∀ arena map items list,
    Keeps arena (rewrite.group arena map items list) := by
  intro arena map items list
  unfold rewrite.group
  repeat' first | apply generated | keep_step

set_option maxHeartbeats 1200000 in
private theorem builderLoop (patterns «until») : ∀ self arena map,
    Keeps arena (rewrite.Builder.part_loop self arena map patterns «until») := by
  apply rewrite.Builder.part_loop.fixpoint_induct patterns «until»
    (motive := fun loop => ∀ self arena map, Keeps arena (loop self arena map))
  · frame_admissible
  · intro loop ih self arena map
    dsimp only
    repeat' first | apply ih | apply emit | apply grouped | apply putNode | keep_step

theorem part : ∀ self arena map patterns «from» «until»,
    Keeps arena (rewrite.Builder.part self arena map patterns «from» «until») := by
  intro self arena map patterns «from» «until»
  unfold rewrite.Builder.part
  repeat' first | apply rows | apply builderLoop | keep_step

theorem build : ∀ self arena map patterns,
    Keeps arena (rewrite.Builder.build self arena map patterns) := by
  intro self arena map patterns
  unfold rewrite.Builder.build
  repeat' first | apply part | keep_step

set_option maxHeartbeats 680000 in
theorem invoke : ∀ arena map n arguments, Keeps arena (rewrite.invoke arena map n arguments) := by
  intro arena map n arguments
  unfold rewrite.invoke
  repeat' first | apply copied | keep_step

set_option maxHeartbeats 2300000 in
theorem forward : ∀ self arena map scopes choices «at» meter,
    Keeps arena (rewrite.forward.Rewrites.forward self arena map scopes choices «at» meter) := by
  intro self arena map scopes choices «at» meter
  unfold rewrite.forward.Rewrites.forward
  repeat' first | apply build | apply invoke | keep_step

end RustM4.Access.Placement.Keep

namespace RustM4.Access.Placement.Pass

open Aeneas.Std katlang_kernel

theorem install : ∀ self arena choices id meter,
    Preserves arena (rewrite.Rewrites.install self arena choices id meter) :=
  fun self arena choices id meter => Keep.stable (Keep.install self arena choices id meter)

theorem earlierRows (map i) : ∀ iter arena i1,
    Preserves arena (rewrite.Rewrites.body_loop0 iter arena map i i1) :=
  fun iter arena i1 => Keep.stable (Keep.earlierRows map i iter arena i1)

theorem putNode : ∀ arena container n, Preserves arena (rewrite.put arena container n) :=
  fun arena container n => Keep.stable (Keep.putNode arena container n)

theorem part : ∀ self arena map patterns «from» «until»,
    Preserves arena (rewrite.Builder.part self arena map patterns «from» «until») :=
  fun self arena map patterns «from» «until» => Keep.stable (Keep.part self arena map patterns «from» «until»)

theorem build : ∀ self arena map patterns,
    Preserves arena (rewrite.Builder.build self arena map patterns) :=
  fun self arena map patterns => Keep.stable (Keep.build self arena map patterns)

theorem invoke : ∀ arena map n arguments, Preserves arena (rewrite.invoke arena map n arguments) :=
  fun arena map n arguments => Keep.stable (Keep.invoke arena map n arguments)

theorem forward : ∀ self arena map scopes choices «at» meter,
    Preserves arena (rewrite.forward.Rewrites.forward self arena map scopes choices «at» meter) :=
  fun self arena map scopes choices «at» meter => Keep.stable (Keep.forward self arena map scopes choices «at» meter)

end RustM4.Access.Placement.Pass
