import Proofs.M4.SourceKeepingLoop
import Proofs.M4.RewritePlacement

/-! No step of a metered rewrite changes a name, a level, a declaration or a pattern, and none
changes the owner of a body. -/

namespace RustM4.Configured.SourceKeeping.Framed

open Aeneas.Std katlang_kernel Access.Root
open Access.Placement (Frame)
open Access.Placement.Keep (Keeps node rows putNode copied children spread invoke)
open scoped Access.Placement.Keep

private theorem generated : ∀ g m term origin, Keeps g (rewrite.generated g m term origin) := by
  intro g m term origin
  unfold rewrite.generated
  repeat' first | apply node | keep_step

set_option maxHeartbeats 1200000 in
private theorem emit : ∀ b g m kind own parent,
    Keeps g (katlang_kernel.rewrite.Builder.emit b g m kind own parent) := by
  intro b g m kind own parent
  unfold katlang_kernel.rewrite.Builder.emit
  repeat' first | apply generated | apply putNode | apply rows | keep_step

set_option maxHeartbeats 680000 in
private theorem grouped : ∀ g m items list, Keeps g (rewrite.group g m items list) := by
  intro g m items list
  unfold rewrite.group
  repeat' first | apply generated | keep_step

set_option maxHeartbeats 1200000 in
private theorem part_loop (ps last) : ∀ b g m,
    Keeps g (katlang_kernel.rewrite.Builder.part_loop b g m ps last) := by
  apply katlang_kernel.rewrite.Builder.part_loop.fixpoint_induct ps last
    (motive := fun loop => ∀ b g m, Keeps g (loop b g m))
  · frame_admissible
  · intro loop ih b g m
    dsimp only
    repeat' first | apply ih | apply emit | apply grouped | apply putNode | keep_step

private theorem part : ∀ b g m ps first last,
    Keeps g (katlang_kernel.rewrite.Builder.part b g m ps first last) := by
  intro b g m ps first last
  unfold katlang_kernel.rewrite.Builder.part
  repeat' first | apply rows | apply part_loop | keep_step

private theorem build : ∀ b g m ps, Keeps g (katlang_kernel.rewrite.Builder.build b g m ps) := by
  intro b g m ps
  unfold katlang_kernel.rewrite.Builder.build
  repeat' first | apply part | keep_step

set_option maxHeartbeats 2300000 in
private theorem forward : ∀ e g m sc s site x,
    Keeps g (katlang_kernel.rewrite.forward.Rewrites.forward e g m sc s site x) := by
  intro e g m sc s site x
  unfold katlang_kernel.rewrite.forward.Rewrites.forward
  repeat' first | apply build | apply invoke | keep_step

private theorem suffix : ∀ e g m b ps t,
    Keeps g (katlang_kernel.rewrite.Rewrites.suffix e g m b ps t) := by
  intro e g m b ps t
  unfold katlang_kernel.rewrite.Rewrites.suffix
  repeat' first | apply part | keep_step

private theorem composed_loop (first tail) : ∀ g j,
    Keeps g (rewrite.Rewrites.composed_loop g first tail j) := by
  apply rewrite.Rewrites.composed_loop.fixpoint_induct first tail
    (motive := fun loop => ∀ g j, Keeps g (loop g j))
  · frame_admissible
  · intro loop ih g j out call
    dsimp only at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨n,_,call⟩ := returned call
    cases n with
    | none => cases Result.ok_injective call; exact .refl _
    | some item =>
      obtain ⟨h,insert,call⟩ := returned call
      obtain ⟨k,_,call⟩ := returned call
      have prior : Frame g h := putNode _ _ _ _ insert
      exact prior.trans (ih _ k out call)

private theorem composed : ∀ e g m b ps t,
    Keeps g (katlang_kernel.rewrite.Rewrites.composed e g m b ps t) := by
  intro e g m b ps t
  unfold katlang_kernel.rewrite.Rewrites.composed
  repeat' first | apply part | apply suffix | apply composed_loop | keep_step

set_option maxHeartbeats 680000 in
private theorem share : ∀ e g m b s i d,
    Keeps g (katlang_kernel.rewrite.Rewrites.share e g m b s i d) := by
  intro e g m b s i d
  unfold katlang_kernel.rewrite.Rewrites.share
  repeat' first | apply build | apply composed | keep_step

set_option maxHeartbeats 680000 in
private theorem demanded : ∀ e g m sc s site x,
    Keeps g (katlang_kernel.rewrite.Rewrites.demanded e g m sc s site x) := by
  intro e g m sc s site x
  unfold katlang_kernel.rewrite.Rewrites.demanded
  repeat' first | apply share | keep_step

private theorem insert_call : ∀ e g m i d n r,
    Keeps g (rewrite.Rewrites.insert_call e g m i d n r) := by
  intro e g m i d n r
  unfold rewrite.Rewrites.insert_call
  repeat' first | apply invoke | keep_step

set_option maxHeartbeats 4000000 in
private theorem receiver : ∀ g m s n out,
    Keeps g (rewrite.Rewrites.lifted_receiver g m s n out) := by
  intro g m s n out
  unfold rewrite.Rewrites.lifted_receiver
  repeat' first | apply spread | apply rows | apply copied | keep_step

set_option maxHeartbeats 1600000 in
private theorem occurs : ∀ e g m sc s site x,
    Keeps g (katlang_kernel.rewrite.Rewrites.occurrence e g m sc s site x) := by
  intro e g m sc s site x
  unfold katlang_kernel.rewrite.Rewrites.occurrence
  repeat' first
    | apply forward
    | apply children
    | apply demanded
    | apply insert_call
    | apply receiver
    | apply spread
    | keep_step

set_option maxHeartbeats 680000 in
private theorem installs : ∀ e g s i x,
    Keeps g (katlang_kernel.rewrite.Rewrites.install e g s i x) := by
  intro e g s i x
  unfold katlang_kernel.rewrite.Rewrites.install
  repeat' keep_step

/-- One occurrence changes only expressions, rows and links. -/
theorem occurrence {e g m sc s site x p}
    (run : katlang_kernel.rewrite.Rewrites.occurrence e g m sc s site x = .ok p) : Frame g p.2.1 :=
  occurs _ _ _ _ _ _ _ p run

/-- The choice of a parameter list changes only the list of one body. -/
theorem install {e g s i x p} (run : katlang_kernel.rewrite.Rewrites.install e g s i x = .ok p) :
    Frame g p.2.1 := installs _ _ _ _ _ p run

end RustM4.Configured.SourceKeeping.Framed
