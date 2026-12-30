import Proofs.M4.MemberStorage

/-! Native operations and both math exports use the same property owner
rule as the declarations of the source document. -/

namespace RustM4.SourceImage.PropertyOwners

open Aeneas.Std katlang_kernel Access.Placement.Pass Access.Root

namespace Tracking

variable {base : graph.Graph}

set_option maxHeartbeats 900000 in
private theorem nativeSignature : ∀ arena contract a b c,
    State base arena → Builds base (prelude.signature arena contract a b c) := by
  intro arena contract a b c prior
  unfold prelude.signature
  repeat' first | (apply slot; owner_fact) | (apply addPatterns; owner_fact) | owner_step

private theorem member : ∀ arena owner «name» body,
    State base arena → Builds base (prelude.member arena owner «name» body) := by
  intro arena owner «name» body prior
  unfold prelude.member
  exact declare prior

private theorem register : ∀ arena owner spelling contract a b c,
    State base arena → Builds base (prelude.register arena owner spelling contract a b c) := by
  intro arena owner spelling contract a b c prior
  unfold prelude.register
  repeat' first | (apply nativeSignature; owner_fact) | (apply member; owner_fact) | owner_step

set_option maxHeartbeats 6200000 in
private theorem builtins : ∀ arena owner, State base arena → Builds base (prelude.builtins arena owner) := by
  intro arena owner prior
  unfold prelude.builtins
  repeat' first | (apply register; owner_fact) | owner_step

private theorem mathFunction : ∀ arena owner module canonical «alias» a b,
    State base arena → Builds base (prelude.math arena owner module canonical «alias» a b) := by
  intro arena owner module canonical «alias» a b prior
  unfold prelude.math
  repeat' first | (apply nativeSignature; owner_fact) | (apply member; owner_fact) | owner_step

set_option maxHeartbeats 6200000 in
private theorem mathematics : ∀ arena owner module,
    State base arena → Builds base (prelude.mathematics arena owner module) := by
  intro arena owner module prior
  unfold prelude.mathematics
  repeat' first | (apply mathFunction; owner_fact) | owner_step

private theorem operation : ∀ arena owner op,
    State base arena → Builds base (prelude.operation arena owner op) := by
  intro arena owner op prior
  unfold prelude.operation
  repeat' first
    | (apply slot; owner_fact)
    | (apply addPatterns; owner_fact)
    | (apply member; owner_fact)
    | owner_step

private theorem operationsLoop (owner) : ∀ iter arena,
    State base arena → Builds base (prelude.install_loop iter arena owner) := by
  apply prelude.install_loop.fixpoint_induct owner
    (motive := fun loop => ∀ iter arena, State base arena → Builds base (loop iter arena))
  · frame_admissible
  · intro loop ih iter arena prior
    dsimp only
    repeat' first | (apply ih; owner_fact) | (apply operation; owner_fact) | owner_step

set_option maxHeartbeats 900000 in
theorem install : ∀ arena operations, State base arena → Builds base (prelude.install arena operations) := by
  intro arena operations prior
  unfold prelude.install
  rintro ⟨_,_⟩ call
  obtain ⟨⟨owner,g⟩,first,call⟩ := returned call
  obtain ⟨h,standard,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,u⟩,directive,call⟩ := returned call
  obtain ⟨⟨mod,v⟩,ns,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,x⟩,installMath,call⟩ := returned call
  obtain ⟨y,math,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨z,other,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  cases Result.ok_injective call
  have a : State base g := slot prior _ first
  have b : State base h := builtins _ _ a _ standard
  have c : State base u := register _ _ _ _ _ _ _ b _ directive
  have d : State base v := slot c _ ns
  have e : State base x := member {v with names := names} owner _ mod d _ installMath
  have f : State base y := mathematics _ _ _ e _ math
  have last : State base z := operationsLoop _ _ _ f z other
  exact last

end Tracking

theorem install : ∀ arena operations, Listed arena → Built (prelude.install arena operations) :=
  fun arena operations prior => Tracking.projected
    (Tracking.install (base := arena) arena operations ⟨prior,id⟩)

end RustM4.SourceImage.PropertyOwners
