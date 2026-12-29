import Proofs.M4.MemberStorage

/-! Native operations and both math exports use the same property owner
rule as the declarations of the source document. -/

namespace RustM4.SourceImage.PropertyOwners

open Aeneas.Std katlang_kernel Access.Placement.Pass Access.Root

set_option maxHeartbeats 900000 in
private theorem nativeSignature : ∀ arena contract a b c,
    Listed arena → Built (prelude.signature arena contract a b c) := by
  intro arena contract a b c prior
  unfold prelude.signature
  repeat' first | (apply slot; owner_fact) | (apply addPatterns; owner_fact) | owner_step

private theorem member : ∀ arena owner «name» body,
    Listed arena → Built (prelude.member arena owner «name» body) := by
  intro arena owner «name» body prior
  unfold prelude.member
  exact declare prior

private theorem register : ∀ arena owner spelling contract a b c,
    Listed arena → Built (prelude.register arena owner spelling contract a b c) := by
  intro arena owner spelling contract a b c prior
  unfold prelude.register
  repeat' first | (apply nativeSignature; owner_fact) | (apply member; owner_fact) | owner_step

set_option maxHeartbeats 6200000 in
private theorem builtins : ∀ arena owner, Listed arena → Built (prelude.builtins arena owner) := by
  intro arena owner prior
  unfold prelude.builtins
  repeat' first | (apply register; owner_fact) | owner_step

private theorem mathFunction : ∀ arena owner module canonical «alias» a b,
    Listed arena → Built (prelude.math arena owner module canonical «alias» a b) := by
  intro arena owner module canonical «alias» a b prior
  unfold prelude.math
  repeat' first | (apply nativeSignature; owner_fact) | (apply member; owner_fact) | owner_step

set_option maxHeartbeats 6200000 in
private theorem mathematics : ∀ arena owner module,
    Listed arena → Built (prelude.mathematics arena owner module) := by
  intro arena owner module prior
  unfold prelude.mathematics
  repeat' first | (apply mathFunction; owner_fact) | owner_step

private theorem operation : ∀ arena owner op,
    Listed arena → Built (prelude.operation arena owner op) := by
  intro arena owner op prior
  unfold prelude.operation
  repeat' first
    | (apply slot; owner_fact)
    | (apply addPatterns; owner_fact)
    | (apply member; owner_fact)
    | owner_step

private theorem operationsLoop (owner) : ∀ iter arena,
    Listed arena → Built (prelude.install_loop iter arena owner) := by
  apply prelude.install_loop.fixpoint_induct owner
    (motive := fun loop => ∀ iter arena, Listed arena → Built (loop iter arena))
  · frame_admissible
  · intro loop ih iter arena prior
    dsimp only
    repeat' first | (apply ih; owner_fact) | (apply operation; owner_fact) | owner_step

set_option maxHeartbeats 900000 in
theorem install : ∀ arena operations, Listed arena → Built (prelude.install arena operations) := by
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
  have a : Listed g := slot prior _ first
  have b : Listed h := builtins _ _ a _ standard
  have c : Listed u := register _ _ _ _ _ _ _ b _ directive
  have d : Listed v := slot c _ ns
  have e : Listed x := member {v with names := names} owner _ mod d _ installMath
  have f : Listed y := mathematics _ _ _ e _ math
  have last : Listed z := operationsLoop _ _ _ f z other
  exact last

end RustM4.SourceImage.PropertyOwners
