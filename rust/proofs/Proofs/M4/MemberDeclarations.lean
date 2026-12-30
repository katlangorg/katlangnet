import Proofs.M4.MemberStorage

/-! One assignment creates several declarations. Follow each new property
through the entire batch, including the hidden holder and its projections. -/

namespace RustM4.SourceImage.PropertyOwners

open Aeneas.Std katlang_kernel Access.Placement.Pass Access.Root

namespace Tracking

variable {base : graph.Graph}

set_option maxHeartbeats 1600000 in
private theorem targetLoop (self owner source text signature) : ∀ iter arena,
    State base arena → Builds base (lower.Region.assignment_loop iter self owner source text arena signature) :=
      by
  apply lower.Region.assignment_loop.fixpoint_induct self owner source text signature
    (motive := fun loop => ∀ iter arena, State base arena → Builds base (loop iter arena))
  · frame_admissible
  · intro loop ih iter arena prior
    dsimp only
    repeat' first
      | (apply ih; owner_fact)
      | (apply slot; owner_fact)
      | (apply addExpression; owner_fact)
      | (apply single; owner_fact)
      | (apply declare; owner_fact)
      | owner_step

private theorem targets : ∀ self owner source targets text arena,
    State base arena → Builds base (lower.Region.assignment self owner source targets text arena) := by
  intro self owner source targets text arena prior
  unfold lower.Region.assignment
  repeat' first | (apply unpack; owner_fact) | (apply targetLoop; owner_fact) | owner_step

private theorem branchLoop (self family) : ∀ iter arena,
    State base arena → Builds base (lower.Region.family_loop iter self arena family) := by
  apply lower.Region.family_loop.fixpoint_induct self family
    (motive := fun loop => ∀ iter arena, State base arena → Builds base (loop iter arena))
  · frame_admissible
  · intro loop ih iter arena prior
    dsimp only
    repeat' first | (apply ih; owner_fact) | owner_step

set_option maxHeartbeats 900000 in
private theorem branches : ∀ self owner group text arena,
    State base arena → Builds base (lower.Region.family self owner group text arena) := by
  intro self owner group text arena prior
  unfold lower.Region.family
  repeat' first
    | (apply declare; owner_fact)
    | (apply slot; owner_fact)
    | (apply branchLoop; owner_fact)
    | owner_step

set_option maxHeartbeats 900000 in
private theorem membersLoop (self owner text tree) : ∀ iter arena,
    State base arena → Builds base (lower.Region.members_loop iter self owner text tree arena) := by
  apply lower.Region.members_loop.fixpoint_induct self owner text tree
    (motive := fun loop => ∀ iter arena, State base arena → Builds base (loop iter arena))
  · frame_admissible
  · intro loop ih iter arena prior
    dsimp only
    repeat' first
      | (apply ih; owner_fact)
      | (apply declare; owner_fact)
      | (apply targets; owner_fact)
      | (apply branches; owner_fact)
      | owner_step

private theorem members : ∀ self owner scope text tree arena,
    State base arena → Builds base (lower.Region.members self owner scope text tree arena) := by
  intro self owner scope text tree arena prior
  unfold lower.Region.members
  repeat' first | (apply membersLoop; owner_fact) | owner_step

set_option maxHeartbeats 550000 in
private theorem declarationLoop (text u i i1 i2 i3 i4 v v1 v2 v3 v4 v5) : ∀ iter arena,
    State base arena → Builds base (lower.append_loop5 iter text arena u i i1 i2 i3 i4 v v1 v2 v3 v4 v5) := by
  apply lower.append_loop5.fixpoint_induct text u i i1 i2 i3 i4 v v1 v2 v3 v4 v5
    (motive := fun loop => ∀ iter arena, State base arena → Builds base (loop iter arena))
  · frame_admissible
  · intro loop ih iter arena prior
    dsimp only
    repeat' first | (apply ih; owner_fact) | (apply members; owner_fact) | owner_step

set_option maxHeartbeats 900000 in
theorem append : ∀ unit text doc arena, State base arena → Builds base (lower.append unit text doc arena) := by
  intro unit text doc arena prior
  unfold lower.append
  repeat' first
    | (apply rowLoop; owner_fact)
    | (apply linkLoop; owner_fact)
    | (apply allPatterns; owner_fact)
    | (apply bodySlots; owner_fact)
    | (apply declarationLoop; owner_fact)
    | owner_step

end Tracking

theorem append : ∀ unit text doc arena, Listed arena → Built (lower.append unit text doc arena) :=
  fun unit text doc arena prior => Tracking.projected
    (Tracking.append (base := arena) unit text doc arena ⟨prior,id⟩)

end RustM4.SourceImage.PropertyOwners
