import Proofs.M4.MemberSlots

/-! Adding the initial body slots and all earlier payload tables preserves
the owners of existing properties. No parser bound is needed on return. -/

namespace RustM4.SourceImage.PropertyOwners

open Aeneas.Std katlang_kernel Access.Placement.Pass Access.Root

namespace Tracking

variable {base : graph.Graph}

private theorem initialRows : ∀ self items arena,
    State base arena → Builds base (lower.Region.bundle self items arena) := by
  intro self items arena prior
  unfold lower.Region.bundle
  repeat' owner_step

theorem rowLoop (u i i1 i2 i3 i4) : ∀ iter arena,
    State base arena → Builds base (lower.append_loop1 iter arena u i i1 i2 i3 i4) := by
  apply lower.append_loop1.fixpoint_induct u i i1 i2 i3 i4
    (motive := fun loop => ∀ iter arena, State base arena → Builds base (loop iter arena))
  · frame_admissible
  · intro loop ih iter arena prior
    dsimp only
    repeat' first | (apply ih; owner_fact) | (apply initialRows; owner_fact) | owner_step

private theorem initialLinks : ∀ self items arena,
    State base arena → Builds base (lower.Region.links self items arena) := by
  intro self items arena prior
  unfold lower.Region.links
  repeat' owner_step

theorem linkLoop (u i i1 i2 i3 i4) : ∀ iter arena,
    State base arena → Builds base (lower.append_loop2 iter arena u i i1 i2 i3 i4) := by
  apply lower.append_loop2.fixpoint_induct u i i1 i2 i3 i4
    (motive := fun loop => ∀ iter arena, State base arena → Builds base (loop iter arena))
  · frame_admissible
  · intro loop ih iter arena prior
    dsimp only
    repeat' first | (apply ih; owner_fact) | (apply initialLinks; owner_fact) | owner_step

private theorem patternsLoop (self text doc) : ∀ iter arena list,
    State base arena → Builds base (lower.Region.pattern_list_loop iter self text doc arena list) := by
  apply lower.Region.pattern_list_loop.fixpoint_induct self text doc
    (motive := fun loop => ∀ iter arena list, State base arena → Builds base (loop iter arena list))
  · frame_admissible
  · intro loop ih iter arena list prior
    dsimp only
    repeat' first | (apply ih; owner_fact) | owner_step

theorem addPatterns : ∀ self items, State base self → Builds base (graph.Graph.signature self items) := by
  intro self items prior
  unfold graph.Graph.signature
  repeat' owner_step

private theorem patterns : ∀ self ps text doc arena,
    State base arena → Builds base (lower.Region.pattern_list self ps text doc arena) := by
  intro self ps text doc arena prior
  unfold lower.Region.pattern_list
  repeat' first | (apply patternsLoop; owner_fact) | (apply addPatterns; owner_fact) | owner_step

set_option maxHeartbeats 900000 in
theorem allPatterns (text v v1 v2 v3 v4 v5 v6 v7 o n o1 o2 u i i1 i2 i3 i4) : ∀ iter arena,
    State base arena → Builds base (lower.append_loop3 iter text v v1 v2 v3 v4 v5 v6 v7 o n o1 o2 arena u i i1 i2
      i3 i4) := by
  apply lower.append_loop3.fixpoint_induct text v v1 v2 v3 v4 v5 v6 v7 o n o1 o2 u i i1 i2 i3 i4
    (motive := fun loop => ∀ iter arena, State base arena → Builds base (loop iter arena))
  · frame_admissible
  · intro loop ih iter arena prior
    dsimp only
    repeat' first | (apply ih; owner_fact) | (apply patterns; owner_fact) | owner_step

set_option maxHeartbeats 550000 in
theorem bodySlots (u i i1 i2 i3 i4) : ∀ iter arena,
    State base arena → Builds base (lower.append_loop4 iter arena u i i1 i2 i3 i4) := by
  apply lower.append_loop4.fixpoint_induct u i i1 i2 i3 i4
    (motive := fun loop => ∀ iter arena, State base arena → Builds base (loop iter arena))
  · frame_admissible
  · intro loop ih iter arena prior
    dsimp only
    repeat' first | (apply ih; owner_fact) | (apply slot; owner_fact) | owner_step

set_option maxHeartbeats 550000 in
private theorem unpackLoop (self text) : ∀ iter arena captures,
    State base arena → Builds base (lower.Region.unpack_loop iter self text arena captures) := by
  apply lower.Region.unpack_loop.fixpoint_induct self text
    (motive := fun loop => ∀ iter arena captures, State base arena → Builds base (loop iter arena captures))
  · frame_admissible
  · intro loop ih iter arena captures prior
    dsimp only
    repeat' first | (apply ih; owner_fact) | owner_step

theorem unpack : ∀ self targets text arena,
    State base arena → Builds base (lower.Region.unpack self targets text arena) := by
  intro self targets text arena prior
  unfold lower.Region.unpack
  repeat' first | (apply unpackLoop; owner_fact) | (apply addPatterns; owner_fact) | owner_step

theorem addExpression : ∀ self term site,
    State base self → Builds base (graph.Graph.expression self term site) := by
  intro self term site prior
  unfold graph.Graph.expression
  repeat' owner_step

theorem addRows : ∀ self values, State base self → Builds base (graph.Graph.bundle self values) := by
  intro self values prior
  unfold graph.Graph.bundle
  repeat' owner_step

theorem single : ∀ self value, State base self → Builds base (graph.Graph.single self value) := by
  intro self value prior
  unfold graph.Graph.single
  repeat' first | (apply addRows; owner_fact) | owner_step

end Tracking

theorem rowLoop (u i i1 i2 i3 i4) : ∀ iter arena,
    Listed arena → Built (lower.append_loop1 iter arena u i i1 i2 i3 i4) :=
  fun iter arena prior => Tracking.projected
    (Tracking.rowLoop (base := arena) u i i1 i2 i3 i4 iter arena ⟨prior,id⟩)

theorem linkLoop (u i i1 i2 i3 i4) : ∀ iter arena,
    Listed arena → Built (lower.append_loop2 iter arena u i i1 i2 i3 i4) :=
  fun iter arena prior => Tracking.projected
    (Tracking.linkLoop (base := arena) u i i1 i2 i3 i4 iter arena ⟨prior,id⟩)

theorem addPatterns : ∀ self items, Listed self → Built (graph.Graph.signature self items) :=
  fun self items prior => Tracking.projected
    (Tracking.addPatterns (base := self) self items ⟨prior,id⟩)

theorem allPatterns (text v v1 v2 v3 v4 v5 v6 v7 o n o1 o2 u i i1 i2 i3 i4) : ∀ iter arena,
    Listed arena → Built (lower.append_loop3 iter text v v1 v2 v3 v4 v5 v6 v7 o n o1 o2 arena u i i1 i2
      i3 i4) :=
  fun iter arena prior => Tracking.projected
    (Tracking.allPatterns (base := arena) text v v1 v2 v3 v4 v5 v6 v7 o n o1 o2 u i i1 i2 i3 i4
      iter arena ⟨prior,id⟩)

theorem bodySlots (u i i1 i2 i3 i4) : ∀ iter arena,
    Listed arena → Built (lower.append_loop4 iter arena u i i1 i2 i3 i4) :=
  fun iter arena prior => Tracking.projected
    (Tracking.bodySlots (base := arena) u i i1 i2 i3 i4 iter arena ⟨prior,id⟩)

theorem unpack : ∀ self targets text arena,
    Listed arena → Built (lower.Region.unpack self targets text arena) :=
  fun self targets text arena prior => Tracking.projected
    (Tracking.unpack (base := arena) self targets text arena ⟨prior,id⟩)

theorem addExpression : ∀ self term site,
    Listed self → Built (graph.Graph.expression self term site) :=
  fun self term site prior => Tracking.projected
    (Tracking.addExpression (base := self) self term site ⟨prior,id⟩)

theorem addRows : ∀ self values, Listed self → Built (graph.Graph.bundle self values) :=
  fun self values prior => Tracking.projected
    (Tracking.addRows (base := self) self values ⟨prior,id⟩)

theorem single : ∀ self value, Listed self → Built (graph.Graph.single self value) :=
  fun self value prior => Tracking.projected
    (Tracking.single (base := self) self value ⟨prior,id⟩)

end RustM4.SourceImage.PropertyOwners
