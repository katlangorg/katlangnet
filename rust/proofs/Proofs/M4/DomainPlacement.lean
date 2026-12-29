import Proofs.M4.ShapePlacement

/-! Both the exploration of tentative guards and the classification of an
entire component preserve placement, for every outcome of the search. -/

namespace RustM4.Access.Placement.Pass

open Aeneas.Std katlang_kernel Root

set_option maxHeartbeats 350000 in
private theorem oneEquation : ∀ self arena scopes system key meter,
    Preserves arena (signature.rounds.Reading.equation self arena scopes system key meter) := by
  intro self arena scopes system key meter
  unfold signature.rounds.Reading.equation
  repeat' first | apply composeShape | pass_step

set_option maxHeartbeats 350000 in
private theorem advanceLoop (o v v1 v2 v3 i i1 scopes system) : ∀ iter arena meter next,
    Preserves arena (signature.rounds.Reading.step_loop iter o v v1 v2 v3 i i1 arena scopes system
      meter next) := by
  apply signature.rounds.Reading.step_loop.fixpoint_induct o v v1 v2 v3 i i1 scopes system
    (motive := fun loop => ∀ iter arena meter next, Preserves arena (loop iter arena meter next))
  · frame_admissible
  · intro loop ih iter arena meter next
    dsimp only
    repeat' first | apply ih | apply oneEquation | pass_step

private theorem advance : ∀ self arena scopes system keys meter,
    Preserves arena (signature.rounds.Reading.step self arena scopes system keys meter) := by
  intro self arena scopes system keys meter
  unfold signature.rounds.Reading.step
  repeat' first | apply advanceLoop | pass_step

set_option maxHeartbeats 680000 in
private theorem stabilizeLoop (scopes system keys) : ∀ self arena meter saved age width,
    Preserves arena (signature.rounds.Reading.settle_loop self arena scopes system keys meter saved age
      width) := by
  apply signature.rounds.Reading.settle_loop.fixpoint_induct scopes system keys
    (motive := fun loop => ∀ self arena meter saved age width, Preserves arena (loop self arena meter
      saved age width))
  · frame_admissible
  · intro loop ih self arena meter saved age width
    dsimp only
    repeat' first | apply ih | apply advance | pass_step

private theorem stabilize : ∀ self arena scopes system keys meter,
    Preserves arena (signature.rounds.Reading.settle self arena scopes system keys meter) := by
  intro self arena scopes system keys meter
  unfold signature.rounds.Reading.settle
  repeat' first | apply stabilizeLoop | pass_step

set_option maxHeartbeats 350000 in
theorem component : ∀ self arena scopes system keys recursive meter,
    Preserves arena (signature.rounds.Reading.component self arena scopes system keys recursive meter)
      := by
  intro self arena scopes system keys recursive meter
  unfold signature.rounds.Reading.component
  repeat' first | apply advance | apply stabilize | pass_step

set_option maxHeartbeats 680000 in
private theorem classifyLoop (scopes system v i) : ∀ iter self arena meter,
    Preserves arena (signature.rounds.Reading.classify_loop iter self arena scopes system meter v i) :=
      by
  apply signature.rounds.Reading.classify_loop.fixpoint_induct scopes system v i
    (motive := fun loop => ∀ iter self arena meter, Preserves arena (loop iter self arena meter))
  · frame_admissible
  · intro loop ih iter self arena meter
    dsimp only
    repeat' first | apply ih | apply component | pass_step

theorem classify : ∀ self arena scopes system domain meter,
    Preserves arena (signature.rounds.Reading.classify self arena scopes system domain meter) := by
  intro self arena scopes system domain meter
  unfold signature.rounds.Reading.classify
  repeat' first | apply classifyLoop | pass_step

set_option maxHeartbeats 680000 in
private theorem trialLoop (i v v1 scopes system width) : ∀ frontier arena state meter,
    Preserves arena (signature.search.Domain.step_loop frontier i v v1 arena scopes system state meter
      width) := by
  apply signature.search.Domain.step_loop.fixpoint_induct i v v1 scopes system width
    (motive := fun loop => ∀ frontier arena state meter, Preserves arena (loop frontier arena state
      meter))
  · frame_admissible
  · intro loop ih frontier arena state meter
    dsimp only
    repeat' first | apply ih | apply classify | pass_step

private theorem trial : ∀ self arena scopes system state meter frontier,
    Preserves arena (signature.search.Domain.step self arena scopes system state meter frontier) := by
  intro self arena scopes system state meter frontier
  unfold signature.search.Domain.step
  repeat' first | apply trialLoop | pass_step

set_option maxHeartbeats 350000 in
private theorem supportLoop (self scopes system assigned) : ∀ frontier arena state meter verdict,
    Preserves arena (signature.search.Domain.support_loop frontier self arena scopes system state meter
      assigned verdict) := by
  apply signature.search.Domain.support_loop.fixpoint_induct self scopes system assigned
    (motive := fun loop => ∀ frontier arena state meter verdict, Preserves arena (loop frontier arena
      state meter verdict))
  · frame_admissible
  · intro loop ih frontier arena state meter verdict
    dsimp only
    repeat' first | apply ih | apply trial | pass_step

private theorem support : ∀ self arena scopes system state meter assigned,
    Preserves arena (signature.search.Domain.support self arena scopes system state meter assigned) :=
      by
  intro self arena scopes system state meter assigned
  unfold signature.search.Domain.support
  repeat' first | apply supportLoop | pass_step

set_option maxHeartbeats 680000 in
private theorem enumerateLoop (i v v1 scopes system) : ∀ frontier arena state meter rule,
    Preserves arena (signature.search.Domain.enumerate_loop frontier i v v1 arena scopes system state
      meter rule) := by
  apply signature.search.Domain.enumerate_loop.fixpoint_induct i v v1 scopes system
    (motive := fun loop => ∀ frontier arena state meter rule, Preserves arena (loop frontier arena
      state meter rule))
  · frame_admissible
  · intro loop ih frontier arena state meter rule
    dsimp only
    repeat' first | apply ih | apply trial | apply support | pass_step

private theorem enumerate : ∀ self arena scopes system state meter rule,
    Preserves arena (signature.search.Domain.enumerate self arena scopes system state meter rule) := by
  intro self arena scopes system state meter rule
  unfold signature.search.Domain.enumerate
  repeat' first | apply enumerateLoop | pass_step

theorem solve : ∀ self arena scopes system state meter,
    Preserves arena (signature.search.Domain.solve self arena scopes system state meter) := by
  intro self arena scopes system state meter
  unfold signature.search.Domain.solve
  repeat' first | apply enumerate | pass_step

end RustM4.Access.Placement.Pass
