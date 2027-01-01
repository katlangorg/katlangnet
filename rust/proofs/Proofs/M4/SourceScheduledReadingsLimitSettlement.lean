import Proofs.M4.SourceScheduledReadingsLimitExposure

/-! No function of a settlement changes the work limit of its meter. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas.Std katlang_kernel
open Access.Root

set_option maxHeartbeats 1000000

/-! ## The queue of the settlement keeps the limit of its meter -/

limit_loop structure.solve.project_final_loop0 (iter arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
  facts meter) fixed (arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) over (iter facts meter) at meter
  [budget.Meter.spend,structure.solve.Changes.settle]
limit_fun structure.solve.project_final (arena scopes facts meter) at meter
  [structure.solve.project_final_loop0]
limit_fun structure.solve.finish (arena scopes facts meter) at meter [structure.solve.project_final]
limit_loop structure.solve.Queue.subscribe_loop (iter self scopes id meter) fixed (scopes id) over
  (iter self meter) at meter [budget.Meter.allocate]
limit_fun structure.solve.Queue.subscribe (self scopes id changes meter) at meter
  [structure.solve.Queue.subscribe_loop]
limit_loop structure.solve.Queue.process_loop (scopes self arena layers facts meter) fixed (arena)
  over (scopes self layers facts meter) at meter [budget.Meter.spend,structure.solve.Changes.settle,
  structure.solve.Queue.subscribe]
limit_fun structure.solve.Queue.process (self arena scopes layers facts meter) at meter
  [structure.solve.Queue.process_loop]

/-! ## The settlement keeps the limit of its meter -/

limit_fun structure.solve.Changes.certify (self meter) at meter [budget.Meter.spend]
limit_loop structure.agreement.Cover.apply_loop (self arena scopes facts id meter formation improved
  i) fixed (self arena scopes id formation) over (facts meter improved i) at meter
  [structure.solve.Changes.certify]
limit_fun structure.agreement.Cover.apply (self arena scopes facts id meter formation) at meter
  [structure.agreement.Cover.apply_loop]
/-- The places of the closing queue have a meter of their own. -/
theorem Limit.structure_agreement_Cover_close_loop : ∀ scopes arena facts self meter queue room,
    Fixed (bill meter)
      (structure.agreement.Cover.close_loop scopes self arena facts meter queue room) := by
  intro scopes arena facts self meter queue room
  refine ⟨?_⟩
  revert self meter queue room
  refine structure.agreement.Cover.close_loop.fixpoint_induct scopes arena facts
    (motive := fun go => ∀ self meter queue room,
      Access.Root.Returns (fun y => Aged (bill meter) (bill y)) (go self meter queue room)) ?_ ?_
  · frame_admissible
  intro go run
  have ih : ∀ self meter queue room,
      Fixed (bill meter) (go self meter queue room) := fun _ _ _ _ => ⟨run _ _ _ _⟩
  intro self meter queue room
  refine Fixed.run (c := bill meter) ?_
  dsimp only
  repeat' first
    | (with_reducible_and_instances apply Fixed.skip (m := structure.solve.Queue.subscribe _ _ _ _ _)
       limit_intro)
    | (with_reducible_and_instances apply Fixed.cast (ih ..)
       assumption)
    | (with_reducible_and_instances apply Fixed.cast (budget_Meter_stop ..)
       assumption)
    | (with_reducible_and_instances apply Fixed.cast (structure_solve_Changes_certify ..)
       exact Aged.refl _)
    | limit_step

theorem Limit.structure_agreement_Cover_close : ∀ self arena scopes facts meter, Fixed (bill meter)
    (structure.agreement.Cover.close self arena scopes facts meter) := by
  intro self arena scopes facts meter
  unfold structure.agreement.Cover.close
  exact .skip fun queue => .skip fun room => structure_agreement_Cover_close_loop _ _ _ _ _ _ _

limit_loop structure.agreement.observe_loop1 (iter arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 facts
  meter formation cover changed) fixed (arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 formation cover)
  over (iter facts meter changed) at meter [structure.agreement.Cover.apply_loop,
  structure.agreement.Cover.apply]
limit_fun structure.agreement.observe (arena scopes facts meter formation) at meter
  [structure.agreement.Cover.close,structure.agreement.observe_loop1]
limit_loop structure.solve.run_loop0 (arena scopes facts layers meter count q) fixed (arena count)
  over (scopes facts layers meter q) at meter [budget.Meter.spend,
  structure.solve.Queue.process_loop,structure.solve.Queue.process,structure.agreement.observe]
limit_fun structure.solve.run (arena scopes facts layers meter) at meter [budget.Meter.allocate,
  budget.Meter.record,structure.solve.finish,structure.solve.run_loop0]
limit_fun structure.settle (arena scopes facts layers meter) at meter [structure.solve.run]

end RustM4.Configured.SourceScheduledReadings
