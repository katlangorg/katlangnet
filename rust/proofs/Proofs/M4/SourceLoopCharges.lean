import Proofs.M4.SourceVisitCharges

/-! A charge trace through the actual returned validator loop. Neither
the result of the semantic checks nor the final meter is assumed clean. -/

namespace RustM4.SourceAdmission.SourceMeter

open Aeneas.Std katlang_kernel HostRules Access.Root

variable {g : graph.Graph} {s : admission.order.Order}

theorem loop_charge (bills : AliasCharges g s) :
    ∀ (z : admission.validation.Validation), Returns (fun p => Advances z.clock p.1) (admission.validation.check_loop g s z) := by
  apply admission.validation.check_loop.fixpoint_induct g s
    (motive := fun loop => ∀ (z : admission.validation.Validation), Returns (fun p => Advances z.clock p.1) (loop z))
  · frame_admissible
  intro loop ih z result run
  dsimp only at run
  split at run
  case isFalse =>
    cases Result.ok_injective run
    exact .refl _
  obtain ⟨⟨b,_⟩,pay,run⟩ := returned run
  have adv := spending pay
  cases b
  · cases Result.ok_injective run
    exact adv
  obtain ⟨⟨task,_⟩,_,run⟩ := returned run
  cases task with
  | none =>
    cases Result.ok_injective run
    exact adv
  | some job =>
    cases job with
    | Enter f =>
      obtain ⟨_,step,run⟩ := returned run
      exact (adv.trans (enter_charge bills step)).trans (ih _ _ run)
    | More f =>
      obtain ⟨_,step,run⟩ := returned run
      exact (adv.trans (next_charge step)).trans (ih _ _ run)

end RustM4.SourceAdmission.SourceMeter
