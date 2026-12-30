import Proofs.M4.SourceChainCharges

/-! Inspect a successful first-visit probe and its key allocation,
including the no-dependency path and a reused key. Neither a catalog
hit nor a successful outer return guarantees a clean meter. -/

namespace RustM4.SourceAdmission.SourceMeter

open Aeneas.Std katlang_kernel HostRules
open admission.validation

variable {s : admission.order.Order} {z u : Validation}

private theorem first_key {b k p}
    (call : Validation.first z s p k = .ok (b,u)) :
    Advances z.clock u.clock := by
  rw [Validation.first] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  case' isFalse =>
    obtain ⟨flag,_,call⟩ := returned call
    cases flag
    · cases Result.ok_injective call
      exact .refl _
  all_goals
    obtain ⟨flag,_,call⟩ := returned call
    obtain ⟨⟨m,_⟩,place,call⟩ := returned call
    have adv : Advances z.clock m := by
      cases flag
      · obtain ⟨_,_,place⟩ := returned place
        obtain ⟨⟨_,_⟩,run,place⟩ := returned place
        cases Result.ok_injective place
        exact region_charge run
      cases Result.ok_injective place
      exact .refl _
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · cases Result.ok_injective call
      exact adv
    obtain ⟨⟨ok,_⟩,pay,call⟩ := returned call
    cases ok
    · cases Result.ok_injective call
      exact adv.trans (allocation pay)
    obtain ⟨⟨⟨_,_⟩,_⟩,_,call⟩ := returned call
    cases Result.ok_injective call
    exact adv.trans (allocation pay)

/-- Only the alias check inside the production algorithm step remains. -/
def AliasCharges (g : graph.Graph) (s : admission.order.Order) : Prop :=
  ∀ c k i m out d t, admission.aliases.Chains.check c g s k i m = .ok (out,d,t) →
    Advances m t

variable {g : graph.Graph}

private theorem algorithm_charge (bills : AliasCharges g s) {i f out}
    (call : Validation.algorithm z g s i f = .ok (out,u)) :
    Advances z.clock u.clock := by
  rw [Validation.algorithm] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,pay,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  split at call
  · cases Result.ok_injective call
    exact spending pay
  obtain ⟨⟨_,_,_⟩,run,call⟩ := returned call
  cases Result.ok_injective call
  exact (spending pay).trans (bills _ _ _ _ _ _ _ run)

theorem enter_charge (bills : AliasCharges g s) {f}
    (call : Validation.enter z g s f = .ok u) :
    Advances z.clock u.clock := by
  rw [Validation.enter] at call
  obtain ⟨⟨p,_⟩,_,call⟩ := returned call
  obtain ⟨⟨b,_⟩,probe,call⟩ := returned call
  have adv := first_key probe
  cases b
  · cases Result.ok_injective call
    exact adv
  cases p
  case Body =>
    obtain ⟨a,_,call⟩ := returned call
    split at call
    · generalize a.parent = parent at call
      cases parent
      · cases Result.ok_injective call
        exact adv
      obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      exact adv
    obtain ⟨⟨_,_⟩,run,call⟩ := returned call
    have step := adv.trans (algorithm_charge bills run)
    simp only [uncurry_apply_pair] at call
    split at call
    · cases Result.ok_injective call
      exact step
    obtain ⟨⟨_,_,_⟩,grow,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact step.trans (extend_charge grow)
  case Level =>
    obtain ⟨⟨_,_,_⟩,run,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact adv.trans (host_charge run)
  case Head | Patterns =>
    cases Result.ok_injective call
    exact adv
  all_goals
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact adv

theorem next_charge {f} (call : Validation.next z g f = .ok u) :
    Advances z.clock u.clock := by
  rw [Validation.next] at call
  obtain ⟨o,_,call⟩ := returned call
  cases o
  · cases Result.ok_injective call
    exact .refl _
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact .refl _

end RustM4.SourceAdmission.SourceMeter
