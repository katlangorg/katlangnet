import Proofs.M4.HostMeter
import Proofs.M4.RootReturns

/-! Follow actual meter returns through context construction and the
search for a region. A failed clock can still pass through a later
operation. The first failed charge must survive each such step. -/

namespace RustM4.SourceAdmission.SourceMeter

open Aeneas.Std katlang_kernel HostRules Access.Root
open admission.aliases

variable {g : graph.Graph} {s : admission.order.Order} {c d : Chains}
    {m t : Meter} {k x : Scope}

theorem spending {amount b} (call : budget.Meter.spend m amount = .ok (b,t)) :
    Advances m t := by
  obtain ⟨_,_,pay,h,_⟩ := charged m amount
  cases Result.ok_injective (pay.symm.trans call)
  exact h

theorem allocation {amount b} (call : budget.Meter.allocate m amount = .ok (b,t)) :
    Advances m t := by
  obtain ⟨_,_,pay,h,_⟩ := allocated m amount
  cases Result.ok_injective (pay.symm.trans call)
  exact h

theorem extend_charge {i} (call : Chains.extend c g s k i m = .ok (x,d,t)) :
    Advances m t := by
  rw [Chains.extend] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · cases Result.ok_injective call
    exact .refl _
  obtain ⟨hit,_,call⟩ := returned call
  cases hit
  case some =>
    cases Result.ok_injective call
    exact .refl _
  obtain ⟨⟨b,_⟩,pay,call⟩ := returned call
  cases b
  · cases Result.ok_injective call
    exact allocation pay
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact allocation pay

private theorem levels (g : graph.Graph) (s : admission.order.Order) :
    ∀ path c m k, Returns (fun p => Advances m p.2.2)
      (Chains.host_loop1 path c g s m k) := by
  apply Chains.host_loop1.fixpoint_induct g s
    (motive := fun loop => ∀ path c m k,
      Returns (fun p => Advances m p.2.2) (loop path c m k))
  · frame_admissible
  intro loop ih path c m k result run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o
  · cases Result.ok_injective run
    exact .refl _
  obtain ⟨⟨_,_⟩,pay,run⟩ := returned run
  obtain ⟨⟨_,_,_⟩,add,run⟩ := returned run
  exact ((spending pay).trans (extend_charge add)).trans (ih _ _ _ _ _ run)

theorem host_charge {i} (call : Chains.host c g s i m = .ok (x,d,t)) :
    Advances m t := by
  rw [Chains.host] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact levels g s _ _ _ _ _ call

private theorem search (c : Chains) (s : admission.order.Order) (ns : Slice graph.Name) :
    ∀ m k i, Returns (fun p => Advances m p.1) (Chains.region_loop c s ns m k i) := by
  apply Chains.region_loop.fixpoint_induct c s ns
    (motive := fun loop => ∀ m k i, Returns (fun p => Advances m p.1) (loop m k i))
  · frame_admissible
  intro loop ih m k i result run
  dsimp only at run
  split at run
  case isFalse =>
    cases Result.ok_injective run
    exact .refl _
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨o,_,run⟩ := returned run
  cases o
  · cases Result.ok_injective run
    exact .refl _
  obtain ⟨⟨_,_⟩,pay,run⟩ := returned run
  obtain ⟨b,_,run⟩ := returned run
  cases b <;> exact (spending pay).trans (ih _ _ _ _ run)

theorem region_charge {ns} (call : Chains.region c s ns k m = .ok (x,t)) :
    Advances m t := by
  rw [Chains.region] at call
  obtain ⟨b,_,call⟩ := returned call
  cases b
  · obtain ⟨⟨_,_⟩,run,call⟩ := returned call
    cases Result.ok_injective call
    exact search c s ns _ _ _ _ run
  cases Result.ok_injective call
  exact .refl _

end RustM4.SourceAdmission.SourceMeter
