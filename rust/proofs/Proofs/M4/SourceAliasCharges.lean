import Proofs.M4.HostMeter
import Proofs.M4.RootReturns

/-! Charges of a returned static alias check. The receiver path, lexical
search and chase need no termination or graph invariant. Each loop passes
on the meter it actually received from the preceding operation. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel HostRules

namespace SourceAliasCharges

open Access.Root admission.aliases

variable {c u : Chains} {g : graph.Graph} {s : admission.order.Order}
    {k : admission.aliases.Scope} {i : graph.Instance} {m t : Meter}

private theorem spent {a b} (call : budget.Meter.spend m a = .ok (b,t)) :
    Advances m t := by
  obtain ⟨_,_,pay,adv,_⟩ := charged m a
  cases Result.ok_injective (pay.symm.trans call)
  exact adv

private theorem reserved {a b} (call : budget.Meter.allocate m a = .ok (b,t)) :
    Advances m t := by
  obtain ⟨_,_,pay,adv,_⟩ := allocated m a
  cases Result.ok_injective (pay.symm.trans call)
  exact adv

private theorem extend {r} (call : Chains.extend c g s k i m = .ok (r,u,t)) :
    Advances m t := by
  unfold Chains.extend at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · cases Result.ok_injective call
    exact .refl _
  obtain ⟨link,_,call⟩ := returned call
  cases link with
  | some =>
    cases Result.ok_injective call
    exact .refl _
  | none =>
    obtain ⟨⟨room,_⟩,pay,call⟩ := returned call
    cases room
    · cases Result.ok_injective call
      exact reserved pay
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    cases Result.ok_injective call
    exact reserved pay

private theorem lexical (c : Chains) (g : graph.Graph) (s : admission.order.Order)
    (n : graph.Name) : ∀ m k found, Returns (fun p => Advances m p.2)
      (Chains.lexical_loop c g s n m k found) := by
  apply Chains.lexical_loop.fixpoint_induct c g s n
    (motive := fun loop => ∀ m k found, Returns (fun p => Advances m p.2) (loop m k found))
  · frame_admissible
  intro loop ih m k found out run
  dsimp only at run
  split at run
  case isFalse =>
    cases Result.ok_injective run
    exact .refl _
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨level,_,run⟩ := returned run
  cases level
  · cases Result.ok_injective run
    exact .refl _
  obtain ⟨⟨_,_⟩,pay,run⟩ := returned run
  obtain ⟨member,_,run⟩ := returned run
  cases member
  · exact (spent pay).trans (ih _ _ _ out run)
  obtain ⟨_,_,run⟩ := returned run
  exact (spent pay).trans (ih _ _ _ out run)

private theorem receivers (g : graph.Graph) :
    ∀ m steps node, Returns (fun p => Advances m p.1) (Chains.step_loop0 g m steps node) := by
  apply Chains.step_loop0.fixpoint_induct g
    (motive := fun loop => ∀ m steps node, Returns (fun p => Advances m p.1) (loop m steps node))
  · frame_admissible
  intro loop ih m steps node out run
  dsimp only at run
  obtain ⟨e,_,run⟩ := returned run
  generalize e.term = term at run
  cases term
  case Dot _ _ _ args _ =>
    cases args with
    | some =>
      cases Result.ok_injective run
      exact .refl _
    | none =>
      obtain ⟨⟨_,_⟩,pay,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact (spent pay).trans (ih _ _ _ out run)
  all_goals cases Result.ok_injective run; exact .refl _

private theorem members (g : graph.Graph) (s : admission.order.Order) :
    ∀ steps c m here, Returns (fun p => Advances m p.2.1)
      (Chains.step_loop1 steps c g s m here) := by
  apply Chains.step_loop1.fixpoint_induct g s
    (motive := fun loop => ∀ steps c m here, Returns (fun p => Advances m p.2.1)
      (loop steps c m here))
  · frame_admissible
  intro loop ih steps c m here out run
  dsimp only at run
  obtain ⟨⟨next,_⟩,_,run⟩ := returned run
  cases next
  · cases Result.ok_injective run
    exact .refl _
  cases here
  · exact ih _ _ _ _ out run
  obtain ⟨member,_,run⟩ := returned run
  cases member
  · exact ih _ _ _ _ out run
  obtain ⟨⟨_,_,_⟩,add,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact (extend add).trans (ih _ _ _ _ out run)

private theorem step {node loc} (call : Chains.step c g s k node m = .ok (loc,u,t)) :
    Advances m t := by
  unfold Chains.step at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨a,_,_⟩,up,call⟩ := returned call
  obtain ⟨e,_,call⟩ := returned call
  obtain ⟨⟨b,_⟩,head,call⟩ := returned call
  have lookup : Advances a b := by
    generalize e.term = term at head
    cases term
    case Read n =>
      obtain ⟨⟨_,_⟩,read,head⟩ := returned head
      cases Result.ok_injective head
      exact lexical c g s n a k none _ read
    case Block =>
      obtain ⟨_,_,head⟩ := returned head
      cases Result.ok_injective head
      exact .refl _
    all_goals cases Result.ok_injective head; exact .refl _
  obtain ⟨⟨_,_,here⟩,down,call⟩ := returned call
  have paid := ((receivers g m _ _ _ up).trans lookup).trans (members g s _ c b _ _ down)
  cases here
  · cases Result.ok_injective call
    exact paid
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call <;> cases Result.ok_injective call <;> exact paid

/-- An uncached alias requests space for both tables before spending work.
A cycle is detected only after these charges, before extension and the step. -/
private theorem follow (g : graph.Graph) (s : admission.order.Order) :
    ∀ current c m seen path cycle, Returns (fun p => Advances m p.2.1)
      (Chains.chase_loop0 current c g s m seen path cycle) := by
  apply Chains.chase_loop0.fixpoint_induct g s
    (motive := fun loop => ∀ current c m seen path cycle,
      Returns (fun p => Advances m p.2.1) (loop current c m seen path cycle))
  · frame_admissible
  intro loop ih current c m seen path cycle out run
  dsimp only at run
  cases current
  · cases Result.ok_injective run
    exact .refl _
  obtain ⟨body,_,run⟩ := returned run
  generalize body.kind = kind at run
  cases kind
  case Alias =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    case isFalse => exact ih _ _ _ _ _ _ out run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨room,_⟩,alloc,run⟩ := returned run
    cases room
    · exact (reserved alloc).trans (ih _ _ _ _ _ _ out run)
    obtain ⟨⟨_,_⟩,pay,run⟩ := returned run
    have paid := (reserved alloc).trans (spent pay)
    obtain ⟨⟨fresh,_⟩,_,run⟩ := returned run
    cases fresh
    · obtain ⟨_,_,run⟩ := returned run
      exact paid.trans (ih _ _ _ _ _ _ out run)
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_,_⟩,add,run⟩ := returned run
    obtain ⟨⟨_,_,_⟩,move,run⟩ := returned run
    exact ((paid.trans (extend add)).trans (step move)).trans (ih _ _ _ _ _ _ out run)
  all_goals exact ih _ _ _ _ _ _ out run

private theorem chase {cycle} (call : Chains.chase c g s k i m = .ok (cycle,u,t)) :
    Advances m t := by
  unfold Chains.chase at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_,_⟩,walk,call⟩ := returned call
  have paid := follow g s _ c m _ _ _ _ walk
  simp only [uncurry_apply_pair] at call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact paid
  cases Result.ok_injective call
  exact paid

end SourceAliasCharges

/-- Every returned alias check preserves the charge history, including
a refusal or a check that continues after a resource stop. -/
theorem source_alias_charges {c u : admission.aliases.Chains} {g : graph.Graph}
    {s : admission.order.Order} {k : admission.aliases.Scope} {i : graph.Instance}
    {m t : budget.Meter} {out : Option admission.Verdict}
    (call : admission.aliases.Chains.check c g s k i m = .ok (out,u,t)) :
    Advances m t := by
  unfold admission.aliases.Chains.check at call
  obtain ⟨body,_,call⟩ := returned call
  generalize body.kind = kind at call
  cases kind
  case Alias =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨shape,_,call⟩ := returned call
    cases shape
    · cases Result.ok_injective call
      exact .refl _
    obtain ⟨⟨cycle,_,_⟩,walk,call⟩ := returned call
    cases cycle
    · cases Result.ok_injective call
      exact SourceAliasCharges.chase walk
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact SourceAliasCharges.chase walk
  all_goals cases Result.ok_injective call; exact .refl _

end RustM4.SourceAdmission
