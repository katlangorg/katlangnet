import Proofs.M4.NoticeFlat
import Proofs.M4.NoticeArguments

/-! All ways to construct a forwarding issue, including cache hits
and a stop while building or consulting the index. The only required
scope facts describe written signatures. -/

namespace RustM4.Reporting.Forward

open Aeneas.Std katlang_kernel

def Heads (g : graph.Graph) (s : scope.Scopes) : Prop :=
  Ownership.Aligned s.captures ∧ ∀ owner level body,
    scope.Scopes.level s owner = .ok level → level.parent ≠ none →
    graph.Graph.body g owner = .ok body → body.kind = .Written →
    Ownership.Recorded g s level.signature ∧ ∀ n, scope.Index.get s.inferred owner n = .ok none

set_option maxHeartbeats 650000 in
theorem refused {a g s owner d m refused a' m'}
    (heads : Heads g s) (prior : Backed s a)
    (call : rewrite.forward.Rewrites.refused_ordinary a g s owner d m = .ok (refused,a',m')) :
    Backed s a' := by
  rw [rewrite.forward.Rewrites.refused_ordinary] at call
  obtain ⟨l,level,call⟩ := returned call
  split at call
  · cases Result.ok_injective call
    exact prior
  rename_i parent someParent
  obtain ⟨body,read,call⟩ := returned call
  obtain ⟨flag,written,call⟩ := returned call
  split at call
  case isFalse =>
    cases Result.ok_injective call
    exact prior
  have kind : body.kind = .Written := by
    have yes : flag = true := by assumption
    subst flag
    cases eq : body.kind <;> simp [eq] at written ⊢
  obtain ⟨_,_,call⟩ := returned call
  split at call
  case' isTrue =>
    dsimp only at call
    split at call
    case' isFalse =>
      obtain ⟨items,rows,call⟩ := returned call
      obtain ⟨flat,check,call⟩ := returned call
      split at call
      case' isTrue =>
        have on : flat = true := by assumption
        subst flat
        obtain ⟨stored,closed⟩ := heads.2 owner l body level (by simp [someParent]) read kind
        have names := accounts level rows check heads.1 stored closed
        obtain ⟨_,_,call⟩ := returned call
        obtain ⟨⟨mid,_⟩,create,call⟩ := returned call
        have keep : Backed s mid := by
          split at create
          · exact ordinary prior create
          cases Result.ok_injective create
          exact prior
        obtain ⟨_,lookup,call⟩ := returned call
        split at call
        case' h_2 =>
          have valid := keep.2.get lookup
          obtain ⟨⟨count,budget⟩,remainingCall,call⟩ := returned call
          simp only [uncurry_apply_pair] at call
          split at call
          case' isFalse =>
            split at call
            case' isFalse =>
              have ready : budget.failure = none := by
                have no : ¬ core.option.Option.is_some budget.failure = true := by assumption
                simpa [core.option.Option.is_some] using no
              obtain ⟨⟨_,_⟩,_,call⟩ := returned call
              simp only [uncurry_apply_pair] at call
              split at call
              · obtain ⟨_,push,call⟩ := returned call
                cases Result.ok_injective call
                exact ⟨keep.1.shared valid names remainingCall ready push,keep.2⟩
        all_goals
          cases Result.ok_injective call
          exact keep
  all_goals
    cases Result.ok_injective call
    exact prior

theorem built {a g s owner d m out a' m'}
    (heads : Heads g s) (prior : Backed s a)
    (call : rewrite.forward.Rewrites.arguments a g s owner d m = .ok (out,a',m')) :
    Backed s a' :=
  arguments (fun _ _ _ step => refused heads prior step) call

end RustM4.Reporting.Forward
