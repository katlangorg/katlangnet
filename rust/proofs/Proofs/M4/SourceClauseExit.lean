import Proofs.M4.SourceClauseRefund
import Proofs.M4.SourceClauseMark

/-! A selected copy may have entered the scope table before a
refusal. Only that case needs renewal of completed modules. Refunds,
forgetting temporary clauses and the level test are total. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 modules.source

/-- The outstanding operation after the loader discards temporary
clauses. The address here is the copy, not the original pending body. -/
def Renewal (a : Analysis) (mark : Attempt) (spreads : Bool) (i : graph.Instance) :=
  ∀ m, Modules.forget a.modules mark = .ok m →
    scope.Scopes.entered a.scopes i = .ok true →
      ∃ b, materialization.renew {a with
        facts := {a.facts with spreads}
        modules := m
        exposure := {a.exposure with complete := false}} = .ok b

private theorem retained {a b : Analysis} (run : materialization.renew a = .ok b) :
    b.admission = a.admission := by
  rw [materialization.renew] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  cases Result.ok_injective run
  rfl

theorem withdraw {a : Analysis} {mark : Attempt} {spreads : Bool} {i : graph.Instance}
    (renew : Renewal a mark spreads i) :
    ∃ b, materialization.withdraw a mark spreads i = .ok b ∧ b.admission = a.admission := by
  obtain ⟨m,_,discard,_⟩ := forget a.modules mark
  have check : ∃ b, scope.Scopes.entered a.scopes i = .ok b := by
    rw [scope.Scopes.entered,fetch,deref_val,bind_ok]
    cases a.scopes.levels.val[i.val]? with
    | none => exact ⟨_,rfl⟩
    | some _ =>
      dsimp only
      split <;> exact ⟨_,rfl⟩
  obtain ⟨b,test⟩ := check
  rw [materialization.withdraw,discard,bind_ok,test,bind_ok]
  cases b with
  | false => exact ⟨_,rfl,rfl⟩
  | true =>
    obtain ⟨z,run⟩ := renew m discard test
    have same := retained run
    exact ⟨z,run,same⟩

end RustM4.Clauses
