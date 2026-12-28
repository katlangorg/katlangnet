import Proofs.M4.FactVote

namespace RustM4.Support

open Aeneas.Std katlang_kernel

variable {xs : SearchSpace} {p : Policy} {d : Domain} {t : Frontier}
variable {g : graph.Graph} {s : Reading} {m : budget.Meter}

/-- A stop inside support can be followed by one attempted enumeration
step. That step cannot classify any more trials or clear the stop. -/
theorem stopped (batch : Batch p d t xs) (bad : m.failure ≠ none)
    (env : scope.Scopes) (sys : signature.System) :
    ∃ endAt u, signature.search.Domain.step d g env sys s m t =
      .ok (none,g,s,endAt,u) ∧ endAt.failure = m.failure := by
  let width := core.num.Usize.saturating_add (alloc.vec.Vec.len d.links) (alloc.vec.Vec.len d.keys)
  rw [signature.search.Domain.step]
  simp only [lift,bind_ok]
  rw [signature.search.Domain.step_loop.eq_def]
  cases xs with
  | nil => exact ⟨m,t,by simp [signature.search.Frontier.pop,batch.stack.nil],rfl⟩
  | cons a xs =>
    obtain ⟨u,get,_,_⟩ := pop batch.stack
    obtain ⟨b,clock,charge,result,prior⟩ := spend m (core.num.Usize.saturating_add width 1#usize)
    have same := (prior bad).symm
    rw [same] at result
    have no : b = false := by cases b <;> simp_all
    subst b
    unfold width at charge
    exact ⟨clock,u,by simp [get,lift,charge,bad],same⟩

theorem stuck (batch : Batch p d t xs) (bad : m.failure ≠ none)
    (env : scope.Scopes) (sys : signature.System) (r : Votes.Rule) :
    ∃ endAt, signature.search.Domain.enumerate_loop t d.positions d.keys d.links g env sys s m r =
      .ok (g,s,endAt,r) ∧ endAt.failure = m.failure := by
  obtain ⟨clock,u,get,same⟩ := stopped (g := g) (s := s) batch bad env sys
  exact ⟨clock,by rw [signature.search.Domain.enumerate_loop,get,bind_ok];rfl,same⟩

end RustM4.Support
