import Proofs.M4.Revisit
import Proofs.M4.RootReturns

/-! A successful structural walk has made no refusal. Raising its
limit preserves every transition and the returned height, even at
the largest machine word used to place a clause depth diagnostic. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel Access.Root

namespace HigherDepth

variable {g : graph.Graph} {w z : preflight.Walk} {k : Usize}

private theorem visit {p cost} (le : w.limit.val ≤ k.val)
    (step : preflight.Walk.enter w g p cost = .ok z) (clean : z.failure = none) :
    preflight.Walk.enter {w with limit := k} g p cost = .ok {z with limit := k} := by
  rw [preflight.Walk.enter] at step ⊢
  obtain ⟨⟨a,b⟩,key,step⟩ := returned step
  obtain ⟨site,location,step⟩ := returned step
  obtain ⟨o,seen,step⟩ := returned step
  simp only [key,location,seen,uncurry_apply_pair,bind_ok]
  cases o with
  | none =>
    obtain ⟨weight,weigh,step⟩ := returned step
    obtain ⟨prior,add,step⟩ := returned step
    split at step
    · cases Result.ok_injective step
      contradiction
    rename_i ok
    have high : ¬ prior > k := by
      change ¬ k.val < prior.val
      change ¬ w.limit.val < prior.val at ok
      omega
    obtain ⟨_,new,step⟩ := returned step
    obtain ⟨⟨_,_⟩,put,step⟩ := returned step
    obtain ⟨_,push,step⟩ := returned step
    cases Result.ok_injective step
    simp only [weigh,add,bind_ok,high,↓reduceIte,new,put,uncurry_apply_pair,push]
  | some i =>
    obtain ⟨o,get,step⟩ := returned step
    simp only [get,bind_ok]
    cases o with
    | none =>
      obtain ⟨_,_,step⟩ := returned step
      cases Result.ok_injective step
      contradiction
    | some slot =>
      cases slot with
      | none =>
        obtain ⟨_,_,step⟩ := returned step
        cases Result.ok_injective step
        contradiction
      | some h =>
        simp only [Structural.exceeds,bind_ok] at step ⊢
        split at step
        · obtain ⟨_,_,step⟩ := returned step
          cases Result.ok_injective step
          contradiction
        rename_i fits
        cases Result.ok_injective step
        simp only [decide_eq_true_eq] at fits ⊢
        rw [ite_eq_right (by omega)]

private theorem more {f} (k : Usize) (step : preflight.Walk.next w g f = .ok z) :
    preflight.Walk.next {w with limit := k} g f = .ok {z with limit := k} := by
  rw [preflight.Walk.next] at step ⊢
  obtain ⟨o,child,step⟩ := returned step
  rw [child,bind_ok]
  cases o with
  | none =>
    obtain ⟨_,sum,step⟩ := returned step
    obtain ⟨⟨_,_⟩,edit,step⟩ := returned step
    obtain ⟨⟨o,_⟩,get,step⟩ := returned step
    simp only [sum,edit,bind_ok,uncurry_apply_pair,get]
    cases o <;> cases Result.ok_injective step <;> rfl
  | some e =>
    obtain ⟨_,advance,step⟩ := returned step
    obtain ⟨_,fee,step⟩ := returned step
    obtain ⟨_,charge,step⟩ := returned step
    obtain ⟨⟨_,_⟩,site,step⟩ := returned step
    obtain ⟨_,push,step⟩ := returned step
    obtain ⟨_,extend,step⟩ := returned step
    cases Result.ok_injective step
    simp only [advance,fee,charge,site,bind_ok,uncurry_apply_pair,push,extend]

private theorem steps (g : graph.Graph) :
    ∀ p i v h limit profile,
      Returns (fun out => ∀ height, out = .Ok height →
        preflight.check_loop p g i v h core.num.Usize.MAX profile = .ok (.Ok height))
        (preflight.check_loop p g i v h limit profile) := by
  apply preflight.check_loop.fixpoint_induct g
    (motive := fun loop => ∀ p i v h limit profile,
      Returns (fun out => ∀ height, out = .Ok height →
        preflight.check_loop p g i v h core.num.Usize.MAX profile = .ok (.Ok height))
        (loop p i v h limit profile))
  · frame_admissible
  intro loop ih p i v h limit profile out run height eq
  subst out
  dsimp only at run
  obtain ⟨⟨o,rest⟩,pop,run⟩ := returned run
  rw [preflight.check_loop,pop,bind_ok,uncurry_apply_pair]
  cases o with
  | none => exact run
  | some task =>
    obtain ⟨z,step,run⟩ := returned run
    cases clean : z.failure with
    | some err =>
      rw [clean] at run
      cases Result.ok_injective run
    | none =>
      rw [clean] at run
      have call := ih _ _ _ _ _ _ _ run height rfl
      cases task with
      | Visit part path =>
        have raised := visit (k := core.num.Usize.MAX) (by
          simp [core.num.Usize.MAX]
          simp only [Usize.max,Usize.numBits]
          exact Nat.le_sub_one_of_lt limit.hBounds) step clean
        simp only [raised,bind_ok,clean]
        exact call
      | More f =>
        have raised := more core.num.Usize.MAX step
        simp only [raised,bind_ok,clean]
        exact call
      | Return f extra =>
        obtain ⟨_,charge,step⟩ := returned step
        obtain ⟨_,longer,step⟩ := returned step
        obtain ⟨_,push,step⟩ := returned step
        cases Result.ok_injective step
        simp only [charge,longer,push,bind_ok]
        exact call

end HigherDepth

theorem maximal_check {g p l q h} (run : preflight.check g p l q = .ok (.Ok h)) :
    preflight.check g p core.num.Usize.MAX q = .ok (.Ok h) := by
  rw [preflight.check] at run ⊢
  obtain ⟨_,start,run⟩ := returned run
  obtain ⟨_,empty,run⟩ := returned run
  obtain ⟨_,push,run⟩ := returned run
  rw [start,bind_ok,empty,bind_ok,push,bind_ok]
  exact HigherDepth.steps g _ _ _ _ _ _ _ run h rfl

end RustM4.Clauses
