import Proofs.M4.ReadingCost

/-! Termination currency for the cycle search. A nonempty completed
round consumes at least one unit of the same ledger, including when
every composition is closed. Reads and storage never replenish work. -/

namespace RustM4.Rounds

open Aeneas.Std katlang_kernel

theorem progress {c : Context} {r : Reading} {a b : State} {ks xs}
    (path : Simultaneous c r a ks b xs) (present : ks ≠ []) : Progress a.bill b.bill := by
  induction path with
  | nil => exact (present rfl).elim
  | @cons a u d k ks ans out call rest ih =>
    have step := single (c := c) (u := a) (v := u) call
    by_cases empty : ks = []
    · subst ks
      cases rest
      exact step
    have next := ih empty
    exact ⟨step.increases.trans next.increases,by rw [←step.fixed];exact next.bounded,
      next.fixed.trans step.fixed⟩

def Payable (a : State) (fuel : Nat) : Prop :=
  a.bill.max_work.val < fuel + a.bill.work.val

theorem less {a b : State} {fuel} (h : Payable a (fuel+1)) (spent : Progress a.bill b.bill) :
    Payable b fuel := by
  unfold Payable at *
  rw [spent.fixed]
  have := spent.increases
  omega

end RustM4.Rounds
