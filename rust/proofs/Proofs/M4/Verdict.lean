import Proofs.M4.Each

/-! A settled orbit is a fixed point of the actual equations. A cycle
has a witness at distance at least two and never stabilizes. Distinguish
either result from the closed gate and from exhausted host resources. -/

namespace RustM4.Rounds.Law

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

def Stationary (p : Law) (x : Facts) : Prop :=
  ∀ k ∈ p.members, x.get k =
    composeWith (p.system.equation k) p.opened (readThrough p.members p.lower x.get)

def Oscillates (p : Law) : Prop :=
  ∃ a b, a + 2 ≤ b ∧
    (∀ k ∈ p.members, (orbit p.step p.gate a).get k = (orbit p.step p.gate b).get k) ∧
    ∀ m, sameState p.members (orbit p.step p.gate m) (orbit p.step p.gate (m+1)) = false

def Classified (p : Law) (b : State) (t : Reading) : Prop :=
  if gateLifts p.system p.opened p.members p.lower then
    (∃ x, p.Current b t x ∧ p.Stationary x) ∨ (p.model.invalid b t ∧ p.Oscillates)
  else p.Current b t p.gate

variable {p : Law} {a : State} {r : Reading} {recursive : Bool}

theorem cause {fuel b t} (verdict : means p.model b t (p.answer fuel)) :
    p.Classified b t := by
  unfold answer at verdict
  unfold Classified
  split at verdict
  next yes =>
    rw [ite_eq_left yes]
    cases h : completeLoop p.step (sameState p.members) fuel p.gate p.gate 0 1 with
    | exhausted => rw [h] at verdict; exact False.elim verdict
    | nonSettling =>
      rw [h] at verdict
      exact .inr ⟨verdict.1,nonSettling_never_settles _ _ _ _ h⟩
    | settled x =>
      rw [h] at verdict
      exact .inl ⟨x,verdict.1,fun k atK => settled_fixed_point _ _ _ _ h atK⟩
  next no => rw [ite_eq_right no]; exact verdict.1

theorem terminates (localLaw : PerKey p) (start : p.Start a r)
    (edges : Internal p.system p.opened p.members recursive)
    (room : a.bill.max_work.val + 2 ≤ Usize.max) :
    ∃ (b : State) (t : Reading), p.component a r recursive = .ok (t,b.graph,b.bill) ∧
      (b.bill.failure = none → p.Classified b t) := by
  obtain ⟨b,t,run,ok⟩ := computed (simultaneous localLaw) start edges
    (a.bill.max_work.val + 1) room (.inr (by unfold Payable; omega))
  exact ⟨b,t,run,fun clean => cause (ok.resolve_right (fun failure => failure clean))⟩

end RustM4.Rounds.Law
