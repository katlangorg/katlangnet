import Proofs.M4.ClosedGate

namespace RustM4.Rounds.Law

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

def answer (p : Law) (fuel : Nat) : RoundOutcome Facts :=
  if gateLifts p.system p.opened p.members p.lower then
    completeLoop p.step (sameState p.members) fuel p.gate p.gate 0 1
  else .settled p.gate

variable {p : Law} {a : State} {r : Reading}

theorem computed (law : p.Good) (start : p.Start a r) {recursive}
    (edges : Internal p.system p.opened p.members recursive)
    (fuel : Nat) (room : fuel + 1 ≤ Usize.max) (decides : p.answer fuel ≠ .exhausted ∨ Payable a fuel) :
    conclusion p.model (p.answer fuel) (p.component a r recursive) := by
  rcases enter law start edges with ⟨b,t,ok,spent,step⟩ | ⟨b,t,run,stop⟩
  · rw [step,afterGate,answer]
    unfold answer at decides
    cases gate : gateLifts p.system p.opened p.members p.lower
    · exact ⟨b,t,rfl,.inl ⟨ok,ok.clean⟩⟩
    apply correspondence law ok fuel room
    rcases decides with h|h
    · exact .inl (by simpa [gate] using h)
    right
    unfold Payable at *
    rw [spent.fixed]
    have := spent.increases
    omega
  exact ⟨b,t,run,.inr stop⟩

def Represents (p : Law) (g : graph.Graph) (r : Reading) (k : Key) : Cell → Prop
  | .fact f => ∃ a, cell r k = some a ∧ Encodes p.decode g a f
  | .meaningless => cell r k = none
  | _ => False

/-- Agreement at a G6 member, with the exact reference outcome,
including a cycle. The premises about lower cells rule out
propagation from a different component, treated separately. -/
theorem reference (law : p.Good) (start : p.Start a r) {recursive}
    (edges : Internal p.system p.opened p.members recursive)
    (fuel : Nat) (room : fuel + 1 ≤ Usize.max) (decides : p.answer fuel ≠ .exhausted ∨ Payable a fuel)
    (cells : Nat → Cell)
    (lower : lowerReads p.system p.opened p.members cells = p.lower)
    (live : (outsideReads p.system p.opened p.members).any (fun t => cells t == .exhausted) = false)
    (meaning : (outsideReads p.system p.opened p.members).any (fun t => cells t == .meaningless) = false) :
    ∃ (b : State) (t : Reading),
      p.component a r recursive = .ok (t,b.graph,b.bill) ∧
      (b.bill.failure = none → ∀ k ∈ p.ks,
        p.Represents b.graph t k (evalComponent p.system p.opened fuel p.members cells k.val)) := by
  obtain ⟨b,t,run,verdict⟩ := computed law start edges fuel room decides
  refine ⟨b,t,run,?_⟩
  intro clean k atK
  have result := verdict.resolve_right (fun failure => failure clean)
  have reduce :
      evalComponent p.system p.opened fuel p.members cells k.val =
      match p.answer fuel with
      | .exhausted => Cell.exhausted
      | .nonSettling => Cell.meaningless
      | .settled x => Cell.fact (x.get k.val) := by
    simp [evalComponent,live,meaning,lower,answer,gate,step]
    cases gateLifts p.system p.opened p.members p.lower <;> simp
    cases completeLoop (roundStep p.system p.opened p.members p.lower) (sameState p.members) fuel
      (gateState p.system p.opened p.members p.lower) (gateState p.system p.opened p.members p.lower) 0 1 <;> rfl
  rw [reduce]
  cases h : p.answer fuel with
  | exhausted =>
    rw [h] at result
    exact False.elim result
  | nonSettling =>
    rw [h] at result
    exact result.1.2 k atK
  | settled x =>
    rw [h] at result
    have ok : p.Current b t x := result.1
    exact point ok.cells k atK

end RustM4.Rounds.Law
