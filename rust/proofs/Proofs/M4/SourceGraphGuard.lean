import Proofs.M4.HostInitial
import Proofs.M4.Iteration
import Proofs.Driver.Source
import Relations.M4.HostStorage

/-! The two source checks apply to ordinary and deferred analysis.
No new check is part of the submitted graph contract. -/

namespace RustM4.Configured.SourceGraphRoom

open Aeneas.Std katlang_kernel
open Host.Storage (cells)

def quarter (p : budget.Policy) : Nat := min p.envelope.val 1073741824 / 4

def Fits (g : graph.Graph) (p : budget.Policy) : Prop :=
  cells g ≤ quarter p ∧ g.members.val.length ≤ quarter p

open Aeneas Result RustM2

private theorem minimum (x y : Usize) :
    ∃ k, budget.min x y = .ok k ∧ k.val = min x.val y.val := by
  unfold budget.min
  split
  · exact ⟨_,rfl,min_eq_left (le_of_lt (by scalar_tac)) |>.symm⟩
  · exact ⟨_,rfl,min_eq_right (by scalar_tac) |>.symm⟩

/-- Neither saturating addition nor rounding down admits an excess.
The second test is independent of the existing cell weights. -/
theorem source_guard (g : graph.Graph) (p : budget.Policy) :
    ∃ b, budget.overgrown g p = .ok b ∧ (b = false ↔ Fits g p) := by
  obtain ⟨x,run,eq⟩ := minimum p.envelope budget.MAX_BYTES
  obtain ⟨d,div,den⟩ := RustBinder.total (Usize.div_spec x (y := 4#usize) (by simp))
  have platform := RustM3.Driver.platform
  simp [budget.MAX_BYTES] at eq
  simp at den
  unfold budget.overgrown
  simp only [lift,bind_ok,run,div]
  split <;> refine ⟨_,rfl,?_⟩ <;>
    simp [Fits,quarter,cells,UScalar.lt_equiv,Structural.saturated] at * <;> omega

/-- The extra clamp is confined to source passes and keeps the original stop. -/
theorem source_cap (m : budget.Meter) :
    ∃ k, budget.Meter.for_source m = .ok k ∧ k.failure = m.failure ∧
      k.cancel_at = m.cancel_at ∧ k.max_work.val = min m.max_work.val (Usize.max / 16) := by
  obtain ⟨d,div,den⟩ := RustBinder.total
    (Usize.div_spec core.num.Usize.MAX (y := 16#usize) (by simp))
  obtain ⟨x,run,eq⟩ := minimum m.max_work d
  have cap : budget.MAX_WORK = .ok d := by rw [budget.MAX_WORK]; exact div
  unfold budget.Meter.for_source
  rw [cap,bind_ok,run,bind_ok]
  refine ⟨_,rfl,rfl,rfl,?_⟩
  simpa [core.num.Usize.MAX] using eq.trans (congrArg (min m.max_work.val) den)

/-- A fresh selection has zero measured nodes and edges. A cancellation
at entry is the only possible stop, including with a zero envelope. -/
def entryStop (p : budget.Policy) : Option budget.Stop :=
  match p.cancel_at with
  | none => none
  | some t => if t.val = 0 then some .Cancelled else none

theorem empty_size {p : budget.Policy} {m : budget.Meter}
    (call : budget.Meter.sized ⟨0#usize,0#usize⟩ p = .ok m) :
    m.failure = entryStop p := by
  unfold budget.Meter.sized at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,prior,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  iterate 9 obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  unfold entryStop
  cases h : p.cancel_at with
  | none =>
    rw [h] at prior
    obtain ⟨_,_,step⟩ := returned prior
    obtain ⟨o,reason,last⟩ := returned step
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective last)
    simp [UScalar.lt_equiv] at reason
    obtain ⟨_,_,finish⟩ := returned reason
    simp at finish
    simp [finish]
  | some t =>
    rw [h] at prior
    obtain ⟨o,reason,last⟩ := returned prior
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective last)
    cases e : t.val with
    | zero =>
      rw [e] at reason
      simpa [e] using (Result.ok_injective reason).symm
    | succ n =>
      rw [e] at reason
      obtain ⟨_,_,step⟩ := returned reason
      simp [UScalar.lt_equiv] at step
      obtain ⟨_,_,finish⟩ := returned step
      simp at finish
      simp [finish,e]

end RustM4.Configured.SourceGraphRoom
