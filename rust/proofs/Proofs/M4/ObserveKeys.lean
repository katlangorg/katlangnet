import Proofs.M4.ApplyKeys

/-! Agreement visits levels only while there are pending decisions
and the meter is clear. A skipped pass returns the original table. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Ownership.Settlement
open Ownership.Settlement.Trace (thread)

variable {base f t : «structure».Facts} {bound : Nat}

private theorem levels (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6)
    (formation : Bool) (a : agreement.Cover) :
    ∀ it x m flag, Kept base x bound → Returns (fun p => Kept base p.2.1 bound)
      (agreement.observe_loop1 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x m formation a flag) := by
  apply agreement.observe_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 formation a
    (motive := fun loop => ∀ it x m flag, Kept base x bound →
      Returns (fun p => Kept base p.2.1 bound) (loop it x m flag))
  · frame_admissible
  · intro loop ih it x m flag h p run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some id =>
      obtain ⟨⟨ok,_,_⟩,step,run⟩ := returned run
      cases ok <;> exact ih j _ _ _ (h.apply_cover step) _ run

theorem kept_observed (g : graph.Graph) (s : scope.Scopes) (x : Facts)
    (m : budget.Meter) (b : Bool) :
    Kept base x bound → Returns (fun p => Kept base p.2.1 bound) (agreement.observe g s x m b) := by
  intro h p run
  rw [agreement.observe] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run; exact h
  dsimp only at run
  split at run
  · cases Result.ok_injective run; exact h
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨cover,meter⟩,_,run⟩ := returned run
  change (if core.option.Option.is_none meter.failure then (do
    let iter ← core.slice.Slice.iter s.order.deref
    agreement.observe_loop1 iter g s.levels s.order s.earlier s.start s.regions s.unused
      s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads x meter
      b cover false)
    else Result.ok (false,x,meter)) = Result.ok p at run
  by_cases clear : core.option.Option.is_none meter.failure = true
  · simp only [ite_eq_left clear] at run
    obtain ⟨_,_,run⟩ := returned run
    exact levels g _ _ _ _ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ h _ run
  simp only [ite_eq_right clear] at run
  cases Result.ok_injective run
  exact h

theorem observed (g : graph.Graph) (s : scope.Scopes) (x : Facts)
    (m : budget.Meter) (b : Bool) :
    Keys x bound → Returns (fun p => Keys p.2.1 bound) (agreement.observe g s x m b) := by
  intro h p run
  exact (kept_observed g s x m b h.start p run).toKeys

end RustM4.Lookup.Census
