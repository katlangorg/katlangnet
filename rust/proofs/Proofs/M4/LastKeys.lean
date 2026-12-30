import Proofs.M4.RecoveredKeys
import Proofs.M4.FinalKeys

/-! The final flag reflects the solver status. A failed meter
suppresses the flag and leaves the projected table in place. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Ownership.Settlement
open Ownership.Settlement.Trace (thread)

variable {base f t : «structure».Facts} {bound : Nat}

theorem Kept.flag (h : Kept base f bound) (b : Bool) : Kept base {f with settled := b} bound :=
  ⟨⟨h.size,h.candidates,h.absent,h.branches,h.recovered,h.offered,h.provided,h.answers⟩,
        h.prior.declaring,h.prior.offered,h.prior.recovered,h.prior.candidates,h.prior.branches,
        h.prior.posted,h.prior.listed⟩

theorem Kept.finish {g s u m m'} (h : Kept base f bound)
    (run : solve.finish g s f m = .ok (u,t,m')) : Kept base t bound := by
  rw [solve.finish] at run
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ok⟩,_,run⟩ := returned run
  obtain ⟨⟨_,meter⟩,final,run⟩ := returned run
  have indexed := h.project_final final
  change (if core.option.Option.is_some meter.failure then Result.ok (_,_,meter) else _) =
    Result.ok (u,t,m') at run
  by_cases stopped : core.option.Option.is_some meter.failure = true
  · simp only [ite_eq_left stopped] at run
    cases Result.ok_injective run; exact indexed
  simp only [ite_eq_right stopped] at run
  cases ok with
  | false => cases Result.ok_injective run; exact indexed.flag _
  | true =>
    obtain ⟨empty,_,run⟩ := returned run
    cases empty with
    | true => cases Result.ok_injective run; exact indexed.flag _
    | false =>
      obtain ⟨_,step,run⟩ := returned run
      cases Result.ok_injective run
      exact (indexed.recover step).flag _

theorem Keys.flag (h : Keys f bound) (b : Bool) : Keys {f with settled := b} bound :=
  (h.start.flag b).toKeys

theorem Keys.finish {g s u m m'} (h : Keys f bound)
    (run : solve.finish g s f m = .ok (u,t,m')) : Keys t bound :=
  (h.start.finish run).toKeys

end RustM4.Lookup.Census
