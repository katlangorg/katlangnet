import Proofs.M4.SourceRunsReports

/-! The runnable copies of the analyzer. -/

set_option Elab.async false
set_option maxRecDepth 100000

copy_runs katlang_kernel.preflight.check

namespace RustM4.SourceRuns

open Aeneas Aeneas.Std Result katlang_kernel

/-- The nesting check with the largest number must agree on both platforms. -/
noncomputable def checkMax (g : KernelRuns.graph.Graph) (p : KernelRuns.preflight.Part)
    (f : preflight.Profile) : Option (core.result.Result Nat KernelRuns.preflight.Rejection) :=
  @Option.rec _ (fun _ => Option (core.result.Result Nat KernelRuns.preflight.Rejection)) none
    (fun a => @core.result.Result.rec _ _ (fun _ => Option (core.result.Result Nat KernelRuns.preflight.Rejection))
      (fun x => @Option.rec _ (fun _ => Option (core.result.Result Nat KernelRuns.preflight.Rejection)) none
        (fun b => @core.result.Result.rec _ _
          (fun _ => Option (core.result.Result Nat KernelRuns.preflight.Rejection))
          (fun y => @Bool.rec (fun _ => Option (core.result.Result Nat KernelRuns.preflight.Rejection)) none
            (some (.Ok x)) (Nat.beq x y)) (fun _ => none) b)
        (KernelRuns.preflight.check g p 18446744073709551615 f)) (fun _ => none) a)
    (KernelRuns.preflight.check g p 4294967295 f)

theorem check_max (g' : KernelRuns.graph.Graph) (g : graph.Graph) (hg : KernelRuns.graph.Graph.same g' g)
    (p' : KernelRuns.preflight.Part) (p : preflight.Part) (hp : KernelRuns.preflight.Part.same p' p)
    (f' f : preflight.Profile) (hf : f' = f) :
    Runs (Sum Num KernelRuns.preflight.Rejection.same) (checkMax g' p' f')
      (preflight.check g p core.num.Usize.MAX f) := by
  intro a' e
  unfold checkMax at e
  cases c1 : KernelRuns.preflight.check g' p' 4294967295 f' with
  | none => rw [c1] at e; cases e
  | some a =>
  cases a with
  | Err _ => rw [c1] at e; cases e
  | Ok x =>
  cases c2 : KernelRuns.preflight.check g' p' 18446744073709551615 f' with
  | none => rw [c1,c2] at e; cases e
  | some b =>
  cases b with
  | Err _ => rw [c1,c2] at e; cases e
  | Ok y =>
  rw [c1,c2] at e
  change @Bool.rec _ _ _ (Nat.beq x y) = _ at e
  cases c3 : Nat.beq x y with
  | false => rw [c3] at e; cases e
  | true =>
  rw [c3] at e
  cases e
  have same := Nat.eq_of_beq_eq_true c3
  rcases System.Platform.numBits_eq with w | w
  · refine KernelRuns.preflight.check.same _ _ hg _ _ hp _ _ ?_ _ _ hf _ c1
    simp [Num,core.num.Usize.MAX,Usize.max,Usize.numBits,w]
  · refine KernelRuns.preflight.check.same _ _ hg _ _ hp _ _ ?_ _ _ hf _ (same ▸ c2)
    simp [Num,core.num.Usize.MAX,Usize.max,Usize.numBits,w]

end RustM4.SourceRuns

copy_given katlang_kernel.preflight.check max := RustM4.SourceRuns.check_max

namespace RustM4.SourceRuns

open Aeneas Aeneas.Std Result katlang_kernel

/-- Below both work ceilings the source clamp is the identity. The
copy stops when the ceilings could give different results. -/
def portable (m : budget.Meter) : Result budget.Meter := do
  massert (m.max_work ≤ 268435455#usize)
  ok m

end RustM4.SourceRuns

copy_runs RustM4.SourceRuns.portable

namespace RustM4.SourceRuns

open Aeneas Aeneas.Std Result katlang_kernel

theorem portable_same (m' : KernelRuns.budget.Meter) (m : budget.Meter)
    (h : KernelRuns.budget.Meter.same m' m) :
    Runs KernelRuns.budget.Meter.same (KernelRuns.portable m') (budget.Meter.for_source m) := by
  intro z e
  obtain ⟨k,run,rel⟩ := KernelRuns.portable.same _ _ h z e
  refine ⟨k,?_,rel⟩
  unfold portable massert at run
  split at run
  · rename_i bound
    simp only [bind_ok] at run
    cases Result.ok_injective run
    obtain ⟨d,div,den⟩ := RustBinder.total
      (Usize.div_spec core.num.Usize.MAX (y := 16#usize) (by simp))
    have cap : budget.MAX_WORK = .ok d := by rw [budget.MAX_WORK]; exact div
    have least : 4294967295 ≤ Usize.max := usize_room (Nat.le_refl _)
    simp [core.num.Usize.MAX,UScalar.le_equiv] at den bound
    unfold budget.Meter.for_source
    rw [cap,bind_ok,budget.min]
    split
    · rw [bind_ok]
    · rename_i ge
      have same : d = m.max_work := UScalar.eq_of_val_eq (by
        rw [UScalar.lt_equiv] at ge
        omega)
      rw [same,bind_ok]
  · simp at run

end RustM4.SourceRuns

copy_given katlang_kernel.budget.Meter.for_source same := RustM4.SourceRuns.portable_same

-- The two statements belong to `forwards`, the report of a parameter that forwarding cannot supply.
copy_runs 2 katlang_kernel.with_modules katlang_kernel.analyze
  katlang_kernel.materialization.select_clause katlang_kernel.run
