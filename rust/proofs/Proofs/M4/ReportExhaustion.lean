import Proofs.M4.SourceRunsChecks
import Proofs.M4.ResolutionTrace

/-! The reports after a complete rewrite can exhaust the meter. The
former trace took the final meter for the meter of the rewrite, so it
fails here. The corrected trace keeps both.

The run starts from an internal state. A program with a waiting clause
supplies its graph and tables. Its order, regions and selection are empty
and it has no storage left. This is no claim about a submitted source. -/

open Aeneas Aeneas.Std Result

set_option backward.match.sparseCases false

namespace RustM4.SourceRuns

open katlang_kernel

namespace Exhausted

def reports (prior : Analysis) : Result Unit := do
  let choices ← signature.Selection.empty
  let m ← budget.Meter.apart prior.meter
  let scopes := { prior.scopes with
    order := alloc.vec.Vec.new graph.Instance, regions := alloc.vec.Vec.new graph.Instance }
  let x := { prior with scopes, selection := choices, meter := { m with max_storage := 0#usize } }
  let y ← resolve x x.root
  massert (y.rewrites.complete = true)
  let _ ← Look.given y.meter.failure
  ok ()

theorem reports_ok {prior : Analysis} {u} (call : reports prior = .ok u) :
    ∃ x y : Analysis, resolve x x.root = .ok y ∧
      x.selection.finished = false ∧ y.rewrites.complete = true ∧ y.meter.failure ≠ none := by
  rw [reports] at call
  obtain ⟨pick,start,call⟩ := returned call
  obtain ⟨m,_,call⟩ := returned call
  obtain ⟨y,step,call⟩ := returned call
  obtain ⟨_,done,call⟩ := returned call
  obtain ⟨stop,failed,_⟩ := returned call
  refine ⟨_,y,step,?_,Look.massert_iff.mp done,?_⟩
  · change pick.finished = false
    simp only [signature.Selection.empty,signature.System.new,scope.Index.new,catalog.Table.new,
      catalog.Catalog.new,bind_ok] at start
    rw [← Result.ok_injective start]
  · intro no
    exact (by simpa [no] using (Look.given_iff.mp failed))

end Exhausted

end RustM4.SourceRuns

copy_runs RustM4.SourceRuns.Exhausted.reports
copy_text exhausted_reports := "H(0) = 42\nH(n) = {\nTmp = load('m')\nA = ~x\nB = A\nG() = { B.foo\nfoo\nA.foo }\nTmp + n\n}\nH(0)"

namespace RustM4.SourceRuns.Exhausted

open katlang_kernel

private noncomputable def exercise : Option Unit := do
  let prior ← loading KernelRuns.text.exhausted_reports 1000 bare'
  KernelRuns.Exhausted.reports prior

private theorem tested : exercise = some () := by by_running

/-- The rewrite is complete and a report then stops the meter. -/
theorem after_rewrite :
    ∃ x y : Analysis, resolve x x.root = .ok y ∧
      x.selection.finished = false ∧ y.rewrites.complete = true ∧ y.meter.failure ≠ none := by
  have act := tested
  simp [exercise,Option.bind_eq_some_iff] at act
  obtain ⟨old,load,probe⟩ := act
  obtain ⟨_,_,units⟩ := submitted
    (s := "H(0) = 42\nH(n) = {\nTmp = load('m')\nA = ~x\nB = A\nG() = { B.foo\nfoo\nA.foo }\nTmp + n\n}\nH(0)")
    (l := KernelRuns.text.exhausted_reports) (by rfl) (by decide)
  obtain ⟨_,_,ops⟩ := operations
  obtain ⟨rs,_,empty⟩ := vector (R := KernelRuns.modules.source.Resource.same) .nil (by decide)
  have st : KernelRuns.modules.source.Inputs.same bare' ⟨rs,⟨64#usize,256#usize,8388608#usize⟩⟩ :=
    .mk _ _ empty _ _ limits_same
  obtain ⟨_,_,input⟩ := loading_same units 1000#usize ops st old load
  obtain ⟨_,call,_⟩ := KernelRuns.Exhausted.reports.same _ _ input _ probe
  exact reports_ok call

/-- The corrected trace holds on this run and the former one does not. -/
theorem source_report_exhaustion :
    ∃ x y : Analysis, resolve x x.root = .ok y ∧ Applied.Reported x x.root y ∧
      y.meter.failure ≠ none ∧ ¬ Applied.Resolution x y := by
  obtain ⟨x,y,run,start,done,bad⟩ := after_rewrite
  exact ⟨x,y,run,Applied.reported run start done,bad,fun old => bad old.clear⟩

theorem former_resolution_fails : ¬ ∀ {a : Analysis} {root b}, resolve a root = .ok b →
    a.selection.finished = false → b.rewrites.complete = true → Applied.Resolution a b := by
  intro claimed
  obtain ⟨_,_,run,start,done,bad⟩ := after_rewrite
  exact bad (claimed run start done).clear

end RustM4.SourceRuns.Exhausted
