import Proofs.M4.SourceSheetExposureShape
import Proofs.M4.SourceOpeningBudget

/-! The reserve is small compared with the policy of the *loaded*
program. The argument bundle contributes once to the edge count.
The source bound keeps the estimate valid even on a 32 bit target. -/

namespace RustM4.Sheet.SourceSheetExposure

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

open HostRules hiding ordinary

variable {t : Text} {p : Parsed} {g : graph.Graph} {l : Loaded}
  {x : graph.Algorithm} {row : graph.Node} {c : Option Cast}
  {m : budget.Meter} {s : Analysis}

/-- Work for both walks, including the two body visits when the
worksheet declares an algorithm. -/
def work (w : syntax.Worksheet) := collecting w + checking w

private theorem per_slot (xs : List syntax.Argument) :
    (xs.map visits).sum + (xs.map checks).sum ≤ 8 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,visits,checks]
    cases x.expression.term <;> cases x.spread <;> simp only [↓reduceIte,Bool.false_eq_true] <;> omega

theorem charges (e : Entered t p g l x row c) :
    work p.worksheet ≤ 32779 ∧ work p.worksheet ≤ 11 + 8 * linkUnits l.program ∧
    lookups p.worksheet ≤ 1 := by
  obtain ⟨_,_,_,load⟩ := e.acquired
  obtain ⟨program,plan⟩ := load.plan
  have scene := load.scene
  generalize p.worksheet = w at scene plan ⊢
  cases scene with
  | literal => simp [work,collecting,checking,lookups]; omega
  | @call dc w body root clause =>
    have small : w.arguments.val.length ≤ 4096 := by
      cases program with
      | Literal => exact plan.elim
      | Call => exact plan.1.source.size
    obtain ⟨v,at_,eq⟩ := clause.call.args
    have length : v.val.length ≤ (l.program.rows.val.map fun v => v.val.length).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨v,List.mem_of_getElem? at_,rfl⟩)
    rw [eq,clause.call.each.length_eq] at length
    have bound := per_slot w.arguments.val
    simp only [work,collecting,checking,linkUnits,lookups]
    exact ⟨by omega,by omega,by cases w.body.term <;> simp⟩

private theorem reads {g : graph.Graph} (start : budget.Meter.new g ordinary = .ok m) :
    m.reads.val = 0 ∧ m.max_reads.val = min Usize.max ((nodeUnits g + linkUnits g) * 4096 + 65536) := by
  obtain ⟨size,meas,nodes,edges⟩ := Cost.measure g
  rw [budget.Meter.new,meas,bind_ok,budget.Meter.sized] at start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,sum,start⟩ := returned start
  cases Result.ok_injective sum
  obtain ⟨⟨_,_⟩,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨v,scale,start⟩ := returned start
  obtain ⟨_,cap,start⟩ := returned start
  cases Result.ok_injective cap
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  cases Result.ok_injective start
  obtain ⟨_,again,eq⟩ := Cost.scaled (core.num.Usize.saturating_add size.nodes size.edges) 4096#usize
  cases Result.ok_injective (again.symm.trans scale)
  refine ⟨rfl,?_⟩
  simp [Structural.saturated] at eq ⊢
  omega

/-- The source opening retains the host counters but caps work on both platforms. -/
theorem opening_base (start : Started l m s) :
    ∃ base, budget.Meter.new l.program ordinary = .ok base ∧
      m = {base with max_work := m.max_work} ∧
      m.max_work.val = min base.max_work.val (Usize.max / 16) := by
  obtain ⟨z,base,read,sized,_,same,cap⟩ :=
    Configured.opening_budget start.run (by rw [start.fields.clock]; exact start.clear)
  rw [start.fields.clock] at same cap
  rw [start.policy.config] at sized
  exact ⟨base,by rw [budget.Meter.new,read,bind_ok]; exact sized,same,cap⟩

/-- The actual opening has at least 128 times the necessary work
and at least 65536 times the necessary lookups. -/
theorem allowance (entry : Entered t p g l x row c) (start : Started l m s) :
    (m.work.val = 0 ∧ m.storage.val = 0) ∧
    m.max_reads.val = min Usize.max ((nodeUnits l.program + linkUnits l.program) * 4096 + 65536) ∧
    Room m (128 * work p.worksheet) (65536 * lookups p.worksheet) := by
  obtain ⟨_,_,std,init,first⟩ := Cost.standard l.program
  have standard : budget.Policy.standard = .ok ordinary := by
    simp [budget.Policy.standard,budget.MAX_BYTES,ordinary]
  cases Result.ok_injective (std.symm.trans standard)
  obtain ⟨base,created,frame,workCap⟩ := opening_base start
  have equal := Result.ok_injective (init.symm.trans created)
  rw [equal] at first
  obtain ⟨zero,cap⟩ := reads created
  have empty : m.work.val = 0 ∧ m.storage.val = 0 := by rw [frame]; exact first.empty
  have readEq : m.reads = base.reads := by rw [frame]
  have maxEq : m.max_reads = base.max_reads := by rw [frame]
  obtain ⟨few,low,one⟩ := charges entry
  have big : 4294967295 ≤ Usize.max := by scalar_tac
  rw [← maxEq] at cap
  refine ⟨empty,cap,start.clear,?_,?_,?_⟩
  · rw [empty.1,workCap,first.work]; omega
  · rw [readEq,zero,cap]; omega
  · rw [frame]; exact first.scope

end RustM4.Sheet.SourceSheetExposure
