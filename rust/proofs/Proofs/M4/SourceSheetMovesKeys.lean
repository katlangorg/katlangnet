import Proofs.M4.SourceSheetMovesRegistration

/-! Inspect the copied unit, the actual boundary test and the newly
allocated answers. Any equation key in the unit is necessarily zero. -/

namespace RustM4.Sheet.SourceSheetMoves.Tables

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceSealing.Runs
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root
open Configured.Idle (Range singleton recorded)
open signature (Selection)

variable {c d e : Selection} {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
  {m u : budget.Meter} {o : Opening} {q : Picked o} {p : Survey q}

open signature (System Equation Key)
open Configured.SourceFinalSurvey
open Configured.SourceScheduledSettlement (finishes)
open Configured.SourceFinalPlans (empty_selection source_begun)

variable {y z : signature.System} {i : graph.Instance} {ids : List graph.Instance}

open Configured.SourceSelecting (Keys)

theorem one_unit (p : Survey q) (answers : Answers q.toSettled) :
    p.first.system.equations.val.length ≤ 1 ∧
    ∃ set, p.first.system.units.val = [set] ∧ (set.val = [] ∨ set.val = [0#usize]) := by
  obtain ⟨_,_,added,_⟩ := initial_tables p answers
  have count : p.first.system.equations.val.length ≤ 1 := by
    unfold Addition at added
    split at added
    · obtain ⟨_,_,eq⟩ := added; simp [eq]
    simp [added]
  obtain ⟨_,_,_,_,started⟩ := begun p
  have size := started.units.count
  rw [q.toSettled.order.2.1,List.length_nil] at size
  obtain ⟨set,eq⟩ := List.length_eq_one_iff.mp size
  have once := started.units.once
  have own := started.units.owned
  simp only [eq,List.flatMap_cons,List.flatMap_nil,List.append_nil] at once own
  refine ⟨count,set,eq,?_⟩
  have low : ∀ k ∈ set.val, k.val < p.first.system.equations.val.length := by
    intro k hit
    obtain ⟨_,at_⟩ := List.mem_iff_getElem?.mp hit
    obtain ⟨_,_,_,here,_⟩ := paired own at_
    exact (List.getElem?_eq_some_iff.mp here).choose
  have keys : Keys p.first.system set.val := ⟨List.Nodup.of_map _ once,low⟩
  have short := keys.few.trans count
  generalize set.val = xs at short low ⊢
  cases xs with
  | nil => exact .inl rfl
  | cons k ks =>
    have zero := low k List.mem_cons_self
    have same : k = 0#usize := UScalar.eq_of_val_eq (by simp; omega)
    simp only [List.length_cons] at short
    have nil : ks = [] := List.length_eq_zero_iff.mp (by omega)
    exact .inr (by rw [same,nil])

structure Start (p : Survey q) (t : Turn p) (keys : alloc.vec.Vec Key)
    (x : signature.rounds.Reading) (seen : Selection) (charged : budget.Meter) : Prop where
  copies : t.start.system.units.val = [keys]
  few : keys.val = [] ∨ keys.val = [0#usize]
  state : signature.rounds.Reading.new p.first.system = .ok x
  charge : ∃ amount meter,
    budget.scale (core.num.Usize.saturating_sub (alloc.vec.Vec.len p.first.system.equations)
      p.first.system.earlier) 8#usize = .ok amount ∧
    budget.Meter.allocate p.meter amount = .ok (true,meter) ∧
    signature.equations.Selection.survey t.start p.before q.u q.f q.map (alloc.vec.Vec.deref keys)
      meter = .ok (seen,charged)
  start : t.start = {p.first with ranges := singleton (none : Range)}
  turn : ∃ after, signature.select.Selection.unit seen p.before q.u x (alloc.vec.Vec.deref keys)
      charged = .ok (t.result,p.after,after,p.clock)

theorem start (p : Survey q) (answers : Answers q.toSettled) (t : Turn p) :
    ∃ keys x seen charged, Start p t keys x seen charged := by
  obtain ⟨_,early,_⟩ := initial_tables p answers
  obtain ⟨_,set,single,few⟩ := one_unit p answers
  obtain ⟨amount,meter,x,ranges,group,keys,seen,charged,entered,after,scale,pay,state,count,
    first,get,copy,survey,cross,unit⟩ := t.context
  simp [early] at cross
  subst entered
  have same : t.start.system = p.first.system := by rw [first]
  simp [same,single] at get
  cases get
  obtain ⟨_,again,list⟩ := finishes (Configured.SourceSelecting.copy_runs (alloc.vec.Vec.deref set))
  cases Result.ok_injective (again.symm.trans copy)
  have eq := alloc.vec.Vec.ext keys set (by simpa using list)
  subst keys
  refine ⟨_,_,_,_,⟨by rw [same,single],few,state,⟨amount,meter,scale,pay,survey⟩,?_,after,unit⟩⟩
  have before : Before t.start seen := survey_kept _ _ _ _ _ _ _ _ survey
  have fields : Cursor seen t.result := unit_kept _ _ _ _ _ _ _ unit
  have pos := (fields.ranges.trans before.ranges).symm.trans (turn_fields t).1
  rw [first] at pos ⊢
  change ranges = _ at pos
  rw [pos]

end RustM4.Sheet.SourceSheetMoves.Tables
