import Proofs.M4.SourceSheetMovesRound

/-! The installed answer is read back from exactly key zero. Even
an absent slot cannot produce a spurious successful read. -/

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

open signature.rounds (Reading)
open signature.regions (Regions)
open signature.components (Domain Partition)
open Configured.Idle (one)
variable {r r' : Reading} {ks : Slice Key} {link : Bool} {v : signature.Answer}
  {vs : alloc.vec.Vec (Option signature.Answer)} {t : Turn p}

def AtZero (r : Reading) := ∀ opt, Reading.get r 0#usize = .ok opt →
  ∃ x, opt = some x ∧ Plain x

private theorem put_cell (ok : Plain v)
    (run : Reading.set r 0#usize (some v) = .ok r') : AtZero r' := by
  have whereAt := RustM3.update r.cells 0#usize
  simp only [alloc.vec.Vec.deref_mut] at whereAt
  simp only [Reading.set,lift,bind_ok,alloc.vec.Vec.deref_mut,uncurry_apply_pair,whereAt] at run
  cases hit : r.cells.val[(0#usize : Usize).val]? with
  | none =>
    rw [hit] at run
    cases Result.ok_injective run
    intro opt read
    change r.cells.val[0]? = none at hit
    simp [Reading.get,fetch,RustM3.Slots.untouched,hit] at read
  | some _ =>
    rw [hit] at run
    cases Result.ok_injective run
    intro opt read
    change Reading.get {r with cells := RustM3.write r.cells 0#usize (some v)} 0#usize =
      .ok opt at read
    simp only [Reading.get,fetch,deref_val,bind_ok,RustM3.write_val,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose] at read
    exact ⟨_,(Result.ok_injective read).symm,ok⟩

private theorem installed (keys : ks.val = [0#usize]) (eq : vs.val = [some v]) (ok : Plain v)
    (run : Reading.install r ks (alloc.vec.Vec.deref vs) = .ok r') : AtZero r' := by
  simp only [Reading.install,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at run
  have rest : Rest (⟨⟨ks,0⟩,0#usize⟩ : RustM4.Cursor Key).iter [0#usize] := by simp [Rest,keys]
  obtain ⟨j,step,tail,_⟩ := RustM4.advance rest (by simp; scalar_tac)
  rw [Reading.install_loop,step,bind_ok] at run
  simp [fetch,eq] at run
  obtain ⟨_,put,run⟩ := returned run
  rw [Reading.install_loop,RustM4.last tail,bind_ok] at run
  cases Result.ok_injective run
  exact put_cell ok put

theorem component (keys : ks.val = [0#usize]) (system : y.equations.val = [rootEquation link])
    (run : Reading.component r g s y ks false m = .ok (r',h,u)) :
    h = g ∧ (u.failure = none → AtZero r') := by
  unfold Reading.component at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨v1,_,_,_⟩,one,run⟩ := returned run
  obtain ⟨same,answer⟩ := round keys system one
  simp only [uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] at run
  split at run
  · rename_i bad
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨same,fun good => ?_⟩
    obtain ⟨_,eq,_⟩ := answer good
    have length : alloc.vec.Vec.len v1 = Slice.len ks := UScalar.eq_of_val_eq (by simp [eq,keys])
    simp [length] at bad
  obtain ⟨_,put,run⟩ := returned run
  cases Result.ok_injective run
  refine ⟨same,fun good => ?_⟩
  obtain ⟨_,eq,ok⟩ := answer good
  exact installed keys eq ok put

theorem choose {opt} (answers : SimpleAnswers c) (ok : ∀ a, opt = some a → Plain a)
    (run : signature.select.Selection.choose c r 0#usize opt = .ok (d,r')) :
    SimpleAnswers d := by
  unfold signature.select.Selection.choose at run
  obtain ⟨_,_,run⟩ := returned run
  have whereAt := RustM3.update c.answers 0#usize
  simp only [alloc.vec.Vec.deref_mut] at whereAt
  simp only [lift,bind_ok,alloc.vec.Vec.deref_mut,uncurry_apply_pair,whereAt] at run
  split at run
  · cases Result.ok_injective run
    intro a mem
    apply answers
    simpa [RustM3.Slots.untouched] using mem
  cases Result.ok_injective run
  intro a mem
  change some a ∈ (RustM3.write c.answers 0#usize opt).val at mem
  rw [RustM3.write_val] at mem
  rcases List.mem_or_eq_of_mem_set mem with prev|eq
  · exact answers _ prev
  exact ok _ eq.symm

end RustM4.Sheet.SourceSheetMoves.Tables
