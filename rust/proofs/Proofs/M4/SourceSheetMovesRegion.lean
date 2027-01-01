import Proofs.M4.SourceSheetMovesPartition

/-! No incoming edge, no blocked predecessor, and no deferred region
when the only equation has no reads. -/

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

variable {gs : Partition} {rs : Regions}

private theorem registration (system : y.equations.val = [rootEquation link]) :
    Regions.register rs y gs 0#usize = (do
      let _ ← Partition.parent gs 0#usize
      .ok rs) := by
  have get : y.equation 0#usize = .ok (rootEquation link) := by
    simp [signature.System.equation,fetch,system]
  have no_reads : ∀ i, Regions.register_loop ⟨alloc.vec.Vec.deref (rootEquation link).reads,0⟩
      rs gs i = .ok rs := by
    intro i
    dsimp only [rootEquation]
    rw [Regions.register_loop,exhausted (Configured.Idle.end_vec signature.Read),bind_ok]
    rfl
  unfold Regions.register
  congr 1
  funext opt
  cases opt
  · rfl
  simp only [get,core.slice.Slice.iter,bind_ok,no_reads]

theorem alone (system : y.equations.val = [rootEquation link])
    (single : ∃ v, gs.groups.val = [v] ∧ v.val = [0#usize])
    (run : Regions.new gs y = .ok rs) : Alone gs rs := by
  obtain ⟨v,eq,keys⟩ := single
  have groups : Rest ⟨alloc.vec.Vec.deref gs.groups,0⟩ [v] := by simp [Rest,eq]
  have row : Rest ⟨alloc.vec.Vec.deref v,0⟩ [0#usize] := by simp [Rest,keys]
  obtain ⟨_,first,tail⟩ := more groups
  obtain ⟨_,sole,last⟩ := more row
  simp only [Regions.new,core.slice.Slice.iter,bind_ok] at run
  obtain ⟨_,parts,run⟩ := returned run
  rw [Regions.new_loop0,first,bind_ok] at parts
  obtain ⟨_,save,parts⟩ := returned parts
  rw [Regions.new_loop0,exhausted tail,bind_ok] at parts
  cases Result.ok_injective parts
  have below := Host.pushedAny save
  rw [Regions.new_loop1,first,bind_ok] at run
  simp only [uncurry_apply_pair,core.slice.Slice.iter,bind_ok] at run
  obtain ⟨_,sub,run⟩ := returned run
  rw [Regions.new_loop1_loop0,sole,bind_ok] at sub
  simp only [uncurry_apply_pair,registration system] at sub
  obtain ⟨_,parent,sub⟩ := returned sub
  obtain ⟨_,_,parent⟩ := returned parent
  cases Result.ok_injective parent
  rw [Regions.new_loop1_loop0,exhausted last,bind_ok] at sub
  cases Result.ok_injective sub
  rw [Regions.new_loop1,exhausted tail,bind_ok] at run
  cases Result.ok_injective run
  refine ⟨⟨v,eq,keys⟩,?_,rfl,rfl⟩
  intro b test
  rw [Regions.blocked,Regions.blocked_loop] at test
  simp [Regions.at,fetch,below] at test
  exact test

def RootReads : Prop :=
  ∀ {o : Opening} (q : Picked o), Answers q.toSettled →
    ∀ (p : Survey q) (t : Turn p) keys x seen charged, Start p t keys x seen charged →
      keys.val = [0#usize] → ∃ link, seen.system.equations.val = [rootEquation link]

theorem isolated (reads : RootReads) : Isolated := by
  intro o q answers p t keys x seen charged entry one
  obtain ⟨link,sys⟩ := reads q answers p t keys x seen charged entry one
  refine ⟨⟨link,sys⟩,fun _ _ _ dom part run => ?_⟩
  exact alone sys (group (by simpa using one) sys dom part) run

end RustM4.Sheet.SourceSheetMoves.Tables
