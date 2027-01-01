import Proofs.M4.SourceSheetMovesCells

/-! No guard links are created for a read-free singleton. The one
local answer travels through both reads of the installed cell. -/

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

private theorem guard_blank {idx : scope.Index Unit} {opt}
    (init : scope.Index.new Unit = .ok idx) (call : scope.Index.get idx 0#usize 0#usize = .ok opt) :
    opt = none := by
  unfold scope.Index.new at init
  obtain ⟨_,_,init⟩ := returned init
  cases Result.ok_injective init
  unfold scope.Index.get at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨o,_,call⟩ := returned call
  cases o <;> simp [fetch] at call <;> exact call.symm

theorem domain {dom} (keys : ks.val = [0#usize])
    (system : y.equations.val = [rootEquation link])
    (run : Domain.of y ks = .ok dom) : dom.links.val = [] ∧ dom.keys.val = [0#usize] := by
  have get : signature.System.equation y 0#usize = .ok (rootEquation link) := by
    simp [signature.System.equation,fetch,system]
  unfold Domain.of at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,init,run⟩ := returned run
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at run
  obtain ⟨⟨_,_,_⟩,start,run⟩ := returned run
  have rest : Rest (⟨⟨ks,0⟩,0#usize⟩ : RustM4.Cursor Key).iter [0#usize] := by simp [Rest,keys]
  obtain ⟨j,step,tail,_⟩ := RustM4.advance rest (by simp; scalar_tac)
  rw [Domain.of_loop0,step,bind_ok] at start
  simp only [uncurry_apply_pair,get,core.slice.Slice.iter,bind_ok] at start
  obtain ⟨_,push,start⟩ := returned start
  obtain ⟨⟨_,_⟩,_,start⟩ := returned start
  dsimp only [rootEquation] at start
  rw [Domain.of_loop0_loop0,exhausted (Configured.Idle.end_vec signature.Read)] at start
  simp only [bind_ok,uncurry_apply_pair] at start
  rw [Domain.of_loop0,RustM4.last tail,bind_ok] at start
  cases Result.ok_injective start
  obtain ⟨it,iter,run⟩ := returned run
  obtain ⟨_,finish,run⟩ := returned run
  cases Result.ok_injective run
  have here : Rest it [0#usize] := by cases Result.ok_injective iter; simp [Rest,keys]
  obtain ⟨_,turn,done⟩ := more here
  rw [Domain.of_loop1,turn,bind_ok] at finish
  obtain ⟨_,read,finish⟩ := returned finish
  cases guard_blank init read
  simp only [core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at finish
  rw [Domain.of_loop1,exhausted done,bind_ok] at finish
  cases Result.ok_injective finish
  exact ⟨rfl,Host.pushedAny push⟩

private theorem record (keys : ks.val = [0#usize]) (answers : SimpleAnswers c) (ok : AtZero r)
    (run : signature.select.Selection.record_local c r ks = .ok (d,r')) : SimpleAnswers d := by
  unfold signature.select.Selection.record_local at run
  obtain ⟨it,iter,run⟩ := returned run
  have rest : Rest it [0#usize] := by cases Result.ok_injective iter; simp [Rest,keys]
  obtain ⟨_,one,tail⟩ := more rest
  rw [signature.select.Selection.record_local_loop,one,bind_ok] at run
  obtain ⟨_,get,run⟩ := returned run
  obtain ⟨⟨_,_⟩,put,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  rw [signature.select.Selection.record_local_loop,exhausted tail,bind_ok] at run
  cases Result.ok_injective run
  obtain ⟨_,rfl,plain⟩ := ok _ get
  exact choose answers (fun _ eq => by cases eq; exact plain) put

theorem classify {result} (keys : ks.val = [0#usize])
    (system : c.system.equations.val = [rootEquation link]) (answers : SimpleAnswers c)
    (run : signature.select.Selection.local c g s r ks m = .ok (result,d,h,r',u)) :
    h = g ∧ (u.failure = none → result = .Selected false ∧ SimpleAnswers d) := by
  unfold signature.select.Selection.local at run
  obtain ⟨dom,get,run⟩ := returned run
  have nil : alloc.vec.Vec.len dom.links = 0#usize :=
    UScalar.eq_of_val_eq (by simp [(domain keys system get).1])
  have small : ¬ (0#usize : Usize) ≥ signature.select.LINKS := by unfold signature.select.LINKS; decide
  simp only [nil,small,key_length keys,↓reduceIte] at run
  obtain ⟨⟨_,_,_⟩,calculate,run⟩ := returned run
  obtain ⟨_,recur,calculate⟩ := returned calculate
  rw [no_recursion keys system recur] at calculate
  obtain ⟨⟨_,_,_⟩,step,calculate⟩ := returned calculate
  cases Result.ok_injective calculate
  obtain ⟨same,ready⟩ := component keys system step
  obtain ⟨it,iter,run⟩ := returned run
  obtain ⟨⟨_,_,_⟩,loop,run⟩ := returned run
  cases Result.ok_injective run
  refine ⟨same,fun good => ?_⟩
  have rest : Rest it [0#usize] := by cases Result.ok_injective iter; simp [Rest,keys]
  obtain ⟨_,one,tail⟩ := more rest
  rw [signature.select.Selection.local_loop,one,bind_ok] at loop
  obtain ⟨_,read,loop⟩ := returned loop
  obtain ⟨_,rfl,_⟩ := ready good _ read
  simp only [core.option.Option.is_none,Option.isNone_some,
    Bool.false_eq_true,↓reduceIte] at loop
  rw [signature.select.Selection.local_loop,exhausted tail,bind_ok] at loop
  obtain ⟨⟨_,_⟩,save,loop⟩ := returned loop
  cases Result.ok_injective loop
  exact ⟨rfl,record keys answers (ready good) save⟩

end RustM4.Sheet.SourceSheetMoves.Tables
