import Proofs.M4.SourceSheetMovesKeys

/-! A singleton component whose equation has no demands. The step
neither allocates a pattern list nor enters recursive classification.
The allocation check may still stop the meter. -/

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

def Plain (a : signature.Answer) := a.lifted = false ∧ a.violation = none ∧ a.patterns = 0#usize

def SimpleAnswers (c : Selection) := ∀ a, some a ∈ c.answers.val → Plain a

theorem plain {a} (get : signature.shapes.answer g 0#usize = .ok a) : Plain a := by
  unfold signature.shapes.answer at get
  obtain ⟨_,_,get⟩ := returned get
  cases Result.ok_injective get
  exact ⟨rfl,rfl,rfl⟩

theorem key_length (keys : ks.val = [0#usize]) : Slice.len ks = 1#usize :=
  UScalar.eq_of_val_eq (by simp [keys])

theorem no_recursion {cs b} (keys : ks.val = [0#usize])
    (system : y.equations.val = [rootEquation link])
    (run : signature.rounds.has_internal y ks cs = .ok b) : b = false := by
  simp [signature.rounds.has_internal,key_length keys,keys,fetch,signature.System.equation,
    system,signature.rounds.recursive_read] at run
  obtain ⟨it,iter,run⟩ := returned run
  have empty : Rest it [] := by cases Result.ok_injective iter; simp [Rest,rootEquation]
  rw [signature.rounds.recursive_read_loop,exhausted empty,bind_ok] at run
  exact (Result.ok_injective run).symm

private theorem equation {a}
    (system : y.equations.val = [rootEquation link])
    (run : Reading.equation r g s y 0#usize m = .ok (a,h,u)) :
    h = g ∧ (u.failure = none → ∃ x, a = some x ∧ Plain x) := by
  have get : signature.System.equation y 0#usize = .ok (rootEquation link) := by
    simp [signature.System.equation,fetch,system]
  rw [Reading.equation,get,bind_ok] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨b,_⟩,pay,run⟩ := returned run
  cases b
  · cases Result.ok_injective run
    refine ⟨rfl,fun good => ?_⟩
    rw [budget.Meter.spend] at pay
    obtain ⟨_,_,pay⟩ := returned pay
    obtain ⟨_,_,pay⟩ := returned pay
    have same := Result.ok_injective pay
    simp at same
    grind
  obtain ⟨⟨opt,clock⟩,demand,run⟩ := returned run
  rw [Reading.demands] at demand
  obtain ⟨_,_,demand⟩ := returned demand
  obtain ⟨it,iter,demand⟩ := returned demand
  have empty : Rest it [] := by
    cases Result.ok_injective iter
    simp [Rest,rootEquation]
  rw [Reading.demands_loop,exhausted empty,bind_ok] at demand
  cases Result.ok_injective demand
  obtain ⟨⟨a1,g1⟩,compose,run⟩ := returned run
  simp only [signature.shapes.compose,rootEquation,core.slice.Slice.is_empty,
    bind_ok] at compose
  obtain ⟨v,read,compose⟩ := returned compose
  cases Result.ok_injective compose
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨paid,_⟩,cost,run⟩ := returned run
  cases paid
  · cases Result.ok_injective run
    exact ⟨rfl,fun good => (allocated cost good).elim⟩
  cases Result.ok_injective run
  exact ⟨rfl,fun _ => ⟨_,rfl,plain read⟩⟩

theorem round (keys : ks.val = [0#usize]) (system : y.equations.val = [rootEquation link])
    (run : Reading.step r g s y ks m = .ok (vs,r',h,u)) :
    h = g ∧ (u.failure = none → ∃ x, vs.val = [some x] ∧ Plain x) := by
  unfold Reading.step at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨it,iter,run⟩ := returned run
  obtain ⟨⟨_,_,_⟩,step,run⟩ := returned run
  cases Result.ok_injective run
  have rest : Rest it [0#usize] := by cases Result.ok_injective iter; simp [Rest,keys]
  obtain ⟨_,one,tail⟩ := more rest
  rw [Reading.step_loop,one,bind_ok] at step
  simp only [uncurry_apply_pair] at step
  obtain ⟨⟨opt,_,_⟩,compute,step⟩ := returned step
  obtain ⟨rfl',plain⟩ := equation system compute
  simp only [uncurry_apply_pair] at step
  split at step
  · rename_i miss
    cases Result.ok_injective step
    refine ⟨rfl',fun good => ?_⟩
    obtain ⟨_,eq,_⟩ := plain good
    simp [eq] at miss
  obtain ⟨_,push,step⟩ := returned step
  rw [Reading.step_loop,exhausted tail,bind_ok] at step
  cases Result.ok_injective step
  refine ⟨rfl',fun good => ?_⟩
  obtain ⟨x,eq,ok⟩ := plain good
  exact ⟨x,by rw [Host.pushedAny push,eq]; rfl,ok⟩

end RustM4.Sheet.SourceSheetMoves.Tables
