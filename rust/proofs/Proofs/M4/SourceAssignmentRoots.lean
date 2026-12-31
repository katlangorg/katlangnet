import Proofs.M4.SourceAssignmentFrame
import Proofs.M4.SourcePropertyRoots

/-! Recovering the assignment pattern leaves every old expression
and scope in place. The holder adopts the output rows before the
enclosing body takes over the holder itself. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceFormJobs SourceImage.Discovery
open Configured.Absent (Indices Indexed)

variable {p q : Parser} {xs : List Action} {a : declarations.assignments.Assignment}

private theorem indices_kept (ok : Indices p.tree) (b : raw.Tree) :
    Indices {p.tree with patterns := b.patterns} := by
  refine ⟨ok.rows,?_,ok.width,ok.chain⟩
  intro e mem
  have term := ok.terms e mem
  cases k : e.form <;> rw [k] at term
  case Dot _ _ args _ => cases args <;> exact term
  all_goals exact term

theorem assignment_jobs {text}
    (call : declarations.assignments.Parser.finish_assignment p text a = .ok q)
    (indices : Indices p.tree) (low : a.rows.val < p.tree.bundles.val.length)
    (owner : Job.body a.scope.body ∈ parked p xs)
    (old : Frontier p.tree (rows p.tree a.rows ++ parked p xs)) :
    q.stack = p.stack ∧ Frontier q.tree (parked q xs) ∧
      (Covers p.tree (rows p.tree a.rows ++ parked p xs) → Covers q.tree (parked q xs)) := by
  obtain ⟨stack,_,tables,i,t,_,_,make,write⟩ := source_assignment_frame call
  let u := {p.tree with patterns := q.tree.patterns}
  obtain ⟨front,prior⟩ := quiet (b := u) rfl old
  obtain ⟨groups,kept,paths⟩ := body_paths (xs := parked p xs) make
  obtain ⟨shape,count,cover⟩ := declared_roots write owner
  have final : parked q xs = parked p xs := by
    apply parked_same tables
    · rw [shape]
      exact groups
    rw [shape]
    have same := saved_of_rows (b := {t with bodies := q.tree.bodies})
      (a := t) (fun _ => rfl) rfl xs
    exact same.trans ((kept xs).trans (saved_of_rows (b := u) (a := p.tree) (fun _ => rfl) rfl xs))
  rw [final]
  have next := Frontier.allocate front (indices_kept indices q.tree) low make
  exact ⟨stack,count next,fun h => cover (paths (prior h))⟩

theorem assignment_action (a : declarations.assignments.Assignment)
    (owner : ∀ (w : Driver.SourceFile) (p : Parser) s xs, ParserRoom.Reached w p →
      p.input.stopped = false →
      katlang_kernel.parser.Stack.pop p.stack = .ok (some (.Body (.Assignment a)),s) →
      Machine.Pending s xs → Job.body a.scope.body ∈ parked p xs) :
    Preserves (.Body (.Assignment a)) := by
  intro w p s xs q seen live pop stack roots step _
  have empty := unused seen live pop stack (by intro h; cases h) rfl
  have low : a.rows.val < p.tree.bundles.val.length :=
    (Extent.Start.pop (Extent.reached seen) live pop (by intro h; cases h)).slot
  have before : jobs p (.Body (.Assignment a) :: xs) =
      rows p.tree a.rows ++ parked p xs := by
    simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.levels,
      Registry.key,List.append_assoc]
  unfold Roots at roots
  rw [before] at roots
  obtain ⟨eq,count,paths⟩ := assignment_jobs (p := {p with stack := s}) (text := w.text)
    (a := a) (xs := xs) step (reached_indices (p := p) seen) low (owner w p s xs seen live pop stack) roots.1
  refine ⟨xs,by rw [eq]; exact stack,?_⟩
  unfold Roots
  rw [jobs,empty,ite_eq_right (by decide)]
  refine ⟨count,fun clean => ?_⟩
  obtain ⟨cover,_,route⟩ := roots.2 ((Journal.dispatch step).clean clean)
  exact ⟨paths cover,route⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
