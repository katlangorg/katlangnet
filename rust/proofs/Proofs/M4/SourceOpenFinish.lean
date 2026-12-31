import Proofs.M4.SourceOpenWrite

/-! The final target either schedules another target or completes the
copy into the scope. A final check may have reported an error. The
frontier survives in either case, and coverage follows on clean input. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery
open SourceFormJobs parser.declarations

variable {p q : Parser} {xs : List Action} {o : opens.OpenList}

private theorem more_roots (p : Parser) (o : opens.OpenList) (xs : List Action) :
    parked p (.Body (.More o) :: xs) = rows p.tree o.items ++ parked p xs := by
  simp [parked,saved,held,families,Registry.levels,Registry.key,List.append_assoc]

theorem open_step {u : katlang_kernel.parser.Stack} {text : Slice U16}
    (stack : Machine.Pending u xs) (empty : needs xs = false)
    (roots : Roots p (.Body (.More o) :: xs))
    (clean : Journal.Clean (Journal.stamp q.input) → Journal.Clean (Journal.stamp p.input))
    (call : opens.Parser.more_targets {p with stack := u} text o = .ok q)
    (storage : OpenBuffers p o xs) : Active q := by
  obtain ⟨tab,_,n,t,get,put,work⟩ := source_open_transfer call
  change p.result = some n at get
  change q.declarations = p.declarations at tab
  change raw.Tree.put p.tree o.items n = .ok t at put
  have before : jobs p (.Body (.More o) :: xs) =
      .row n :: parked p (.Body (.More o) :: xs) := by
    change p.result.toList.map Job.row ++ _ = _
    rw [get]
    rfl
  unfold Roots at roots
  rw [before] at roots
  have use : Receives p (.Body (.More o) :: xs) o.items :=
    pending_bundle [] xs _ storage.free storage.away rfl storage.idle
  obtain ⟨front,paths⟩ := use n t get put roots.1
  rcases work with ⟨tree,push⟩ | ⟨done,b,scope,visit⟩
  · have same : jobs q (.Body (.Target o) :: xs) =
        parked {p with tree := t} (.Body (.More o) :: xs) := by
      simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.levels,
        Registry.key,tab,tree]
    refine ⟨_,Targets.pushed stack push,?_⟩
    unfold Roots
    rw [same,tree]
    refine ⟨front,fun ok => ?_⟩
    obtain ⟨prior,_,route⟩ := roots.2 (clean ok)
    exact ⟨paths prior,(fun h => by cases h),route⟩
  have edit := added_row put
  have read : p.tree.bodies.val[o.scope.body.val]? = some b := by
    have old := Projection.scope scope
    rw [edit.shape] at old
    exact old
  have same : parked {p with tree := t} (.Body (.More o) :: xs) =
      outstanding p o xs 0#usize t := by
    rw [more_roots,edit.parked_tail storage.idle p]
    simp [outstanding]
  rw [same] at front paths
  have initial : Transferring p q o xs b 0#usize t :=
    ⟨by rw [edit.shape],edit.parked_tail storage.idle p,
     by rw [edit.shape];exact (storage.owner _ read).free,front,
     fun ok => paths (roots.2 (clean ok)).1⟩
  obtain ⟨j,result,last⟩ := visit (Transferring p q o xs b) initial
    (fun _ _ _ _ _ _ => transfer_target storage read)
  have tail : jobs q xs = outstanding p o xs j q.tree := by
    rw [jobs,empty,ite_eq_right (by decide),outstanding,targets_done last,List.nil_append,
      ←result.rest,parked,parked,tab]
  refine ⟨xs,by rw [done]; exact stack,?_⟩
  unfold Roots
  rw [tail]
  refine ⟨result.front,fun ok => ?_⟩
  obtain ⟨_,_,route⟩ := roots.2 (clean ok)
  exact ⟨result.cover ok,route⟩

theorem open_more (o : opens.OpenList)
    (buffers : ∀ (w : Driver.SourceFile) (p : Parser) (s : katlang_kernel.parser.Stack) xs,
      ParserRoom.Reached w p → p.input.stopped = false →
      katlang_kernel.parser.Stack.pop p.stack = .ok (some (.Body (.More o)),s) →
      Machine.Pending s xs → OpenBuffers p o xs) : Preserves (.Body (.More o)) := by
  intro w p s xs q seen live pop stack roots step _
  exact open_step stack (unused seen live pop stack (by intro h; cases h) rfl) roots
    (Journal.dispatch step).clean step (buffers w p s xs seen live pop stack)

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
