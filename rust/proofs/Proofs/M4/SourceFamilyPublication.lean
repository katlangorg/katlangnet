import Proofs.M4.SourceFamilyDrain
import Proofs.M4.SourceFamilyHold
import Proofs.M4.SourceFrontierClause

/-! Closing a scope transfers its remaining families, in table order,
to the owning body. Reorder the accounting roots only, leaving the
sequence of production writes intact. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceDeclaredJobs SourceImage.Discovery

variable {p q : Parser} {s : declarations.ScopeState} {xs : List Action}

theorem family_jobs (call : declarations.groups.Parser.complete_groups p s = .ok q)
    (owner : Job.body s.body ∈ parked p xs) :
    q.stack = p.stack ∧
    (Frontier p.tree (jobs p (.Body (.Scope s) :: xs)) → Frontier q.tree (parked q xs)) ∧
    (Covers p.tree (jobs p (.Body (.Scope s) :: xs)) → Covers q.tree (parked q xs)) := by
  let gs := (p.declarations.tables.val[s.table.val]?.map (·.order.val)).getD []
  obtain ⟨tab,stack,_,result⟩ := source_family_drain call
    (Drain p.tree gs (parked p xs)) (Drain.start ..)
    (fun _ _ _ _ _ old => Drain.step owner old)
  have finish : parked q xs = parked p xs := by
    rw [parked,parked,tab,result.held,waiting,waiting,declared,declared,result.groups]
  have move : (jobs p (.Body (.Scope s) :: xs)).Perm
      (waiting p.tree gs ++ parked p xs) := by
    have split : families p.declarations.tables.val (.Body (.Scope s) :: xs) =
        gs ++ families p.declarations.tables.val xs := by
      simp [families,Registry.levels,Registry.key,gs]
    have append (a b) : waiting p.tree (a ++ b) = waiting p.tree a ++ waiting p.tree b := by
      simp only [waiting,declared,List.map_append,List.flatMap_append]
    have save : saved p.tree (.Body (.Scope s) :: xs) = saved p.tree xs := rfl
    change (parked p (.Body (.Scope s) :: xs)).Perm _
    rw [parked,parked,save,split,append,←List.append_assoc,←List.append_assoc]
    exact List.perm_append_comm.append_right _
  rw [finish]
  exact ⟨stack,fun h => result.count (h.permute move),fun h => result.paths (rearrange move h)⟩

theorem finish_scope {w : Driver.SourceFile} {u : katlang_kernel.parser.Stack}
    (seen : ParserRoom.Reached w p) (live : p.input.stopped = false)
    (pop : katlang_kernel.parser.Stack.pop p.stack = .ok (some (.Body (.Scope s)),u))
    (pending : Machine.Pending u xs) (root : Roots p (.Body (.Scope s) :: xs))
    (owner : Job.body s.body ∈ parked p xs)
    (step : Machine.dispatch w.text {p with stack := u} (.Body (.Scope s)) = .ok q)
    (call : declarations.groups.Parser.complete_groups {p with stack := u} s = .ok q) :
    Active q := by
  have empty := unused seen live pop pending (by intro h; cases h) rfl
  obtain ⟨eq,count,paths⟩ := family_jobs (xs := xs) call owner
  refine ⟨xs,by rw [eq]; exact pending,?_⟩
  unfold Roots
  rw [jobs,empty,ite_eq_right (by decide)]
  refine ⟨count root.1,fun clean => ?_⟩
  obtain ⟨cover,_,route⟩ := root.2 ((Journal.dispatch step).clean clean)
  exact ⟨paths cover,route⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
