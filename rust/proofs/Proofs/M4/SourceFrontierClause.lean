import Proofs.M4.SourceGroupUpdate
import Proofs.M4.SourceClauseJobs
import Proofs.M4.SourceParserTail

/-! When a clause finishes, transfer its output to exactly one
waiting family. The declaration table names the same groups on
every diagnostic branch. No completed declaration can refer to
the group that just changed. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceFormJobs
open SourceImage.Discovery (Job)

variable {p q : Parser} {c : declarations.groups.Pending}

private theorem tables (run : declarations.groups.Parser.finish_clause p c = .ok q) :
    q.declarations.tables = p.declarations.tables := by
  rw [declarations.groups.Parser.finish_clause] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,create,run⟩ := returned run
  have same := (Registry.output_body create).2.2
  iterate 5 obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  iterate 2 obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,edit,run⟩ := returned run
  have keep := Registry.family_mut edit
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case' isFalse =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    split at run
    case' isFalse => obtain ⟨_,_,run⟩ := returned run
    case' isTrue =>
      iterate 3 obtain ⟨_,_,run⟩ := returned run
      split at run
      case' isFalse =>
        split at run
        all_goals first | split at run | (iterate 2 obtain ⟨_,_,run⟩ := returned run)
  all_goals
    cases Result.ok_injective run
    simp only [keep,same]

theorem finish_waiting {ys : List Action} {text}
    (call : declarations.groups.Parser.finish_clause p c = .ok q)
    (indices : Configured.Absent.Indices p.tree)
    (prior : Registry.Account text p.tree p.declarations.tables.val (.Body (.Clause c) :: ys)) :
    q.stack = p.stack ∧
    (Frontier p.tree (rows p.tree c.rows ++ parked p ys) → Frontier q.tree (parked q ys)) ∧
    (Covers p.tree (rows p.tree c.rows ++ parked p ys) → Covers q.tree (parked q ys)) := by
  let gs := families p.declarations.tables.val ys
  have mem : c.group.val ∈ Registry.active p.declarations.tables.val ys := prior.tasks.1.2
  obtain ⟨i,u,make,frame,stack,_,rest,_,order⟩ := source_clause_jobs call
  have present : c.group.val ∈ gs.map (·.val) := by unfold gs; rwa [family_handles]
  have ok := (Registry.output_body make).1 (prior.skip rfl).written
  have distinct := List.nodup_append.mp ok.distinct
  have once : (gs.map (·.val)).Nodup := by unfold gs; rw [family_handles]; exact distinct.1
  have absent : c.group.val ∉ Registry.published u.tree :=
    fun h => distinct.2.2 _ mem _ h rfl
  have gain : (waiting q.tree gs).Perm (waiting u.tree gs ++ [.body i]) := by
    have count := order (gs.map raw.Declaration.Clauses)
    have add := congrArg (fun ds => waiting u.tree gs ++ ds) (sole_family once present i)
    exact count.trans (.of_eq add)
  obtain ⟨groups,kept,paths⟩ := output_paths (xs := parked p ys) make
  obtain ⟨savedEq,count,carry⟩ := replace_group (xs := .body i :: parked p ys) frame rest absent
  have heldEq : waiting u.tree gs = waiting p.tree gs := by
    have same : SourceDeclaredJobs.destinations u.tree = SourceDeclaredJobs.destinations p.tree := by
      funext d
      cases d <;> simp only [SourceDeclaredJobs.destinations,groups]
    rw [waiting,waiting,declared,declared,same]
  have move : (parked q ys).Perm (.body i :: parked p ys) := by
    rw [parked,tables call,savedEq,kept]
    rw [heldEq] at gain
    exact (gain.append_left _).trans (by rw [←List.append_assoc]; exact List.perm_append_comm)
  exact ⟨stack,fun h => (count (Frontier.output_body h indices make)).permute move.symm,
    fun h => rearrange move.symm (carry (paths h))⟩

theorem clause (c : declarations.groups.Pending) : Preserves (.Body (.Clause c)) := by
  intro w p s xs q seen live pop stack roots step _
  have empty := unused seen live pop stack (by intro h; cases h) rfl
  have account := registry seen pop stack
  obtain ⟨eq,count,paths⟩ :=
    finish_waiting (p := {p with stack := s}) (c := c) step (reached_indices (p := p) seen) account
  have before : jobs p (.Body (.Clause c) :: xs) = rows p.tree c.rows ++ parked p xs := by
    simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.levels,
      Registry.key,List.append_assoc]
  refine ⟨xs,by rw [eq]; exact stack,?_⟩
  unfold Roots at roots ⊢
  rw [before] at roots
  rw [jobs,empty,ite_eq_right (by decide)]
  refine ⟨count roots.1,fun clean => ?_⟩
  obtain ⟨cover,_,route⟩ := roots.2 ((Journal.dispatch step).clean clean)
  exact ⟨paths cover,route⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
