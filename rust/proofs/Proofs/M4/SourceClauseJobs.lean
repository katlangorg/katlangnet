import Proofs.M4.FamilyMutation
import Proofs.M4.SourceDeclJobs

/-! Completing a clause adds one arm to the family chosen by its head.
Each written reference to that family then requests one more body. The
clause can reuse the body of a written block, so the call that supplied
the body stays part of the result. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel SourceImage.Discovery SourceBranches.Expansion

namespace SourceClauseJobs

variable {p q u : parser.Parser}

/-- A lone block supplies its own body. Any other output gets a new one.
Neither case changes the schedule or the last expression. -/
private theorem supplied {rows i}
    (call : parser.declarations.Parser.output_body p rows = .ok (i,u)) :
    u.stack = p.stack ∧ u.result = p.result := by
  rw [parser.declarations.Parser.output_body] at call
  obtain ⟨single,_,call⟩ := returned call
  cases single
  case' some =>
    obtain ⟨e,_,call⟩ := returned call
    cases k : e.form <;> rw [k] at call
    case Block =>
      cases Result.ok_injective call
      exact ⟨rfl,rfl⟩
  all_goals
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨rfl,rfl⟩

/-- The mutation closure writes only group storage. -/
private theorem frame {a : raw.Tree} {g x back}
    (call : parser.declarations.groups.Tree.clauses_mut a g = .ok (x,back)) (y : raw.Clauses) :
    back y = {a with groups := (back y).groups} := by
  rw [parser.declarations.groups.Tree.clauses_mut] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  cases Result.ok_injective call
  rfl

/-- Every successful exit stores the same arm, including a recovered or
duplicate clause and a visibility error. The exits differ only in the
notices and in the records of the family. -/
private theorem stored {pending : parser.declarations.groups.Pending}
    (call : parser.declarations.groups.Parser.finish_clause p pending = .ok q) :
    ∃ (u : parser.Parser) (x : raw.Clauses) (back : raw.Clauses → raw.Tree) (last : raw.Clause)
        (branches : alloc.vec.Vec raw.Clause) (marker : Option source.Span),
      parser.declarations.Parser.output_body p pending.rows = .ok (last.body,u) ∧
      parser.declarations.groups.Tree.clauses_mut u.tree pending.group = .ok (x,back) ∧
      alloc.vec.Vec.push x.branches last = .ok branches ∧
      q.tree = back {x with branches,marker} ∧ q.stack = u.stack ∧ q.result = u.result := by
  rw [parser.declarations.groups.Parser.finish_clause] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,u⟩,create,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨x,back⟩,edit,call⟩ := returned call
  obtain ⟨marker,_,call⟩ := returned call
  obtain ⟨branches,push,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  refine ⟨u,x,back,_,branches,marker,create,edit,push,?_⟩
  split at call
  · cases Result.ok_injective call;exact ⟨rfl,rfl,rfl⟩
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  split at call
  case isFalse =>
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · cases Result.ok_injective call;exact ⟨rfl,rfl,rfl⟩
  split at call
  · split at call <;> cases Result.ok_injective call <;> exact ⟨rfl,rfl,rfl⟩
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨rfl,rfl,rfl⟩

end SourceClauseJobs

open SourceClauseJobs

/-- The new arm is the last of its family, and no other family changes.
Count each reference by itself. A family listed again after other
declarations requests the new body again. Each reference lists it right
after the earlier arms, so the two lists agree only up to order. -/
theorem source_clause_jobs {p q : parser.Parser} {pending : parser.declarations.groups.Pending}
    (call : parser.declarations.groups.Parser.finish_clause p pending = .ok q) :
    ∃ (i : raw.Body) (u : parser.Parser),
      parser.declarations.Parser.output_body p pending.rows = .ok (i,u) ∧
      q.tree = {u.tree with groups := q.tree.groups} ∧ q.stack = p.stack ∧ q.result = p.result ∧
      (∀ j : Nat, j ≠ pending.group.val → q.tree.groups.val[j]? = u.tree.groups.val[j]?) ∧
      (∃ (x y : raw.Clauses) (last : raw.Clause),
        u.tree.groups.val[pending.group.val]? = some x ∧
        q.tree.groups.val[pending.group.val]? = some y ∧
        y.branches.val = x.branches.val ++ [last] ∧ last.body = i) ∧
      ∀ ds : List raw.Declaration,
        (declared q.tree ds).Perm (declared u.tree ds ++ ds.filterMap (fun d => match d with
          | .Clauses j => if j = pending.group then some (Job.body i) else none
          | _ => none)) := by
  obtain ⟨u,x,back,last,branches,marker,create,edit,push,tree,stack,result⟩ := stored call
  obtain ⟨kept,saved⟩ := supplied create
  obtain ⟨old,put⟩ := ParserRoom.Registry.changed edit
  have groups := (put {x with branches,marker}).2
  rw [←tree] at groups
  have new : q.tree.groups.val[pending.group.val]? = some {x with branches,marker} := by
    rw [groups,List.getElem?_set_self (List.getElem?_eq_some_iff.mp old).choose]
  have rest : ∀ j : Nat, j ≠ pending.group.val →
      q.tree.groups.val[j]? = u.tree.groups.val[j]? := by
    intro j ne
    rw [groups,List.getElem?_set_ne ne.symm]
  have grown := Host.pushedAny push
  refine ⟨_,u,create,by rw [tree];exact frame edit _,stack.trans kept,result.trans saved,rest,
    ⟨x,_,last,old,new,grown,rfl⟩,fun ds => ?_⟩
  rw [declared,declared,List.map_flatMap,List.map_flatMap,List.filterMap_eq_flatMap_toList]
  refine .trans (.of_eq (congrArg ds.flatMap (funext fun d => ?_)))
    (List.flatMap_append_perm ..).symm
  cases d with
  | Property | Assignment => rfl
  | Clauses j =>
    by_cases same : j = pending.group
    · subst same
      simp [SourceDeclaredJobs.destinations,old,new,grown]
    have ne : j.val ≠ pending.group.val := fun eq => same (UScalar.eq_of_val_eq eq)
    simp [SourceDeclaredJobs.destinations,rest _ ne,same]

end RustM4.SourceAdmission
