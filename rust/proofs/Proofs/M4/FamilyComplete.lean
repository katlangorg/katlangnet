import Proofs.M4.FamilyMutation

/-! A group is published only after the parser has read a first
clause or counted exactly one clause. Error reporting and both arity
passes leave the selected group and the work stack intact. -/

namespace RustM4.ParserRoom.Registry

open Aeneas.Std katlang_kernel RustM3 parser
open parser.declarations (Table Declarations ScopeState)

open declarations Access.Root RustM2

variable {t : Units} {p q : Parser} {a : raw.Tree} {ids : List Nat} {j : raw.Group}
  {g : raw.Clauses}

theorem clauses (read : groups.Tree.clauses a j = .ok g) :
    a.groups.val[j.val]? = some g := by
  simp only [groups.Tree.clauses,fetch,deref_val,bind_ok] at read
  cases hit : a.groups.val[j.val]? with
  | none => simp [hit] at read
  | some x =>
    rw [hit] at read
    cases Result.ok_injective read
    rfl

theorem Contents.conditional {c} (ok : Contents t a (j.val :: ids))
    (read : groups.Tree.branch a j 0#usize = .ok c) :
    Contents t a ids ∧ Complete t a.groups.val j.val ∧ j.val ∉ ids ++ published a := by
  obtain ⟨⟨g,hit,words,mode⟩,free,rest⟩ := ok.take
  refine ⟨rest,?_,free⟩
  rw [groups.Tree.branch] at read
  obtain ⟨_,get,read⟩ := returned read
  cases Option.some.inj (hit.symm.trans (clauses get))
  cases eq : g.branches.val with
  | nil => simp [fetch,eq] at read
  | cons h tail => exact ⟨_,_,_,hit,words,eq,by simp [mode]⟩

private theorem check {id ref output}
    (call : groups.Parser.check_arities p id ref output = .ok q) :
    q.tree = p.tree ∧ q.stack = p.stack ∧ q.declarations = p.declarations := by
  rw [groups.Parser.check_arities] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨rfl,rfl,rfl⟩

theorem complete_group (ok : Contents t p.tree (j.val :: ids))
    (run : groups.Parser.complete_group p j = .ok q) :
    q.stack = p.stack ∧ q.declarations = p.declarations ∧ Contents t q.tree ids ∧
    Complete t q.tree.groups.val j.val ∧ j.val ∉ ids ++ published q.tree := by
  rw [groups.Parser.complete_group] at run
  obtain ⟨g,get,run⟩ := returned run
  dsimp only at run
  split at run
  case' isTrue single =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨⟨_,_⟩,edit,run⟩ := returned run
      cases Result.ok_injective run
      cases Option.some.inj ((clauses get).symm.trans (changed edit).1)
      have count := congrArg UScalar.val single
      exact ⟨rfl,rfl,ok.ordinary edit (by simpa using count)⟩
  all_goals
    obtain ⟨_,first,run⟩ := returned run
    have facts := ok.conditional first
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run;exact ⟨rfl,rfl,facts⟩
    obtain ⟨_,args,run⟩ := returned run
    obtain ⟨tree,stack,tables⟩ := check args
    obtain ⟨tree',stack',tables'⟩ := check run
    rw [tree',tree]
    exact ⟨stack'.trans stack,tables'.trans tables,facts⟩

end RustM4.ParserRoom.Registry
