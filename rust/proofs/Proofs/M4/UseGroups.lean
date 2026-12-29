import Proofs.M4.UsePlain

/-! Completing a group may change its classification. The reference
appended to the owner contains a group index and no body. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser

open declarations Access.Root RustM2

variable {p q : Parser}

private theorem check {id ref output}
    (call : groups.Parser.check_arities p id ref output = .ok q) :
    q.tree = p.tree ∧ q.stack = p.stack := by
  rw [groups.Parser.check_arities] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨rfl,rfl⟩

theorem complete_group {id} (run : groups.Parser.complete_group p id = .ok q) :
    Quiet p.tree q.tree ∧ q.stack = p.stack := by
  rw [groups.Parser.complete_group] at run
  obtain ⟨_,_,run⟩ := returned run
  dsimp only at run
  split at run
  case' isTrue =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨⟨c,_⟩,edit,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨classified edit,rfl⟩
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run;exact ⟨Quiet.refl _,rfl⟩
    obtain ⟨_,args,run⟩ := returned run
    obtain ⟨tree,stack⟩ := check args
    obtain ⟨after,last⟩ := check run
    rw [after,tree]
    exact ⟨Quiet.refl _,last.trans stack⟩

private abbrev Keeps (a : raw.Tree) (s : parser.Stack) (m : Result ParserRoom.Safe.Components) :=
  Returns (fun out => Quiet a (ParserRoom.Safe.assembled out).tree ∧ (ParserRoom.Safe.assembled out).stack = s) m

private theorem close_groups (b id place items opens n) : ∀ r a v c s o index,
    Keeps a s (groups.Parser.complete_groups_loop r a v c s o b id place items opens n index) := by
  apply groups.Parser.complete_groups_loop.fixpoint_induct b id place items opens n
    (motive := fun loop => ∀ r a v c s o index, Keeps a s (loop r a v c s o index))
  · frame_admissible
  intro loop ih r a v c s o index out run
  dsimp only at run
  split at run
  case isFalse =>
    cases Result.ok_injective run
    exact ⟨Quiet.refl _,rfl⟩
  obtain ⟨k,_,run⟩ := returned run
  obtain ⟨u,finish,run⟩ := returned run
  obtain ⟨t,put,run⟩ := returned run
  obtain ⟨next,add,run⟩ := returned run
  cases Result.ok_injective add
  obtain ⟨mid,stack⟩ := complete_group finish
  obtain ⟨last,same⟩ := ih u.input t u.numbers u.declarations u.stack u.result _ out run
  exact ⟨mid.trans ((unheaded put rfl).trans last),same.trans stack⟩

theorem complete_groups {scope} (run : groups.Parser.complete_groups p scope = .ok q) :
    Quiet p.tree q.tree ∧ q.stack = p.stack := by
  rw [groups.Parser.complete_groups] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_,_,_,_,_⟩,loop,run⟩ := returned run
  cases Result.ok_injective run
  exact close_groups _ _ _ _ _ _ _ _ _ _ _ _ _ _ loop

end RustM4.ParserRoom.Uses
