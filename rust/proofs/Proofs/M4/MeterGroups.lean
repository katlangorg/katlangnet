import Proofs.M4.MeterWork

/-! Classifying a completed clause family changes one existing
group. Its publication only appends a declaration to the owner. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open declarations RustM2

theorem group_update {id g back}
    (call : groups.Tree.clauses_mut a id = .ok (g,back)) (z) :
    Spent a (back z) 0 := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice raw.Clauses)
      a.groups.slice id = .ok (a.groups.val[id.val]?,a.groups.slice.set_opt id) := RustM3.update _ _
  simp only [groups.Tree.clauses_mut,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair]
    at call
  cases hit : a.groups.val[id.val]? with
  | none => simp [hit] at call
  | some t =>
    rw [hit] at call
    cases Result.ok_injective call
    change Spent a { a with groups := write a.groups id z } 0
    exact edit_groups (by simp [write_val])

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
    Spent p.tree q.tree 0 ∧ q.stack = p.stack := by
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
      exact ⟨group_update edit _,rfl⟩
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run;exact ⟨Spent.refl _,rfl⟩
    obtain ⟨_,args,run⟩ := returned run
    obtain ⟨tree,stack⟩ := check args
    obtain ⟨after,last⟩ := check run
    rw [after,tree]
    exact ⟨Spent.refl _,last.trans stack⟩

private abbrev Keeps (a : raw.Tree) (s : parser.Stack) (m : Result ParserRoom.Safe.Components) :=
  Returns (fun out => Spent a (ParserRoom.Safe.assembled out).tree 0 ∧ (ParserRoom.Safe.assembled out).stack = s) m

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
    exact ⟨Spent.refl _,rfl⟩
  obtain ⟨k,_,run⟩ := returned run
  obtain ⟨u,finish,run⟩ := returned run
  obtain ⟨t,put,run⟩ := returned run
  obtain ⟨next,add,run⟩ := returned run
  cases Result.ok_injective add
  obtain ⟨mid,stack⟩ := complete_group finish
  obtain ⟨last,same⟩ := ih u.input t u.numbers u.declarations u.stack u.result _ out run
  exact ⟨mid.trans ((declare put).trans last),same.trans stack⟩

theorem complete_groups {scope} (run : groups.Parser.complete_groups p scope = .ok q) :
    Spent p.tree q.tree 0 ∧ q.stack = p.stack := by
  rw [groups.Parser.complete_groups] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_,_,_,_,_⟩,loop,run⟩ := returned run
  cases Result.ok_injective run
  exact close_groups _ _ _ _ _ _ _ _ _ _ _ _ _ _ loop

end RustM4.ParserRoom.Meter
