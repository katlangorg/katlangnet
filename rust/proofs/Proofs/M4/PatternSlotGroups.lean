import Proofs.M4.PatternSlotMembers

/-! Publishing a clause transfers its saved parameter list to the
indexed group. Reclassifying the group leaves every slot valid. -/

namespace RustM4.ParserRoom.PatternSlots.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

private theorem update_group {a i c back}
    (edit : groups.Tree.clauses_mut a i = .ok (c,back)) (next : raw.Clauses)
    (valid : Group a.patterns.val.length c → Group a.patterns.val.length next) :
    Keeps a (back next) := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice raw.Clauses)
      a.groups.slice i = .ok (a.groups.val[i.val]?,a.groups.slice.set_opt i) := RustM3.update _ _
  simp only [groups.Tree.clauses_mut,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at edit
  cases hit : a.groups.val[i.val]? with
  | none => simp [hit] at edit
  | some g =>
    rw [hit] at edit
    cases Result.ok_injective edit
    refine ⟨le_rfl,fun old => ⟨old.nested,?_⟩⟩
    exact slot_update (P := Group _) (i := i) (x := next) old.groups
      (valid (old.groups _ (List.mem_of_getElem? hit)))

theorem finish_clause (p : Parser) (pending : groups.Pending)
    (valid : pending.start.parameters.val < p.tree.patterns.val.length) :
    Stays p.tree p.stack (groups.Parser.finish_clause p pending) := by
  intro q run
  rw [groups.Parser.finish_clause] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,u⟩,create,run⟩ := returned run
  have mid : Flow p.tree p.stack u.tree u.stack := output_body p _ _ create
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨clauses,_⟩,edit,run⟩ := returned run
  obtain ⟨marker,_,run⟩ := returned run
  obtain ⟨branches,push,run⟩ := returned run
  have step := update_group edit {clauses with branches,marker} (by
    intro before c hit
    change c ∈ branches.val at hit
    rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
    rcases hit with seen|rfl
    · exact before c seen
    exact valid.trans_le mid.tree.size)
  have saved := mid.trans (step.flow _)
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run;exact saved
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  split at run
  case isFalse =>
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact saved
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run;exact saved
  split at run
  · split at run <;> cases Result.ok_injective run <;> exact saved
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact saved

theorem check_arities (p : Parser) (id ref output) :
    Stays p.tree p.stack (groups.Parser.check_arities p id ref output) := by
  unfold groups.Parser.check_arities
  repeat' slots_step

theorem complete_group (p : Parser) (id) :
    Stays p.tree p.stack (groups.Parser.complete_group p id) := by
  intro q run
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
      exact (update_group edit {c with grouping := .Ordinary} (fun old => old)).flow _
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run;exact Flow.refl _ _
    obtain ⟨_,args,run⟩ := returned run
    have mid := check_arities _ _ _ _ _ args
    exact Flow.trans mid (check_arities _ _ _ _ _ run)

private theorem close_groups (b table place items opens n) : ∀ r t v c s o i,
    Stays t s (groups.Parser.complete_groups_loop r t v c s o b table place items opens n i) := by
  apply groups.Parser.complete_groups_loop.fixpoint_induct b table place items opens n
    (motive := fun loop => ∀ r t v c s o i, Stays t s (loop r t v c s o i))
  · frame_admissible
  intro loop ih r t v c s o i
  dsimp only
  repeat' first | apply ih | apply complete_group | (apply onTree;intro _ hit;exact declare hit) | slots_step

theorem complete_groups (p : Parser) (scope) :
    Stays p.tree p.stack (groups.Parser.complete_groups p scope) := by
  unfold groups.Parser.complete_groups
  repeat' first | apply close_groups | slots_step

end RustM4.ParserRoom.PatternSlots.Pass
