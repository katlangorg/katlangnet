import Proofs.M4.PatternSlotMembers

/-! Publishing a clause transfers its saved parameter list to the
indexed group. Reclassifying the group leaves every slot valid. -/

namespace RustM4.ParserRoom.PatternSlots.Claims.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations
open Ownership (change_total total)

private theorem update_group {a i c back} (key : Key)
    (edit : groups.Tree.clauses_mut a i = .ok (c,back)) (next : raw.Clauses)
    (valid : Group a.patterns.val.length c → Group a.patterns.val.length next)
    (bound : ∀ k, heads k next ≤ heads k c + fee k key) :
    Update a (back next) key := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice raw.Clauses)
      a.groups.slice i = .ok (a.groups.val[i.val]?,a.groups.slice.set_opt i) := RustM3.update _ _
  simp only [groups.Tree.clauses_mut,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at edit
  cases hit : a.groups.val[i.val]? with
  | none => simp [hit] at edit
  | some g =>
    rw [hit] at edit
    cases Result.ok_injective edit
    refine ⟨⟨le_rfl,fun old => ⟨old.nested,?_⟩⟩,?_⟩
    · exact slot_update (P := Group _) (i := i) (x := next) old.groups
        (valid (old.groups _ (List.mem_of_getElem? hit)))
    change Free a {a with groups := RustM3.write a.groups i next} key
    constructor
    intro k
    have delta := change_total (heads k) hit next
    have limit := bound k
    simp only [spent,slots,write_val]
    omega

theorem finish_clause (p : Parser) (pending : groups.Pending)
    (valid : pending.start.parameters.val < p.tree.patterns.val.length) :
    Spending p.tree p.stack (some pending.start.parameters) (groups.Parser.finish_clause p pending) := by
  intro q run
  rw [groups.Parser.finish_clause] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,u⟩,create,run⟩ := returned run
  have mid : Funded p.tree p.stack u.tree u.stack := output_body p _ _ create
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨clauses,_⟩,edit,run⟩ := returned run
  obtain ⟨marker,_,run⟩ := returned run
  obtain ⟨branches,push,run⟩ := returned run
  have step := update_group (some pending.start.parameters) edit {clauses with branches,marker} (by
    intro before c hit
    change c ∈ branches.val at hit
    rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
    rcases hit with seen|rfl
    · exact before c seen
    exact valid.trans_le mid.tree.size) (by
      intro k
      simp [heads,total,Host.pushedAny push])
  have saved := mid.thenUse (step.flow _)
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
    Balanced p.tree p.stack (groups.Parser.check_arities p id ref output) := by
  unfold groups.Parser.check_arities
  repeat' budget_step

theorem complete_group (p : Parser) (id) :
    Balanced p.tree p.stack (groups.Parser.complete_group p id) := by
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
      exact (update_group none edit {c with grouping := .Ordinary} (fun old => old)
        (by intro k; simp [heads,fee])).flow _
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run;exact Stage.refl _ _
    obtain ⟨_,args,run⟩ := returned run
    have mid := check_arities _ _ _ _ _ args
    exact Stage.trans mid (check_arities _ _ _ _ _ run)

private theorem close_groups (b table place items opens n) : ∀ r t v c s o i,
    Balanced t s (groups.Parser.complete_groups_loop r t v c s o b table place items opens n i) := by
  apply groups.Parser.complete_groups_loop.fixpoint_induct b table place items opens n
    (motive := fun loop => ∀ r t v c s o i, Balanced t s (loop r t v c s o i))
  · frame_admissible
  intro loop ih r t v c s o i
  dsimp only
  repeat' first | apply ih | apply complete_group | (apply onTree;intro _ hit;exact declare hit) | budget_step

theorem complete_groups (p : Parser) (scope) :
    Balanced p.tree p.stack (groups.Parser.complete_groups p scope) := by
  unfold groups.Parser.complete_groups
  repeat' first | apply close_groups | budget_step

end RustM4.ParserRoom.PatternSlots.Claims.Pass

namespace RustM4.ParserRoom.PatternSlots.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open declarations

theorem finish_clause (p : Parser) (pending : groups.Pending)
    (valid : pending.start.parameters.val < p.tree.patterns.val.length) :
    Stays p.tree p.stack (groups.Parser.finish_clause p pending) :=
  fun q get => (Claims.Pass.finish_clause p pending valid q get).toFlow

theorem check_arities (p : Parser) (id ref output) :
    Stays p.tree p.stack (groups.Parser.check_arities p id ref output) :=
  fun q get => (Claims.Pass.check_arities p id ref output q get).toFlow

theorem complete_group (p : Parser) (id) :
    Stays p.tree p.stack (groups.Parser.complete_group p id) :=
  fun q get => (Claims.Pass.complete_group p id q get).toFlow

theorem complete_groups (p : Parser) (scope) :
    Stays p.tree p.stack (groups.Parser.complete_groups p scope) :=
  fun q get => (Claims.Pass.complete_groups p scope q get).toFlow

end RustM4.ParserRoom.PatternSlots.Pass
