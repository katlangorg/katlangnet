import Proofs.M4.AssignmentSchedule
import Proofs.M4.AssignmentPermit

/-! A property or a clause family can be interleaved with assignments.
Only assignment declarations introduce new target references. -/

namespace RustM4.ParserRoom.Targets.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

open declarations

theorem member {a s id x} (other : slot x = []) : Stays a s (raw.Tree.declare a id x) :=
  onTree fun hit => declare hit other

theorem output_body (p : Parser) (rows) :
    Stays p.tree p.stack (declarations.Parser.output_body p rows) := by
  intro out run
  rw [declarations.Parser.output_body] at run
  obtain ⟨single,_,run⟩ := returned run
  cases single
  case' some =>
    obtain ⟨e,_,run⟩ := returned run
    cases k : e.form <;> rw [k] at run
    case Block => cases Result.ok_injective run;exact Flow.refl _ _
  all_goals
    obtain ⟨⟨_,_⟩,make,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨body make,.refl _⟩

theorem property (p : Parser) (text scope spelling pub marker rows) :
    Stays p.tree p.stack (declarations.Parser.property p text scope spelling pub marker rows) := by
  rw [declarations.Parser.property.eq_def]
  repeat' first | apply output_body | (apply member; rfl) | frame_step

private theorem update_group {a id c back}
    (edit : groups.Tree.clauses_mut a id = .ok (c,back)) (next : raw.Clauses) :
    Keeps a (back next) := by
  rw [groups.Tree.clauses_mut] at edit
  obtain ⟨⟨_,_⟩,_,edit⟩ := returned edit
  obtain ⟨⟨o,_⟩,_,edit⟩ := returned edit
  cases o
  · simp at edit
  cases Result.ok_injective edit
  exact Keeps.same rfl rfl

theorem finish_clause (p : Parser) (pending) :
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
  obtain ⟨branches,_,run⟩ := returned run
  have saved := mid.tree.trans (update_group edit {clauses with branches,marker})
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run;exact ⟨saved,mid.stack⟩
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  split at run
  case isFalse =>
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨saved,mid.stack⟩
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run;exact ⟨saved,mid.stack⟩
  split at run
  · split at run <;> cases Result.ok_injective run <;> exact ⟨saved,mid.stack⟩
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨saved,mid.stack⟩

theorem check_arities (p : Parser) (id ref output) :
    Stays p.tree p.stack (groups.Parser.check_arities p id ref output) := by
  unfold groups.Parser.check_arities
  repeat' frame_step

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
      exact ⟨update_group edit {c with grouping := .Ordinary},.refl _⟩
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
  repeat' first | apply ih | apply complete_group | (apply member; rfl) | frame_step

theorem complete_groups (p : Parser) (scope) :
    Stays p.tree p.stack (groups.Parser.complete_groups p scope) := by
  unfold groups.Parser.complete_groups
  repeat' first | apply close_groups | frame_step

end RustM4.ParserRoom.Targets.Pass
