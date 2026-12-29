import Proofs.M4.FamilyRules

/-! Following, correcting and rebuilding a path in an open target
can emit expressions and keeps the table order intact. -/

namespace RustM4.ParserRoom.Registry.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

theorem open_error (p : Parser) (reason n) :
    Stays p.tree p.declarations.tables.val p.stack (opens.Parser.open_error p reason n) := by
  unfold opens.Parser.open_error
  repeat' family_step

theorem ungrace (p : Parser) (n) :
    Stays p.tree p.declarations.tables.val p.stack (opens.Parser.ungrace p n) := by
  unfold opens.Parser.ungrace
  repeat' first | apply open_error | family_step

private theorem to_root : ∀ (p : Parser) path n,
    Stays p.tree p.declarations.tables.val p.stack (opens.Parser.normalize_open_loop0 p path n) := by
  apply opens.Parser.normalize_open_loop0.fixpoint_induct
    (motive := fun loop => ∀ (p : Parser) path n, Stays p.tree p.declarations.tables.val p.stack (loop p path n))
  · frame_admissible
  intro loop ih p path n
  dsimp only
  repeat' first | apply ih | apply open_error | family_step

private theorem from_root (path) : ∀ (p : Parser) n i,
    Stays p.tree p.declarations.tables.val p.stack (opens.Parser.normalize_open_loop1 p path n i) := by
  apply opens.Parser.normalize_open_loop1.fixpoint_induct path
    (motive := fun loop => ∀ (p : Parser) n i, Stays p.tree p.declarations.tables.val p.stack (loop p n i))
  · frame_admissible
  intro loop ih p n i
  dsimp only
  repeat' first | apply ih | apply ungrace | family_step

theorem normalize_open (p : Parser) (n) :
    Stays p.tree p.declarations.tables.val p.stack (opens.Parser.normalize_open p n) := by
  unfold opens.Parser.normalize_open
  repeat' first | apply to_root | apply ungrace | apply from_root | family_step

private theorem last_receiver (p : Parser) : ∀ i,
    Stays p.tree p.declarations.tables.val p.stack (opens.Parser.check_target_loop p i) := by
  apply opens.Parser.check_target_loop.fixpoint_induct p
    (motive := fun loop => ∀ i, Stays p.tree p.declarations.tables.val p.stack (loop i))
  · frame_admissible
  intro loop ih i
  dsimp only
  repeat' first | apply ih | family_step

theorem check_target (p : Parser) (text n) :
    Stays p.tree p.declarations.tables.val p.stack (opens.Parser.check_target p text n) := by
  unfold opens.Parser.check_target
  repeat' first | apply last_receiver | apply open_error | family_step

theorem open_target (p : Parser) (xs) :
    Stays p.tree p.declarations.tables.val p.stack (opens.Parser.open_target p xs) := by
  unfold opens.Parser.open_target
  repeat' family_step

theorem reissue {t : Units} {p q : Parser} {a b : ScopeState}
    (due : Due t p (.Body (.Scope a))) (same : b.table = a.table)
    (call : Parser.body p (.Scope b) = .ok q) :
    ∃ xs, Machine.Pending q.stack xs ∧ Checked t q xs ∧ b.table.val ∈ levels xs := by
  obtain ⟨xs,prior,h⟩ := due
  rw [Parser.body] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨_,Targets.pushed prior push,⟨h.slots,⟨?_,h.tasks.2⟩,?_⟩,.head _⟩
  · simp only [Next,same]
    exact h.tasks.1
  simp only [levels,active,List.flatMap_cons,key,same]
  exact h.written

theorem begin_open {p q : Parser} {t : Units} {scope : ScopeState}
    (due : Due t p (.Body (.Scope scope)))
    (run : opens.Parser.begin_open p scope = .ok q) : At t q := by
  rw [opens.Parser.begin_open] at run
  obtain ⟨p1,move,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨p2,late,run⟩ := returned run
  have one : Due t p1 (.Body (.Scope scope)) := by
    split at move
    · obtain ⟨_,_,move⟩ := returned move
      cases Result.ok_injective move;exact due
    cases Result.ok_injective move;exact due
  have two : Due t p2 (.Body (.Scope scope)) := by
    split at late
    · obtain ⟨_,_,late⟩ := returned late
      cases Result.ok_injective late;exact one
    cases Result.ok_injective late;exact one
  obtain ⟨p3,push,run⟩ := returned run
  obtain ⟨_,prior,ledger,_⟩ := reissue two (by rfl) push
  have first : At t p3 := ⟨_,prior,ledger⟩
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨same,_,run⟩ := returned run
  cases same
  case' true =>
    obtain ⟨more,_,run⟩ := returned run
    cases more
    case true =>
      obtain ⟨⟨_,_⟩,make,run⟩ := returned run
      exact plan _ _ (by rfl) (by intros; trivial) q run (first.keep (bundle make))
  all_goals
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨inside,_,run⟩ := returned run
    cases inside
    · cases Result.ok_injective run;exact first
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run;exact first

end RustM4.ParserRoom.Registry.Pass
