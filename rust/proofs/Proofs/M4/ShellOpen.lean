import Proofs.M4.ShellPrimary

/-! Following, correcting and rebuilding a path in an open target
can emit expressions, but leaves existing body addresses intact. -/

namespace RustM4.ParserRoom.Shells.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

theorem open_error (p : Parser) (reason n) :
    Stays p.tree p.stack (opens.Parser.open_error p reason n) := by
  unfold opens.Parser.open_error
  repeat' shell_step

theorem ungrace (p : Parser) (n) :
    Stays p.tree p.stack (opens.Parser.ungrace p n) := by
  unfold opens.Parser.ungrace
  repeat' first | apply open_error | shell_step

private theorem to_root : ∀ (p : Parser) path n,
    Stays p.tree p.stack (opens.Parser.normalize_open_loop0 p path n) := by
  apply opens.Parser.normalize_open_loop0.fixpoint_induct
    (motive := fun loop => ∀ (p : Parser) path n, Stays p.tree p.stack (loop p path n))
  · frame_admissible
  intro loop ih p path n
  dsimp only
  repeat' first | apply ih | apply open_error | shell_step

private theorem from_root (path) : ∀ (p : Parser) n i,
    Stays p.tree p.stack (opens.Parser.normalize_open_loop1 p path n i) := by
  apply opens.Parser.normalize_open_loop1.fixpoint_induct path
    (motive := fun loop => ∀ (p : Parser) n i, Stays p.tree p.stack (loop p n i))
  · frame_admissible
  intro loop ih p n i
  dsimp only
  repeat' first | apply ih | apply ungrace | shell_step

theorem normalize_open (p : Parser) (n) :
    Stays p.tree p.stack (opens.Parser.normalize_open p n) := by
  unfold opens.Parser.normalize_open
  repeat' first | apply to_root | apply ungrace | apply from_root | shell_step

private theorem last_receiver (p : Parser) : ∀ i,
    Stays p.tree p.stack (opens.Parser.check_target_loop p i) := by
  apply opens.Parser.check_target_loop.fixpoint_induct p
    (motive := fun loop => ∀ i, Stays p.tree p.stack (loop i))
  · frame_admissible
  intro loop ih i
  dsimp only
  repeat' first | apply ih | shell_step

theorem check_target (p : Parser) (text n) :
    Stays p.tree p.stack (opens.Parser.check_target p text n) := by
  unfold opens.Parser.check_target
  repeat' first | apply last_receiver | apply open_error | shell_step

theorem open_target (p : Parser) (xs) :
    Stays p.tree p.stack (opens.Parser.open_target p xs) := by
  intro q run
  rw [opens.Parser.open_target] at run
  obtain ⟨mid,first,run⟩ := returned run
  have move : Moves p.tree p.stack mid.tree mid.stack := plan p _ (by trivial) _ first
  obtain ⟨quoted,_,run⟩ := returned run
  cases quoted
  · exact move.trans (expr mid _ (by trivial) _ run)
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,text,run⟩ := returned run
  obtain ⟨⟨_,_⟩,url,run⟩ := returned run
  obtain ⟨⟨_,_⟩,add,run⟩ := returned run
  obtain ⟨_,push,run⟩ := returned run
  obtain ⟨⟨_,_⟩,node,run⟩ := returned run
  have link := emit url (fun _ i eq => (literal text i eq).elim)
  have last := emit node (fun _ _ h => nomatch h)
  have write := ((link.trans (bundle add)).trans (put push)).trans last
  have final := plain_at run (fun _ h => nomatch h)
  exact move.trans ((write.moves _).trans final)

theorem begin_open (p : Parser) (scope : ScopeState) (clear : Free p.tree scope.body.val) :
    Stays p.tree p.stack (opens.Parser.begin_open p scope) := by
  intro q run start
  rw [opens.Parser.begin_open] at run
  obtain ⟨p1,move,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨p2,late,run⟩ := returned run
  have one : Moves p.tree p.stack p1.tree p1.stack := by
    split at move
    · obtain ⟨_,_,move⟩ := returned move
      cases Result.ok_injective move;exact Moves.refl _ _
    cases Result.ok_injective move;exact Moves.refl _ _
  have two : Moves p1.tree p1.stack p2.tree p2.stack := by
    split at late
    · obtain ⟨_,_,late⟩ := returned late
      cases Result.ok_injective late;exact Moves.refl _ _
    cases Result.ok_injective late;exact Moves.refl _ _
  obtain ⟨p3,push,run⟩ := returned run
  have valid := (one.trans two).old start clear
  have next := plan p2 (.Scope {scope with «open» := true}) valid _ push
  have first := (one.trans two).trans next
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨same,_,run⟩ := returned run
  cases same
  case' true =>
    obtain ⟨more,_,run⟩ := returned run
    cases more
    case true =>
      obtain ⟨⟨_,_⟩,make,run⟩ := returned run
      have last := plan _ _ (by trivial) q run
      exact first.trans (((bundle make).moves _).trans last) start
  all_goals
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨inside,_,run⟩ := returned run
    cases inside
    · cases Result.ok_injective run;exact first start
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run;exact first start

end RustM4.ParserRoom.Shells.Pass
