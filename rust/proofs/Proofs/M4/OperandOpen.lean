import Proofs.M4.OperandPath
import Proofs.M4.OperandPrimary

/-! A quoted target writes its URL into the fresh argument bundle
before emitting the load call. Other targets queue an expression. -/

namespace RustM4.ParserRoom.Operands.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

private theorem last_receiver (p : Parser) : ∀ i,
    Stays p.tree p.stack p.result (opens.Parser.check_target_loop p i) := by
  apply opens.Parser.check_target_loop.fixpoint_induct p
    (motive := fun loop => ∀ i, Stays p.tree p.stack p.result (loop i))
  · frame_admissible
  intro loop ih i
  dsimp only
  repeat' first | apply ih | frame_step

theorem check_target (p : Parser) (text n) :
    Stays p.tree p.stack p.result (opens.Parser.check_target p text n) := by
  unfold opens.Parser.check_target
  repeat' first | apply last_receiver | apply open_error | frame_step

theorem open_target (p : Parser) (xs) :
    Stays p.tree p.stack p.result (opens.Parser.open_target p xs) := by
  intro q run start
  rw [opens.Parser.open_target] at run
  obtain ⟨mid,first,run⟩ := returned run
  have move : Valid mid := body start mid first
  obtain ⟨quoted,_,run⟩ := returned run
  cases quoted
  · exact expr move (by trivial) run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,literal,run⟩ := returned run
  obtain ⟨⟨_,_⟩,url,run⟩ := returned run
  obtain ⟨⟨_,_⟩,add,run⟩ := returned run
  obtain ⟨_,push,run⟩ := returned run
  obtain ⟨⟨_,_⟩,node,run⟩ := returned run
  obtain ⟨link,slot⟩ := emitted url (fun _ => text literal)
  have fresh := bundle add
  have write := put push (fun _ => slot.later fresh.grows)
  obtain ⟨callee,cell⟩ := emitted node (fun _ => trivial)
  refine yield_node ?_ ?_ q run
  · exact move.move (((link.trans fresh).trans write).trans callee)
  exact cell

theorem begin_open (p : Parser) (scope : ScopeState) :
    Stays p.tree p.stack p.result (opens.Parser.begin_open p scope) := by
  unfold opens.Parser.begin_open
  repeat' frame_step

end RustM4.ParserRoom.Operands.Pass
