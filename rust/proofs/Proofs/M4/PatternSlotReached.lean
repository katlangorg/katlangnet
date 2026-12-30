import Proofs.M4.ParserSteps
import Proofs.M4.PatternSlotRow
import Proofs.M4.PatternSlotNested
import Proofs.M4.PatternSlotOpenList
import Proofs.M4.PatternSlotExpressions

/-! Every stored nested pattern and every clause, published or
still in a partial group, refers to an allocated pattern vector.
This includes parses that stop with callbacks on the stack. -/

namespace RustM4.ParserRoom.PatternSlots

open Aeneas.Std katlang_kernel RustM3 parser

theorem bodies (p : Parser) (text task) (ok : Saved p.tree.patterns.val.length (.Body task)) :
    Pass.Stays p.tree p.stack (declarations.Parser.parse_body p text task) := by
  rw [declarations.Parser.parse_body.eq_def]
  cases task with
  | Assignment => apply Pass.finish_assignment
  | Scope => apply Pass.row
  | Head => apply Pass.finish_head
  | Target => apply Pass.open_target
  | More => apply Pass.more_targets
  | Property => apply Pass.property
  | Clause => exact Pass.finish_clause _ _ ok

theorem reached {w : Driver.SourceFile} {p : Parser} (path : Reached w p) :
    Valid p.tree ∧ StackOk p.tree.patterns.val.length p.stack := by
  induction path with
  | start =>
    refine ⟨?_,_,w.start.frames,?_⟩
    · rw [w.start.allocated]
      constructor <;> simp [Machine.root,Machine.setup,Machine.rootTree,Machine.output,
        Machine.blank,Machine.extend,Arena.addBody,Arena.vacant,Arena.list,alloc.vec.Vec.new,Arena.fresh]
    intro x mem
    cases List.mem_singleton.mp mem
    exact trivial
  | @next m a s q _ _ pop step ih =>
    obtain ⟨before,safe⟩ := ih.2.pop pop
    let old := {m with stack := s}
    have move : Flow m.tree s q.tree q.stack := by
      cases a with
      | Expr e => exact Pass.expressions old e q step
      | Body d => exact bodies old w.text d safe q step
      | Pattern x => exact Pass.dispatch old w.text x safe q step
      | Exit => cases Result.ok_injective step;exact .refl _ _
    exact ⟨move.tree.valid ih.1,move.frames before⟩

theorem parsed {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
    (read : parser.parse t cap profile = .ok d) : Valid d.tree := by
  by_cases le : t.val.length ≤ 2097152
  · obtain ⟨_,_,_,_,_,_,seen,_,tree⟩ := actual le read
    rw [← tree]
    exact (reached seen).1
  obtain ⟨l,_,get,lex,_,_⟩ := Lex.tokenize t cap
  simp [Lex.Document,le] at lex
  obtain ⟨empty,_,_⟩ := lex
  simp [parser.parse,get,raw.Tree.new,alloc.vec.Vec.is_empty,empty] at read
  subst d
  constructor <;> simp

end RustM4.ParserRoom.PatternSlots
