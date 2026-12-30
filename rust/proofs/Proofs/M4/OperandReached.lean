import Proofs.M4.OperandRow
import Proofs.M4.OperandExpressions
import Proofs.M4.OperandNested
import Proofs.M4.OperandOpenList

/-! All operands referenced in a returned document are allocated,
including partial documents with unfinished actions at a diagnostic
limit and the empty document returned above the source limit. -/

namespace RustM4.ParserRoom.Operands

open Aeneas.Std katlang_kernel RustM3 parser

theorem bodies (p : Parser) (text task) :
    Pass.Stays p.tree p.stack p.result (declarations.Parser.parse_body p text task) := by
  rw [declarations.Parser.parse_body.eq_def]
  cases task with
  | Assignment => apply Pass.finish_assignment
  | Scope => apply Pass.row
  | Head => apply Pass.finish_head
  | Target => apply Pass.open_target
  | More => apply Pass.more_targets
  | Property => apply Pass.property
  | Clause => apply Pass.finish_clause

theorem reached {w : Driver.SourceFile} {p : Parser} (path : Reached w p) : Valid p := by
  induction path with
  | start =>
    refine ⟨?_,?_,_,w.start.frames,?_⟩
    · rw [w.start.allocated]
      constructor <;> simp [Machine.root,Machine.setup,Machine.rootTree,Machine.output,
        Machine.blank,Machine.extend,Arena.addBody,Arena.vacant,Arena.list,alloc.vec.Vec.new,Arena.fresh]
    · rw [w.start.allocated]
      simp [Machine.root,Machine.setup]
    intro x mem
    cases List.mem_singleton.mp mem
    exact trivial
  | @next m a s q _ _ pop step ih =>
    obtain ⟨before,safe⟩ := ih.pop pop
    let old := {m with stack := s}
    cases a with
    | Expr e => exact expressions (p := old) before safe step
    | Body d => exact bodies old w.text d q step before
    | Pattern x => exact Pass.patterns old w.text x q step before
    | Exit => cases Result.ok_injective step;exact before

theorem parsed {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
    (read : parser.parse t cap profile = .ok d) : Safe d.tree := by
  by_cases le : t.val.length ≤ 2097152
  · obtain ⟨_,_,_,_,_,_,seen,_,tree⟩ := actual le read
    rw [← tree]
    exact (reached seen).tree
  obtain ⟨l,_,get,lex,_,_⟩ := Lex.tokenize t cap
  simp [Lex.Document,le] at lex
  obtain ⟨empty,_,_⟩ := lex
  simp [parser.parse,get,raw.Tree.new,alloc.vec.Vec.is_empty,empty] at read
  subst d
  constructor <;> simp

end RustM4.ParserRoom.Operands
