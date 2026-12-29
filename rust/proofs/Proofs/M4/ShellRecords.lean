import Proofs.M4.ShellBody
import Proofs.M4.ShellExpressions
import Proofs.M4.ShellNested

/-! Address separation in a returned document, including a terminal
stop with unfinished work still on the parser stack. -/

namespace RustM4.ParserRoom.Shells

open Aeneas.Std katlang_kernel RustM3 parser

open Lowering

theorem reached {w : Driver.SourceFile} {p : Parser} (path : Reached w p) :
    State p.tree p.stack := by
  induction path with
  | start =>
    have ready : Ready w.initial.tree := by
      rw [w.start.allocated]
      refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩ <;> simp [cells,held,Machine.root,
        Machine.setup,Machine.rootTree,Machine.output,Machine.blank,Machine.extend,
        Machine.noneDeclared,Arena.addBody,Arena.vacant,Arena.list,alloc.vec.Vec.new,Arena.fresh]
    refine ⟨ready,_,w.start.frames,?_⟩
    intro x mem
    cases List.mem_singleton.mp mem
    exact ready.root
  | @next m a s q _ _ pop step ih =>
    obtain ⟨before,safe⟩ := ih.pop pop
    let old := {m with stack := s}
    cases a with
    | Expr e => exact (Pass.expressions old e safe q step before).1
    | Body d => exact (Pass.bodies old w.text d safe q step before).1
    | Pattern x => exact (Pass.patterns old w.text x q step before).1
    | Exit => cases Result.ok_injective step;exact before

variable {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}

theorem links (read : parser.parse t cap profile = .ok d) :
    Links d.tree ∧ ∀ i, d.root = some i → Free d.tree i.val := by
  by_cases le : t.val.length ≤ 2097152
  · obtain ⟨w,_,_,_,_,p,seen,_,tree⟩ := actual le read
    have ready := (reached seen).tree
    rw [tree] at ready
    refine ⟨ready.1,?_⟩
    intro i hit
    obtain ⟨_,_,_,_,boot⟩ := Grammar.beginFile le cap profile
    have complete := boot.symm.trans read
    rw [Parser.complete] at complete
    obtain ⟨_,_,complete⟩ := returned complete
    obtain ⟨_,_,complete⟩ := returned complete
    obtain ⟨⟨_,h⟩,_,complete⟩ := returned complete
    cases h <;> simp [core.option.Option.is_some] at complete <;> subst d <;> simp at hit
    subst i
    exact ready.root
  obtain ⟨l,_,get,lex,_,_⟩ := Lex.tokenize t cap
  simp [Lex.Document,le] at lex
  obtain ⟨empty,_,_⟩ := lex
  simp [parser.parse,get,raw.Tree.new,alloc.vec.Vec.is_empty,empty] at read
  subst d
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩ <;> simp [cells]

end RustM4.ParserRoom.Shells
