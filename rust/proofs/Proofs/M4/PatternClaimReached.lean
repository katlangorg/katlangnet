import Proofs.M4.PatternSlotReached

/-! The parser never publishes two uses of the same child slot, or
a child slot also used as a clause head. A stopped parse can leave a
part of its allowance on the stack. Discarding that part is safe. -/

namespace RustM4.ParserRoom.PatternSlots.Claims

open Aeneas.Std katlang_kernel RustM3 parser
open Ownership (total)

theorem bodies (p : Parser) (text task) (ok : Saved p.tree.patterns.val.length (.Body task)) :
    Pass.Spending p.tree p.stack (held (.Body task)) (declarations.Parser.parse_body p text task) := by
  rw [declarations.Parser.parse_body.eq_def]
  cases task with
  | Assignment => apply Pass.finish_assign
  | Scope => apply Pass.row
  | Head => apply Pass.finish_head
  | Target => apply Pass.open_target
  | More => apply Pass.more_targets
  | Property => apply Pass.property
  | Clause => exact Pass.finish_clause _ _ ok

def Within (m : Parser) :=
  ∃ xs, Machine.Pending m.stack xs ∧ ∀ i, spent m.tree i + reserved xs i ≤ slots m.tree i

theorem reached {w : Driver.SourceFile} {p : Parser} (path : Reached w p) : Within p := by
  induction path with
  | start =>
    refine ⟨_,w.start.frames,?_⟩
    rw [w.start.allocated]
    intro i
    simp [Machine.root,Machine.setup,Machine.rootTree,Machine.output,Machine.blank,
      Machine.extend,Arena.addBody,Arena.vacant,Arena.list,alloc.vec.Vec.new,Arena.fresh,
      spent,reserved,total,Machine.start,fee,held]
  | @next m a s q previous _ pop step ih =>
    obtain ⟨_,safe⟩ := (PatternSlots.reached previous).2.pop pop
    let old := {m with stack := s}
    have move : Stage m.tree s q.tree q.stack (held a) := by
      cases a with
      | Expr e => exact Pass.expressions old e q step
      | Body d => exact bodies old w.text d safe q step
      | Pattern x => exact Pass.dispatch old w.text x safe q step
      | Exit => cases Result.ok_injective step; exact Stage.refl _ _
    obtain ⟨xs,prior,before⟩ := ih
    cases xs with
    | nil => rw [Machine.done prior] at pop; cases Result.ok_injective pop
    | cons x xs =>
      obtain ⟨_,get,next⟩ := Machine.pop prior
      cases Result.ok_injective (get.symm.trans pop)
      obtain ⟨ys,final,limit⟩ := move.payment.stack xs next
      refine ⟨ys,final,?_⟩
      intro i
      have bound := limit i
      specialize before i
      rw [show reserved (a::xs) i = fee i (held a) + reserved xs i by simp [reserved,total]] at before
      omega

def Distinct (a : raw.Tree) := ∀ i, spent a i ≤ slots a i

theorem parsed {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
    (read : parser.parse t cap profile = .ok d) : Distinct d.tree := by
  by_cases le : t.val.length ≤ 2097152
  · obtain ⟨_,_,_,_,_,_,seen,_,tree⟩ := actual le read
    rw [← tree]
    obtain ⟨xs,_,bound⟩ := reached seen
    exact fun i => Nat.le_trans (Nat.le_add_right _ _) (bound i)
  obtain ⟨l,_,get,lex,_,_⟩ := Lex.tokenize t cap
  simp [Lex.Document,le] at lex
  obtain ⟨empty,_,_⟩ := lex
  simp [parser.parse,get,raw.Tree.new,alloc.vec.Vec.is_empty,empty] at read
  subst d
  intro i
  simp [spent,total]

end RustM4.ParserRoom.PatternSlots.Claims
