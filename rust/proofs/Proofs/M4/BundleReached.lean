import Proofs.M4.BundleExpressions
import Proofs.M4.BundleNested
import Proofs.M4.BundleOpenList
import Proofs.M4.BundleRow

/-! No stored scope reuses a bundle, even when recovery stops
with outstanding callbacks. Discarding the outstanding charges
can only leave more addresses available. -/

namespace RustM4.ParserRoom.Bundles

open Aeneas.Std katlang_kernel RustM3 parser

theorem bodies (p : Parser) (text task) :
    Pass.Spending p.tree p.stack (held (.Body task)) (declarations.Parser.parse_body p text task) := by
  rw [declarations.Parser.parse_body.eq_def]
  cases task with
  | Assignment => apply Pass.finish_assign
  | Scope => apply Pass.row
  | Head => apply Pass.finish_head
  | Target => apply Pass.open_target
  | More => apply Pass.more_targets
  | Property => apply Pass.property
  | Clause => apply Pass.finish_clause

def Within (m : Parser) :=
  ∃ xs, Machine.Pending m.stack xs ∧ ∀ i, reserve xs i ≤ balance m.tree i

theorem reached {w : Driver.SourceFile} {p : Parser} (path : Reached w p) : Within p := by
  induction path with
  | start =>
    refine ⟨_,w.start.frames,?_⟩
    rw [w.start.allocated]
    intro i
    simp [Machine.root,Machine.setup,Machine.rootTree,Machine.output,Machine.blank,
      Machine.extend,Arena.addBody,Arena.vacant,Arena.list,alloc.vec.Vec.new,Arena.fresh,
      Machine.start,held,reserve,balance,owned,pair,List.count_cons]
    split_ifs <;> omega
  | @next m a s q previous _ pop step ih =>
    let old := {m with stack := s}
    have move : Step m.tree s q.tree q.stack (held a) := by
      cases a with
      | Expr e => exact Pass.expressions old e q step
      | Body d => exact bodies old w.text d q step
      | Pattern x => exact Pass.patterns old w.text x q step
      | Exit => cases Result.ok_injective step; exact Step.refl _ _
    obtain ⟨xs,prior,before⟩ := ih
    cases xs with
    | nil => rw [Machine.done prior] at pop; cases Result.ok_injective pop
    | cons x xs =>
      obtain ⟨_,get,next⟩ := Machine.pop prior
      cases Result.ok_injective (get.symm.trans pop)
      obtain ⟨ys,final,limit⟩ := move xs next
      refine ⟨ys,final,?_⟩
      intro i
      specialize limit i
      specialize before i
      rw [reserve_cons] at before
      omega

theorem parsed {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
    (read : parser.parse t cap profile = .ok d) : (owned d.tree).Nodup := by
  by_cases le : t.val.length ≤ 2097152
  · obtain ⟨_,_,_,_,_,_,seen,_,tree⟩ := actual le read
    rw [←tree]
    obtain ⟨xs,_,bound⟩ := reached seen
    apply List.nodup_iff_count_le_one.mpr
    intro i
    specialize bound i
    unfold reserve balance at bound
    split at bound <;> omega
  obtain ⟨l,_,get,lex,_,_⟩ := Lex.tokenize t cap
  simp [Lex.Document,le] at lex
  obtain ⟨empty,_,_⟩ := lex
  simp [parser.parse,get,raw.Tree.new,alloc.vec.Vec.is_empty,empty] at read
  subst d
  simp [owned]

end RustM4.ParserRoom.Bundles
