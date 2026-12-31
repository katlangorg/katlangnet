import Proofs.M4.SourceFrontierOperand
import Proofs.M4.UseTerms

/-! The operator frames consume the previous result. A reported
spread on either side is stripped before emission. A stopped chain
cannot reach the parser's return with a root. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel SourceImage.Discovery SourceFormJobs parser Access.Root
open ParserRoom.Uses.Expr (last_result)

def ResultRoot (p : Parser) (xs : List Job) :=
  ∃ n, p.result = some n ∧ Frontier p.tree (.row n :: xs)

variable {p q : Parser} {xs : List Job}

theorem Frontier.yielded {f span depth}
    (prior : Frontier p.tree (uses p.tree f ++ xs))
    (run : expression.Parser.yield_node p f span depth = .ok q) : ResultRoot q xs := by
  rw [expression.Parser.yield_node,raw.Tree.emit] at run
  obtain ⟨⟨n,_⟩,write,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨n,rfl,Frontier.push prior write⟩

theorem Frontier.chained {f n depth span}
    (prior : Frontier p.tree (uses p.tree f ++ xs))
    (run : expression.Parser.chained p f n depth span = .ok q)
    (live : q.input.stopped = false) : ResultRoot q xs := by
  rw [expression.Parser.chained] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨_,reject,run⟩ := returned run
    rw [reader.Reader.reject_chain] at reject
    obtain ⟨_,_,reject⟩ := returned reject
    cases Result.ok_injective reject
    cases Result.ok_injective run
    cases live
  obtain ⟨_,_,run⟩ := returned run
  exact prior.yielded run

theorem ResultRoot.negate {op} (prior : ResultRoot p xs)
    (call : expression.Parser.negate p op = .ok q) : ResultRoot q xs := by
  rw [expression.Parser.negate] at call
  obtain ⟨_,last,call⟩ := returned call
  obtain ⟨⟨_,u⟩,read,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨n,hit,old⟩ := prior
  cases Option.some.inj (hit.symm.trans (last_result last))
  obtain ⟨tree,_,value⟩ := old.operand read
  rw [←tree] at value
  exact Frontier.yielded value call

theorem ResultRoot.binary {left op} (prior : ResultRoot p (.row left :: xs))
    (call : expression.Parser.binary p left op = .ok q)
    (live : q.input.stopped = false) : ResultRoot q xs := by
  rw [expression.Parser.binary] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,u⟩,read,call⟩ := returned call
  obtain ⟨_,last,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨v,_,_⟩,issue,call⟩ := returned call
  have same : v = u := by
    split at issue
    · obtain ⟨_,_,issue⟩ := returned issue
      obtain ⟨_,_,issue⟩ := returned issue
      obtain ⟨_,_,issue⟩ := returned issue
      cases Result.ok_injective issue
      rfl
    cases Result.ok_injective issue
    rfl
  subst v
  obtain ⟨⟨_,w⟩,right,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨n,hit,old⟩ := prior
  obtain ⟨frame,result,first⟩ := (old.permute (.swap _ _ _)).operand read
  cases Option.some.inj ((result.trans hit).symm.trans (last_result last))
  rw [←frame] at first
  obtain ⟨tree,_,second⟩ := (first.permute (.swap _ _ _)).operand right
  rw [←tree] at second
  exact Frontier.chained (second.permute (.swap _ _ _)) call live

end RustM4.SourceAdmission.SourceBranches.Expansion
