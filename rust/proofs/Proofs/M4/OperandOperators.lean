import Proofs.M4.OperandLaunch

/-! Removing spreads follows checked expression addresses. Both
branches of a chained operation preserve the result invariant,
including rejection at the depth limit. -/

namespace RustM4.ParserRoom.Operands

open Aeneas.Std katlang_kernel RustM3 parser RustM2

variable {a b c : raw.Tree} {s u v : parser.Stack} {x : Action} {p q : Parser}
  {n : raw.Node} {out : raw.Bundle} {id : raw.Chain}

open Access.Root

theorem strip (p : Parser) : ∀ i,
    Returns (Inside p.tree) (expression.Parser.strip_spreads_loop p i) := by
  apply expression.Parser.strip_spreads_loop.fixpoint_induct p
    (motive := fun loop => ∀ i, Returns (Inside p.tree) (loop i))
  · frame_admissible
  intro loop ih i j run
  dsimp only at run
  obtain ⟨e,get,run⟩ := returned run
  cases h : e.form <;> rw [h] at run
  case Spread => exact ih _ j run
  all_goals cases Result.ok_injective run; exact (read get).1

theorem operand {issue i} (run : expression.Parser.operand p n issue = .ok (i,q)) :
    q.tree = p.tree ∧ q.stack = p.stack ∧ q.result = p.result ∧ Inside p.tree i := by
  unfold expression.Parser.operand at run
  obtain ⟨e,get,run⟩ := returned run
  cases h : e.form <;> rw [h] at run
  case Spread =>
    obtain ⟨r,_,run⟩ := returned run
    obtain ⟨_,step,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨rfl,rfl,rfl,strip {p with input := r} _ _ step⟩
  all_goals cases Result.ok_injective run; exact ⟨rfl,rfl,rfl,(read get).1⟩

theorem negate {op} (ok : Valid p) : Check (expression.Parser.negate p op) := by
  intro q get
  rw [expression.Parser.negate] at get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨⟨_,u⟩,call,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨tree,stack,result,atId⟩ := operand call
  refine yield_node ?_ ?_ q get
  · show Valid u
    rwa [Valid,tree,stack,result]
  rw [tree]
  exact atId

theorem binary {left op} (ok : Valid p) : Check (expression.Parser.binary p left op) := by
  intro q get
  rw [expression.Parser.binary] at get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨⟨_,u⟩,first,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨⟨v,_,_⟩,branch,get⟩ := returned get
  have same : v = u := by
    split at branch
    · obtain ⟨_,_,branch⟩ := returned branch
      obtain ⟨_,_,branch⟩ := returned branch
      obtain ⟨_,_,branch⟩ := returned branch
      exact (congrArg Prod.fst (Result.ok_injective branch)).symm
    exact (congrArg Prod.fst (Result.ok_injective branch)).symm
  subst v
  obtain ⟨⟨_,z⟩,second,get⟩ := returned get
  obtain ⟨_,lhs,get⟩ := returned get
  obtain ⟨_,rhs,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨t,s,r,_⟩ := operand first
  obtain ⟨t',s',r',_⟩ := operand second
  have valid : Valid z := by rwa [Valid,t',s',r',t,s,r]
  refine chained valid ?_ q get
  exact ⟨(read lhs).1,(read rhs).1⟩

theorem spread (ok : Valid p) : Check (expression.Parser.postfix_spread p n) := by
  intro q get
  rw [expression.Parser.postfix_spread.eq_def] at get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨⟨_,r⟩,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  split at get
  · obtain ⟨_,step,get⟩ := returned get
    refine chained (p := {p with input := r}) ok ?_ q get
    exact (read step).1
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  cases Result.ok_injective get
  exact ok

theorem unary (ok : Valid p) : Check (expression.Parser.unary p) := by
  unfold expression.Parser.unary expression.Parser.after_token expression.Parser.placeholder
  repeat' first
    | (apply negate; assumption)
    | (apply sequence <;> [(apply yield_node <;> first | assumption | exact True.intro); intro _ _])
    | operand_step

end RustM4.ParserRoom.Operands
