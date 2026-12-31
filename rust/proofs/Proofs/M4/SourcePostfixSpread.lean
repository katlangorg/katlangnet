import Proofs.M4.SourceFrontierOperand
import Proofs.M4.SourceRawCarriers

/-! A postfix star leaves an expression in the register. An attached
star wraps the old result in a new spread, so each path to a body below
that result becomes one edge longer. A detached star is only reported,
and the old result stays where it was. Neither case touches the work
that other parser actions have saved. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel parser SourceImage.Discovery SourceBranches
open SourceBranches.Expansion SourceFormJobs

namespace SourcePostfixSpread

/-- A chain that leaves the reader running stores one node of the
requested form and puts it in the register. -/
private theorem emitted {p q : Parser} {f left depth op}
    (run : expression.Parser.chained p f left depth op = .ok q)
    (live : q.input.stopped = false) :
    ∃ e k t, raw.Tree.push_expr p.tree e = .ok (k,t) ∧ e.form = f ∧
      q = {p with tree := t, result := some k} := by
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
  rw [expression.Parser.yield_node,raw.Tree.emit] at run
  obtain ⟨⟨_,_⟩,push,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨_,_,_,push,rfl,rfl⟩

/-- The new node goes behind the stored ones, and no other table
changes. A body below one of its operands is then below the node. -/
private theorem adopted {a b : raw.Tree} {e : raw.Expr} {k : raw.Node}
    (push : raw.Tree.push_expr a e = .ok (k,b)) :
    b = {a with nodes := b.nodes} ∧ a.nodes.val <+: b.nodes.val ∧
      ∀ i, ∀ j ∈ uses a e.form, Contains a i j → Contains b i (.row k) := by
  rw [raw.Tree.push_expr] at push
  obtain ⟨v,add,push⟩ := returned push
  cases Result.ok_injective push
  have grown := Host.pushedAny add
  have same (f) : uses {a with nodes := v} f = uses a f := by cases f <;> rfl
  refine ⟨rfl,⟨_,grown.symm⟩,fun i j use path => ?_⟩
  refine .operand (e := e) (by simp [grown]) (by rwa [same]) (path.transport ?_ ?_)
  · intro m x old
    refine ⟨x,?_,by rw [same]⟩
    change v.val[m.val]? = some x
    rwa [grown,List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).choose]
  intro m s get
  exact ⟨s,get,List.Subset.refl _,fun d mem => ⟨mem,by cases d <;> exact List.Subset.refl _⟩⟩

end SourcePostfixSpread

open SourcePostfixSpread

/-- Every body below the old result is still below the register after
a postfix star. An attached star returns a new spread of that result.
A detached star reports an error and returns the old result itself. In
both cases the stack, the declarations, the stored nodes and the other
live roots stay in place. A chain past the limit would stop the reader
without a new node, so `live` rules it out. -/
theorem source_postfix_spread {p q : Parser} {n : raw.Node} {xs : List Job}
    (last : p.result = some n)
    (prior : Frontier p.tree (.row n :: xs))
    (call : expression.Parser.postfix_spread p n = .ok q)
    (live : q.input.stopped = false) :
    q.stack = p.stack ∧ q.declarations = p.declarations ∧
    q.tree = {p.tree with nodes := q.tree.nodes} ∧ p.tree.nodes.val <+: q.tree.nodes.val ∧
    ∃ k, q.result = some k ∧ Frontier q.tree (.row k :: xs) ∧
      ∀ i, Contains p.tree i (.row n) → Contains q.tree i (.row k) := by
  rw [expression.Parser.postfix_spread] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    obtain ⟨e,k,t,push,form,rfl⟩ := emitted call live
    change raw.Tree.push_expr p.tree e = .ok (k,t) at push
    obtain ⟨same,front,below⟩ := adopted push
    have root : uses p.tree e.form = [.row n] := by rw [form]; rfl
    exact ⟨rfl,rfl,same,front,k,rfl,Frontier.push (by rw [root]; exact prior) push,
      fun i => below i _ (by rw [root]; exact List.mem_singleton_self _)⟩
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨rfl,rfl,rfl,List.prefix_refl _,n,last,prior,fun _ path => path⟩

end RustM4.SourceAdmission
