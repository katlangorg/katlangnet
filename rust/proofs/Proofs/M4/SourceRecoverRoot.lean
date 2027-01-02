import Proofs.M4.RootPromote
import Proofs.M4.SourceFrontierOperand

/-! Before a primary reads its token, the parser may recover a missing
operand. A true answer ends the operand: the register holds a new
placeholder, which uses no other node and is one more live root. A
false answer hands the old tree and the old result to the rest of the
primary. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel parser SourceImage.Discovery SourceBranches.Expansion

namespace SourceRecoverRoot

open Access.Root
open scoped Ownership.Settlement

/-- Every return takes one of two forms. The first changes at most the
reader. The second ends by storing a placeholder. -/
private def Paths (p : Parser) (out : Bool × Parser) : Prop :=
  (out.1 = false ∧ ∃ r, out.2 = {p with input := r}) ∨
    (out.1 = true ∧ ∃ r span, expression.Parser.placeholder {p with input := r} span = .ok out.2)

private theorem kept {p : Parser} {r} : Returns (Paths p) (.ok (false,{p with input := r})) :=
  Ownership.Deferred.final (.inl ⟨rfl,_,rfl⟩)

private theorem hole {p : Parser} {r span} :
    Returns (Paths p) (Aeneas.Std.bind (expression.Parser.placeholder {p with input := r} span)
      fun q => .ok (true,q)) := by
  intro out run
  obtain ⟨_,store,run⟩ := returned run
  cases Result.ok_injective run
  exact .inr ⟨rfl,_,_,store⟩

/-- A stand-in, a missing product and a missing operand all store their
placeholder last. The branches differ only in the reader before it and
in the position they give it. -/
private theorem paths (p : Parser) : Returns (Paths p) (grammar.Parser.recover_operand p) := by
  rw [grammar.Parser.recover_operand]
  repeat' first | exact kept | exact hole | root_step

/-- A placeholder uses no other node. Storing it retires no root and
leaves the other tables alone. -/
private theorem placeholder {p q : Parser} {r span} {xs : List Job} (prior : Frontier p.tree xs)
    (call : expression.Parser.placeholder {p with input := r} span = .ok q) :
    q.stack = p.stack ∧ q.declarations = p.declarations ∧
      q.tree = {p.tree with nodes := q.tree.nodes} ∧ p.tree.nodes.val <+: q.tree.nodes.val ∧
      ∃ k, q.result = some k ∧ Frontier q.tree (.row k :: xs) := by
  rw [expression.Parser.placeholder,expression.Parser.yield_node] at call
  obtain ⟨⟨_,_⟩,store,call⟩ := returned call
  cases Result.ok_injective call
  rw [raw.Tree.emit] at store
  have root := Frontier.push (xs := xs) (by exact prior) store
  rw [raw.Tree.push_expr] at store
  obtain ⟨_,push,store⟩ := returned store
  cases Result.ok_injective store
  exact ⟨rfl,rfl,rfl,⟨_,(Host.pushedAny push).symm⟩,_,rfl,root⟩

end SourceRecoverRoot

/-- Recovery before a primary has two outcomes. `true` means that the
operand is finished. The register holds its placeholder, a new root in
front of the older ones. `false` means that the rest of `primary` goes
on with the old tree and the old result. Neither outcome changes the
waiting actions or the declarations. The theorem assumes nothing about
the tokens, the journal or whether the reader still runs. It does not
say that the reader is unchanged when the answer is `false`. -/
theorem source_recover_root {p q : Parser} {xs : List Job} {b : Bool}
    (prior : Frontier p.tree xs)
    (call : grammar.Parser.recover_operand p = .ok (b,q)) :
    q.stack = p.stack ∧ q.declarations = p.declarations ∧
    ((b = false ∧ q.tree = p.tree ∧ q.result = p.result) ∨
      (b = true ∧ q.tree = {p.tree with nodes := q.tree.nodes} ∧
        p.tree.nodes.val <+: q.tree.nodes.val ∧
        ∃ k, q.result = some k ∧ Frontier q.tree (.row k :: xs))) := by
  rcases SourceRecoverRoot.paths p _ call with ⟨rfl,_,rfl⟩ | ⟨rfl,_,_,store⟩
  · exact ⟨rfl,rfl,.inl ⟨rfl,rfl,rfl⟩⟩
  obtain ⟨stack,tables,tree,nodes,root⟩ := SourceRecoverRoot.placeholder prior store
  exact ⟨stack,tables,.inr ⟨rfl,tree,nodes,root⟩⟩

end RustM4.SourceAdmission
