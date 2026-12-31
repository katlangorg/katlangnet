import Proofs.M4.SourceFrontierOperator
import Proofs.M4.SourceRawCarriers

/-! Closing a bracket turns its pending operands into one expression.
A list uses the rows written in it. A selection also uses its receiver,
in front of those rows. A missing or wrong closer is reported and the
expression is still built, so a live reader does not mean a clean one.
Only a chain above the depth limit builds nothing, and it stops the
reader. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel parser SourceImage.Discovery SourceBranches
open SourceBranches.Expansion SourceFormJobs

namespace SourceBracketResult

variable {p q : Parser} {f : raw.Form} {xs : List Job}

/-- The root in the result has replaced the operands `js` in front of the
other roots `xs`. The tree has only gained expressions, and each path
that led through an operand now also leads through that root. -/
private def Emitted (p q : Parser) (js xs : List Job) : Prop :=
  q.stack = p.stack ∧ q.declarations = p.declarations ∧
  q.tree = {p.tree with nodes := q.tree.nodes} ∧ p.tree.nodes.val <+: q.tree.nodes.val ∧
  ∃ n, q.result = some n ∧ Frontier q.tree (.row n :: xs) ∧
    ∀ (i : raw.Body) (j : Job), j ∈ js → Contains p.tree i j → Contains q.tree i (.row n)

/-- Old expressions keep their addresses and no other table changes. An
old path is therefore still there, and the new expression puts one edge
in front of it. -/
private theorem through {a : raw.Tree} {v : alloc.vec.Vec raw.Expr} {e : raw.Expr}
    {n : raw.Node} {i : raw.Body} {j : Job} (added : v.val = a.nodes.val ++ [e])
    (place : n.val = a.nodes.val.length) (operand : j ∈ uses a e.form)
    (path : Contains a i j) : Contains {a with nodes := v} i (.row n) := by
  refine .operand (e := e) (by simp [added,place]) operand (path.transport ?_ ?_)
  · intro k x read
    refine ⟨x,?_,fun _ h => h⟩
    change v.val[k.val]? = some x
    rwa [added,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
  exact fun _ u read => ⟨u,read,fun _ h => h,fun _ mem => ⟨mem,fun _ h => h⟩⟩

private theorem yielded {span depth} (prior : Frontier p.tree (uses p.tree f ++ xs))
    (run : expression.Parser.yield_node p f span depth = .ok q) :
    Emitted p q (uses p.tree f) xs := by
  obtain ⟨_,hit,front⟩ := prior.yielded run
  rw [expression.Parser.yield_node,raw.Tree.emit,raw.Tree.push_expr] at run
  obtain ⟨_,write,run⟩ := returned run
  obtain ⟨_,push,write⟩ := returned write
  cases Result.ok_injective write
  cases Result.ok_injective run
  cases hit
  have added := Host.pushedAny push
  exact ⟨rfl,rfl,rfl,⟨_,added.symm⟩,_,rfl,front,fun _ _ => through added (by simp)⟩

/-- A chain above the limit is the only return without a new root. -/
private theorem chained {n depth op} (prior : Frontier p.tree (uses p.tree f ++ xs))
    (run : expression.Parser.chained p f n depth op = .ok q)
    (live : q.input.stopped = false) : Emitted p q (uses p.tree f) xs := by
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
  exact yielded prior run

end SourceBracketResult

/-- Every close that returns with a live reader leaves one root for the
receiver, if there is one, and the rows of the bundle, which may be
empty. A path through one of them extends to that root. -/
theorem source_bracket_result {p q : Parser} {lhs : Option raw.Node} {items : raw.Bundle}
    {start : layout.Index} {xs : List Job}
    (prior : Frontier p.tree ((lhs.toList.map Job.row ++ rows p.tree items) ++ xs))
    (call : expression.Parser.close_brackets p lhs items start = .ok q)
    (live : q.input.stopped = false) :
    q.stack = p.stack ∧ q.declarations = p.declarations ∧
    q.tree = {p.tree with nodes := q.tree.nodes} ∧ p.tree.nodes.val <+: q.tree.nodes.val ∧
    ∃ n, q.result = some n ∧ Frontier q.tree (.row n :: xs) ∧
      ∀ (i : raw.Body) (j : Job), j ∈ lhs.toList.map Job.row ++ rows p.tree items →
        Contains p.tree i j → Contains q.tree i (.row n) := by
  rw [expression.Parser.close_brackets] at call
  obtain ⟨r,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases lhs <;> obtain ⟨_,_,call⟩ := returned call
  · exact SourceBracketResult.yielded (p := {p with input := r}) prior call
  exact SourceBracketResult.chained (p := {p with input := r}) prior call live

end RustM4.SourceAdmission
