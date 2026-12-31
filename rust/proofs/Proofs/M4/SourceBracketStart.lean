import Proofs.M4.BlockLevel
import Proofs.M4.SourceFrontierTables

/-! Opening a list or a selection adds one empty bundle at the end of
the table and schedules the callback that closes it. The callback keeps
the bundle, the left operand and the position of the opening bracket.
Unless the closing bracket comes next, a request for the items waits
above it. A refused nesting level also returns, but it stops the
reader. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel RustM3 parser SourceImage.Discovery SourceBranches.Expansion

namespace SourceBracketStart

variable {p q : Parser} {a t : raw.Tree} {xs : List Action} {js : List Job}

/-- Scheduling a step puts it on top and changes only the stack. -/
private theorem scheduled {step : expression.Step}
    (call : Parser.expression p step = .ok q) (tail : Machine.Pending p.stack xs) :
    ∃ s, q = {p with stack := s} ∧ Machine.Pending s (.Expr step :: xs) := by
  rw [Parser.expression] at call
  obtain ⟨s,push,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨s,rfl,ParserRoom.Targets.pushed tail push⟩

/-- The new bundle takes the next address. The stored rows stay where
they are, so every live root keeps its operands. -/
private theorem reserved {k : raw.Bundle} (call : raw.Tree.bundle a = .ok (k,t))
    (prior : Frontier a js) (ok : Configured.Absent.Indices a) :
    t = {a with bundles := t.bundles} ∧
      t.bundles.val = a.bundles.val ++ [alloc.vec.Vec.new raw.Node] ∧
      Frontier t js ∧ k.val = a.bundles.val.length := by
  rw [raw.Tree.bundle] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  have lists := Host.pushedAny push
  have keep := Original.extensions (t := {a with bundles := v}) ok rfl ⟨_,lists.symm⟩
    (List.prefix_refl _) (List.prefix_refl _)
  obtain ⟨rs,source,bal,once⟩ := prior
  exact ⟨rfl,lists,⟨rs,fun r mem => keep r (source r mem),bal,once⟩,rfl⟩

end SourceBracketStart

open SourceBracketStart in
/-- A live return from an opening bracket keeps every pending root. The
reader may already hold errors. Which of the two stacks results depends
on the next token, and the statement leaves that open. -/
theorem source_bracket_start {p q : Parser} {lhs : Option raw.Node} {xs : List Action}
    {js : List Job} (tail : Machine.Pending p.stack xs) (prior : Frontier p.tree js)
    (ok : Configured.Absent.Indices p.tree) (call : expression.Parser.brackets p lhs = .ok q)
    (live : q.input.stopped = false) :
    q.declarations = p.declarations ∧ q.result = p.result ∧
    q.tree = {p.tree with bundles := q.tree.bundles} ∧
    q.tree.bundles.val = p.tree.bundles.val ++ [alloc.vec.Vec.new raw.Node] ∧
    Frontier q.tree js ∧
    ∃ k : raw.Bundle, k.val = p.tree.bundles.val.length ∧
      (Machine.Pending q.stack (.Expr (.Brackets lhs k p.input.at) :: xs) ∨
       Machine.Pending q.stack
         (.Expr (.List k .Many) :: .Expr (.Brackets lhs k p.input.at) :: xs)) := by
  rw [expression.Parser.brackets] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨entered,_⟩,level,call⟩ := returned call
  cases entered
  · cases Result.ok_injective call
    cases (ParserRoom.Blocks.Expr.refused level).symm.trans live
  obtain ⟨⟨k,_⟩,make,call⟩ := returned call
  obtain ⟨frame,lists,roots,pos⟩ := reserved make prior ok
  obtain ⟨_,plan,call⟩ := returned call
  obtain ⟨_,rfl,closing⟩ := scheduled plan tail
  obtain ⟨closed,_,call⟩ := returned call
  cases closed
  · obtain ⟨_,rfl,items⟩ := scheduled call closing
    exact ⟨rfl,rfl,frame,lists,roots,k,pos,.inr items⟩
  cases Result.ok_injective call
  exact ⟨rfl,rfl,frame,lists,roots,k,pos,.inl closing⟩

end RustM4.SourceAdmission
