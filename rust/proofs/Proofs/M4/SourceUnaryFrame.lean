import Proofs.M4.SourceFrontierOperator

/-! One unary action, from the level it opens to the work it leaves.
Without a minus it schedules a primary, its postfix forms and a power.
An attached minus schedules its operand in front of a negation. A
detached minus is reported and dropped, so the operand is scheduled
alone. Recovery can instead end the action at once with a placeholder.
That result is negated only when it stands in for a token that the
lexer rejected right behind the minus. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel RustM3 parser SourceImage.Discovery SourceBranches.Expansion

namespace SourceUnaryFrame

variable {p q u : Parser} {r : reader.Reader} {xs ys : List Action} {js : List Job}

/-- New nodes may only stand behind the earlier ones. The declarations,
the waiting work and the other tables of the tree did not change. -/
private def Extends (p q : Parser) : Prop :=
  q.declarations = p.declarations ∧ q.stack = p.stack ∧
    q.tree = {p.tree with nodes := q.tree.nodes} ∧ p.tree.nodes.val <+: q.tree.nodes.val

private theorem Extends.trans (first : Extends p q) (last : Extends q u) : Extends p u := by
  obtain ⟨d,s,t,n⟩ := first
  obtain ⟨e,w,v,m⟩ := last
  exact ⟨e.trans d,w.trans s,by rw [v,t],n.trans m⟩

private theorem yielded {form span depth}
    (run : expression.Parser.yield_node p form span depth = .ok q) : Extends p q := by
  rw [expression.Parser.yield_node,raw.Tree.emit,raw.Tree.push_expr] at run
  obtain ⟨⟨_,_⟩,write,run⟩ := returned run
  obtain ⟨_,push,write⟩ := returned write
  cases Result.ok_injective write
  cases Result.ok_injective run
  exact ⟨rfl,rfl,rfl,_,(Host.pushedAny push).symm⟩

/-- Stripping a misplaced spread only leaves a note with the reader. -/
private theorem operand {n i issue} (run : expression.Parser.operand p n issue = .ok (i,q)) :
    ∃ r, q = {p with input := r} := by
  rw [expression.Parser.operand] at run
  obtain ⟨e,_,run⟩ := returned run
  cases form : e.form <;> rw [form] at run
  case Spread =>
    obtain ⟨r,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨r,rfl⟩
  all_goals cases Result.ok_injective run; exact ⟨p.input,rfl⟩

private theorem negated {op} (run : expression.Parser.negate p op = .ok q) : Extends p q := by
  rw [expression.Parser.negate] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,read,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,rfl⟩ := operand read
  have grown := yielded run
  exact grown

/-- A placeholder uses no pending root, so it only adds a new one. -/
private theorem placed {span}
    (run : expression.Parser.placeholder {p with input := r} span = .ok q)
    (prior : Frontier p.tree js) : Extends p q ∧ ResultRoot q js := by
  have grown := yielded run
  exact ⟨grown,Frontier.yielded (p := {p with input := r}) (f := .Placeholder) prior run⟩

/-- A finished result leaves the waiting work where it was. -/
private theorem ended (done : Extends p q ∧ ResultRoot q js) (stack : Machine.Pending p.stack ys) :
    q.declarations = p.declarations ∧ Machine.Pending q.stack ys ∧
      q.tree = {p.tree with nodes := q.tree.nodes} ∧
      p.tree.nodes.val <+: q.tree.nodes.val ∧ ResultRoot q js := by
  obtain ⟨⟨decls,work,tree,nodes⟩,root⟩ := done
  exact ⟨decls,work ▸ stack,tree,nodes,root⟩

private theorem scheduled {step} (run : Parser.expression p step = .ok q)
    (stack : Machine.Pending p.stack ys) :
    q.declarations = p.declarations ∧ q.tree = p.tree ∧
      Machine.Pending q.stack (.Expr step :: ys) := by
  rw [Parser.expression] at run
  obtain ⟨_,push,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨rfl,rfl,ParserRoom.Targets.pushed stack push⟩

/-- A level that does not fit stops the reader. One that fits puts its
exit in front of the waiting work. -/
private theorem entered {fits} (run : expression.Parser.level p = .ok (fits,q))
    (stack : Machine.Pending p.stack xs) (live : fits = false → q.input.stopped = false) :
    fits = true ∧ q.declarations = p.declarations ∧ q.tree = p.tree ∧
      Machine.Pending q.stack (.Exit :: xs) := by
  rw [expression.Parser.level] at run
  obtain ⟨⟨room,_⟩,enter,run⟩ := returned run
  cases room
  · cases Result.ok_injective run
    cases (live rfl).symm.trans (ParserRoom.Blocks.Expr.rejected enter)
  obtain ⟨_,push,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨rfl,rfl,rfl,ParserRoom.Targets.pushed stack push⟩

end SourceUnaryFrame

open SourceUnaryFrame

/-- A live return keeps the declarations and leaves the exit of its new
level in front of the older work. Either it schedules an operand ahead
of that exit and keeps the tree, or the result is already built. Building
it only adds nodes behind the earlier ones, and it becomes a new root
next to the pending ones. -/
theorem source_unary_frame {p q : Parser} {xs : List Action} {js : List Job}
    (tail : Machine.Pending p.stack xs)
    (prior : Frontier p.tree js)
    (call : expression.Parser.unary p = .ok q)
    (live : q.input.stopped = false) :
    q.declarations = p.declarations ∧
      ((q.tree = p.tree ∧
        (Machine.Pending q.stack (.Expr .Primary :: .Expr .Postfix :: .Expr .Power :: .Exit :: xs) ∨
         Machine.Pending q.stack (.Expr .Unary :: .Exit :: xs) ∨
         ∃ op, Machine.Pending q.stack (.Expr .Unary :: .Expr (.Negate op) :: .Exit :: xs))) ∨
       (Machine.Pending q.stack (.Exit :: xs) ∧
        q.tree = {p.tree with nodes := q.tree.nodes} ∧
        p.tree.nodes.val <+: q.tree.nodes.val ∧ ResultRoot q js)) := by
  rw [expression.Parser.unary] at call
  obtain ⟨⟨fits,u⟩,level,call⟩ := returned call
  obtain ⟨rfl,decls,tree,stack⟩ := entered level tail (by
    rintro rfl
    cases Result.ok_injective call
    exact live)
  rw [←decls,←tree]
  rw [←tree] at prior
  obtain ⟨minus,_,call⟩ := returned call
  cases minus
  · obtain ⟨_,power,call⟩ := returned call
    obtain ⟨_,forms,call⟩ := returned call
    obtain ⟨d,t,stack⟩ := scheduled power stack
    obtain ⟨e,v,stack⟩ := scheduled forms stack
    obtain ⟨f,w,stack⟩ := scheduled call stack
    exact ⟨f.trans (e.trans d),.inl ⟨w.trans (v.trans t),.inl stack⟩⟩
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨detached,_,call⟩ := returned call
  cases detached
  · obtain ⟨_,sign,call⟩ := returned call
    obtain ⟨d,t,stack⟩ := scheduled sign stack
    obtain ⟨e,v,stack⟩ := scheduled call stack
    exact ⟨e.trans d,.inl ⟨v.trans t,.inr (.inr ⟨_,stack⟩)⟩⟩
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨boundary,_,call⟩ := returned call
  cases boundary
  · -- Only the start of a declaration keeps the next token from being the operand.
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨declares,_,call⟩ := returned call
    cases declares
    · obtain ⟨d,t,stack⟩ := scheduled call stack
      exact ⟨d,.inl ⟨t,.inr (.inl stack)⟩⟩
    obtain ⟨_,_,call⟩ := returned call
    exact (ended (placed call prior) stack).imp_right .inr
  -- At a closer or the end of the file there is no operand to wait for.
  obtain ⟨⟨bad,_⟩,_,call⟩ := returned call
  cases bad with
  | none =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    exact (ended (placed call prior) stack).imp_right .inr
  | some =>
    obtain ⟨touching,_,call⟩ := returned call
    cases touching
    · obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      exact (ended (placed call prior) stack).imp_right .inr
    obtain ⟨_,insert,call⟩ := returned call
    obtain ⟨step,root⟩ := placed insert prior
    exact (ended ⟨step.trans (negated call),root.negate call⟩ stack).imp_right .inr

end RustM4.SourceAdmission
