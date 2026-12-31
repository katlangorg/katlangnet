import Proofs.M4.SourceFrontierOperand

/-! The parser stores the name after a dot as an expression before it
looks at the receiver. A member access keeps only its receiver as a
root. If the receiver is a spread, the new expression becomes the callee
and stands before it. Both lists of roots hold for the same returned
parser. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel parser SourceImage.Discovery SourceBranches.Expansion

namespace SourceDotFallback

open Access.Root

variable {a b : raw.Tree} {p q : Parser} {n : raw.Node} {xs : List Job}

/-- The loop over Grace markers returns every field except the reader
as it was. -/
private abbrev Marks (p : Parser) :=
  Returns (fun (out : reader.Reader × raw.Tree × alloc.vec.Vec decimal.Magnitude ×
      declarations.Declarations × katlang_kernel.parser.Stack × Option raw.Node × grammar.Run) =>
    out.2.1 = p.tree ∧ out.2.2.1 = p.numbers ∧ out.2.2.2.1 = p.declarations ∧
      out.2.2.2.2.1 = p.stack ∧ out.2.2.2.2.2.1 = p.result)

private theorem tildes_loop : ∀ p x, Marks p (grammar.Parser.tildes_loop p x) := by
  apply grammar.Parser.tildes_loop.fixpoint_induct
    (motive := fun loop => ∀ p x, Marks p (loop p x))
  · frame_admissible
  intro loop ih p x out run
  dsimp only at run
  obtain ⟨tilde,_,run⟩ := returned run
  cases tilde
  · cases Result.ok_injective run; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨same,_,run⟩ := returned run
  cases same
  · cases Result.ok_injective run; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨⟨_,r⟩,_,run⟩ := returned run
  obtain ⟨y,_,run⟩ := returned run
  exact ih {p with input := r} y out run

/-- Counting Grace markers moves the reader and nothing else. -/
private theorem tildes {first x} (run : grammar.Parser.tildes p first = .ok (x,q)) :
    ∃ r, q = {p with input := r} := by
  rw [grammar.Parser.tildes] at run
  obtain ⟨⟨r,_,_,_,_,_,_⟩,loop,run⟩ := returned run
  cases Result.ok_injective run
  have same := tildes_loop _ _ _ loop
  dsimp only at same
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := same
  exact ⟨r,rfl⟩

/-- A new expression goes last in the node table and replaces the roots
that its form uses. -/
private theorem emitted {form pos chain}
    (call : raw.Tree.emit a form pos chain = .ok (n,b))
    (prior : Frontier a (SourceFormJobs.uses a form ++ xs)) :
    ∃ v, b = {a with nodes := v} ∧ a.nodes.val <+: v.val ∧ Frontier b (.row n :: xs) := by
  rw [raw.Tree.emit] at call
  have root := Frontier.push (xs := xs) (by exact prior) call
  rw [raw.Tree.push_expr] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨v,rfl,by rw [Host.pushedAny push]; exact List.prefix_append ..,root⟩

/-- A bare reference uses no earlier expression. Grace wraps it in a
second expression, which is then the root in its place. A detached
marker is reported and leaves the bare reference. -/
private theorem reference {token grace span attached}
    (call : grammar.Parser.reference p token grace span attached = .ok (n,q))
    (prior : Frontier p.tree xs) :
    q.stack = p.stack ∧ q.declarations = p.declarations ∧ q.result = p.result ∧
      q.tree = {p.tree with nodes := q.tree.nodes} ∧ p.tree.nodes.val <+: q.tree.nodes.val ∧
      Frontier q.tree (.row n :: xs) := by
  rw [grammar.Parser.reference] at call
  obtain ⟨⟨_,_⟩,make,call⟩ := returned call
  obtain ⟨_,rfl,one,root⟩ := emitted make prior
  cases attached
  case' false => obtain ⟨_,_,call⟩ := returned call
  case' true =>
    simp only [↓reduceIte] at call
    split at call
    case' isFalse => split at call
  all_goals
    first
    | (cases Result.ok_injective call
       exact ⟨rfl,rfl,rfl,rfl,one,root⟩)
    | (obtain ⟨⟨_,_⟩,wrap,call⟩ := returned call
       obtain ⟨_,rfl,two,last⟩ := emitted wrap root
       cases Result.ok_injective call
       exact ⟨rfl,rfl,rfl,rfl,one.trans two,last⟩)

/-- Only the reader changes before the parser stores a name. A refused
marker, a missing name and a recovery store none. -/
private theorem paths {dot o} (call : grammar.Parser.dot_name p dot = .ok (o,q)) :
    (∃ r, o = none ∧ q = {p with input := r}) ∨
    ∃ r token grace span attached k, o = some (token.span,k) ∧
      grammar.Parser.reference {p with input := r} token grace span attached = .ok (k,q) := by
  rw [grammar.Parser.dot_name] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨tilde,_,call⟩ := returned call
  cases tilde
  case' true =>
    obtain ⟨touching,_,call⟩ := returned call
    cases touching
    case true =>
      obtain ⟨⟨_,_⟩,marks,call⟩ := returned call
      obtain ⟨_,rfl⟩ := tildes marks
      obtain ⟨has,_,call⟩ := returned call
      cases has
      case' true =>
        obtain ⟨same,_,call⟩ := returned call
        cases same
        case true =>
          obtain ⟨_,_,call⟩ := returned call
          obtain ⟨⟨_,_⟩,_,call⟩ := returned call
          obtain ⟨_,_,call⟩ := returned call
          obtain ⟨⟨_,_⟩,read,call⟩ := returned call
          cases Result.ok_injective call
          exact .inr ⟨_,_,_,_,_,_,rfl,read⟩
      all_goals
        obtain ⟨_,_,call⟩ := returned call
        obtain ⟨_,_,call⟩ := returned call
        obtain ⟨_,_,call⟩ := returned call
        cases Result.ok_injective call
        exact .inl ⟨_,rfl,rfl⟩
  all_goals
    obtain ⟨has,_,call⟩ := returned call
    cases has
    case true =>
      obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,read,call⟩ := returned call
      cases Result.ok_injective call
      exact .inr ⟨_,_,_,_,_,_,rfl,read⟩
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    split at call
    · obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      exact .inl ⟨_,rfl,rfl⟩
    cases Result.ok_injective call
    exact .inl ⟨_,rfl,rfl⟩

end SourceDotFallback

/-- Reading the name after a dot only appends to the node table. The
pending actions, the declarations, the register and the earlier roots
stay as they were, also when there is no name. A returned name is one
more root and goes in front of the earlier ones. The reader may have
stopped or reported errors, before this step or in it. -/
theorem source_dot_fallback {p q : Parser} {dot : lexer.Token}
    {o : Option (source.Span × raw.Node)} {xs : List Job}
    (prior : Frontier p.tree xs)
    (call : grammar.Parser.dot_name p dot = .ok (o,q)) :
    q.stack = p.stack ∧ q.declarations = p.declarations ∧ q.result = p.result ∧
    q.tree = {p.tree with nodes := q.tree.nodes} ∧ p.tree.nodes.val <+: q.tree.nodes.val ∧
    Frontier q.tree xs ∧
    ∀ x k, o = some (x,k) → Frontier q.tree (.row k :: xs) := by
  rcases SourceDotFallback.paths call with ⟨_,rfl,rfl⟩ | ⟨_,_,_,_,_,_,rfl,read⟩
  · exact ⟨rfl,rfl,rfl,rfl,List.prefix_rfl,prior,by simp⟩
  obtain ⟨stack,declared,result,frame,nodes,root⟩ := SourceDotFallback.reference read prior
  refine ⟨stack,declared,result,frame,nodes,Frontier.discard (ys := [.row _]) root,?_⟩
  rintro _ _ ⟨⟩
  exact root

end RustM4.SourceAdmission
