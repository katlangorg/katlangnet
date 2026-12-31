import Proofs.M4.SourceFrontierOperand

/-! A primary recovers first when it must. Both copies of its token
dispatch then run one continuation on the parser reached so far.
Names and delimiters are left to their own parsers. `not` schedules
its operand after the reader has moved, and so does a star that has
one. Every other return appends one expression without operands. It
joins the pending roots and takes none of them. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel parser SourceImage.Discovery SourceBranches.Expansion

namespace SourcePrimaryPaths

variable {u q : Parser} {r : reader.Reader} {t : lexer.Token} {f : raw.Form}

/-- The outcomes of the token dispatch on the parser `u` that it reads. -/
private def Paths (u q : Parser) : Prop :=
  grammar.Parser.name u = .ok q ∨
  expression.Parser.delimited u .Group = .ok q ∨
  expression.Parser.delimited u .Block = .ok q ∨
  expression.Parser.brackets u none = .ok q ∨
  (∃ r, expression.Parser.prefix_not {u with input := r} = .ok q) ∨
  (∃ r, Parser.expression {u with input := r} .Unary = .ok q) ∨
  (q.stack = u.stack ∧ q.declarations = u.declarations ∧
   q.tree = {u.tree with nodes := q.tree.nodes} ∧ u.tree.nodes.val <+: q.tree.nodes.val ∧
   ∃ k, q.result = some k ∧ ∀ xs : List Job,
     Frontier u.tree xs → Frontier q.tree (.row k :: xs))

/-- A literal or a placeholder becomes a live root of its own. -/
private theorem leaf {span chain} (free : SourceFormJobs.uses u.tree f = [])
    (call : expression.Parser.yield_node {u with input := r} f span chain = .ok q) :
    Paths u q := by
  rw [expression.Parser.yield_node] at call
  obtain ⟨⟨n,a⟩,emit,call⟩ := returned call
  cases Result.ok_injective call
  rw [raw.Tree.emit] at emit
  have front (xs : List Job) (prior : Frontier u.tree xs) : Frontier a (.row n :: xs) :=
    Frontier.push (by rw [free]; exact prior) emit
  rw [raw.Tree.push_expr] at emit
  obtain ⟨_,push,emit⟩ := returned emit
  cases Result.ok_injective emit
  exact .inr (.inr (.inr (.inr (.inr (.inr
    ⟨rfl,rfl,rfl,⟨_,(Host.pushedAny push).symm⟩,_,rfl,front⟩)))))

private theorem text {a : raw.Tree} (call : grammar.text_form t = .ok f) :
    SourceFormJobs.uses a f = [] := by
  rw [grammar.text_form] at call
  cases load : t.payload <;> rw [load] at call
  case Content => cases Result.ok_injective call; rfl
  all_goals simp at call

private theorem junk {issue} (call : grammar.Parser.junk u t issue = .ok q) : Paths u q := by
  rw [grammar.Parser.junk] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact leaf rfl call

private theorem unexpected (call : grammar.Parser.unexpected u t = .ok q) : Paths u q := by
  rw [grammar.Parser.unexpected] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact leaf rfl call

private theorem star (call : grammar.Parser.initial_star u t = .ok q) : Paths u q := by
  rw [grammar.Parser.initial_star] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨r,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨operand,_,call⟩ := returned call
  cases operand
  case' true =>
    obtain ⟨here,_,call⟩ := returned call
    cases here
    case true => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨r,call⟩)))))
  all_goals
    obtain ⟨_,_,call⟩ := returned call
    exact leaf rfl call

/-- One continuation serves a primary that needs no recovery and one
whose recovery left the operand to the dispatch. -/
private theorem dispatch : ∃ next : Parser → Result Parser,
    (∀ p, grammar.Parser.primary p = do
      let needs ← reader.Reader.primary_needs_recovery p.input
      if needs then
        let (done,u) ← grammar.Parser.recover_operand p
        if done then .ok u else next u
      else next p) ∧
    ∀ {u q}, next u = .ok q → Paths u q := by
  refine ⟨_,fun _ => rfl,?_⟩
  intro u q call
  obtain ⟨t,_,call⟩ := returned call
  cases kind : t.kind <;> rw [kind] at call
  case Number =>
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    cases load : t.payload <;> rw [load] at call
    case Number => exact leaf rfl call
    all_goals simp at call
  case StringLiteral =>
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨_,make,call⟩ := returned call
    exact leaf (text make) call
  case KeywordTrue | KeywordFalse =>
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    exact leaf rfl call
  case Identifier | Tilde => exact .inl call
  case LParen => exact .inr (.inl call)
  case LBrace => exact .inr (.inr (.inl call))
  case LBracket => exact .inr (.inr (.inr (.inl call)))
  case KeywordNot =>
    obtain ⟨_,_,call⟩ := returned call
    exact .inr (.inr (.inr (.inr (.inl ⟨_,call⟩))))
  case Star => exact star call
  case Equals =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    exact junk call
  case KeywordOpen | Semicolon | Colon => exact junk call
  all_goals exact unexpected call

end SourcePrimaryPaths

/-- A primary returns what recovery published or continues from `u`.
There it enters the parser of a name or a delimiter, schedules an
operand, or finishes a literal or placeholder as a new live root. -/
theorem source_primary_paths {p q : Parser} (call : grammar.Parser.primary p = .ok q) :
    grammar.Parser.recover_operand p = .ok (true,q) ∨
    ∃ u, (u = p ∨ grammar.Parser.recover_operand p = .ok (false,u)) ∧
      (grammar.Parser.name u = .ok q ∨
       expression.Parser.delimited u .Group = .ok q ∨
       expression.Parser.delimited u .Block = .ok q ∨
       expression.Parser.brackets u none = .ok q ∨
       (∃ r, expression.Parser.prefix_not {u with input := r} = .ok q) ∨
       (∃ r, Parser.expression {u with input := r} .Unary = .ok q) ∨
       (q.stack = u.stack ∧ q.declarations = u.declarations ∧
        q.tree = {u.tree with nodes := q.tree.nodes} ∧ u.tree.nodes.val <+: q.tree.nodes.val ∧
        ∃ k, q.result = some k ∧ ∀ xs : List Job,
          Frontier u.tree xs → Frontier q.tree (.row k :: xs))) := by
  obtain ⟨next,split,paths⟩ := SourcePrimaryPaths.dispatch
  rw [split] at call
  obtain ⟨needs,_,call⟩ := returned call
  cases needs
  case false => exact .inr ⟨p,.inl rfl,paths call⟩
  obtain ⟨⟨done,u⟩,recover,call⟩ := returned call
  cases done
  case true => cases Result.ok_injective call; exact .inl recover
  exact .inr ⟨u,.inr recover,paths call⟩

end RustM4.SourceAdmission
