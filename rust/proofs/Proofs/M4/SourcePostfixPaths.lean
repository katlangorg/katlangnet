import Proofs.M4.SourceFrontierOperand
import Proofs.M4.SourceRawPaths
import Proofs.M4.UseTerms

/-! A postfix step looks at one token. Most tokens end the chain of
postfix forms and change nothing. The others schedule one more postfix
step and hand the last result to a spread, an argument list, a bracket
or a dot. A retired colon first takes the spreads off that result, and a
misplaced Grace marker is only reported. Neither of them stores an
expression. The operand that is left takes the place of the result among
the live roots, and it reaches every body that the result reached. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel parser SourceImage.Discovery SourceBranches SourceBranches.Expansion

namespace SourcePostfixPaths

open Access.Root

variable {p q : Parser} {n : raw.Node}

/-- `k` can replace `n` as a live root, and it reaches every body that
`n` reaches. -/
private structure Carries (t : raw.Tree) (n k : raw.Node) : Prop where
  root : ∀ xs : List Job, Frontier t (.row n :: xs) → Frontier t (.row k :: xs)
  path : ∀ i, Contains t i (.row n) → Contains t i (.row k)

private theorem Carries.refl (t : raw.Tree) (n : raw.Node) : Carries t n n :=
  ⟨fun _ live => live,fun _ path => path⟩

/-- A spread requests its operand and nothing else. -/
private theorem Carries.spread {t : raw.Tree} {e : raw.Expr} {j k : raw.Node} {marker}
    (read : t.nodes.val[n.val]? = some e) (form : e.form = .Spread j marker)
    (next : Carries t j k) : Carries t n k := by
  refine ⟨fun xs live => next.root xs (live.spread read form),fun i path => next.path i ?_⟩
  cases path with
  | operand get hit below =>
    cases Option.some.inj (get.symm.trans read)
    rw [form] at hit
    cases List.mem_singleton.mp hit
    exact below

/-- Each turn of the loop goes from a spread to its operand. -/
private theorem strip (p : Parser) :
    ∀ n, Returns (Carries p.tree n) (expression.Parser.strip_spreads p n) := by
  unfold expression.Parser.strip_spreads
  apply expression.Parser.strip_spreads_loop.fixpoint_induct p
    (motive := fun loop => ∀ n, Returns (Carries p.tree n) (loop n))
  · frame_admissible
  intro loop ih n k run
  dsimp only at run
  obtain ⟨e,get,run⟩ := returned run
  cases form : e.form <;> rw [form] at run
  case Spread => exact .spread (ParserRoom.Blocks.read_node get) form (ih _ _ run)
  all_goals cases Result.ok_injective run; exact .refl _ _

/-- Scheduling a step changes only the stack. -/
private theorem scheduled {step} (run : Parser.expression p step = .ok q) :
    ∃ s, q = {p with stack := s} := by
  rw [Parser.expression] at run
  obtain ⟨s,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨s,rfl⟩

/-- The loop over Grace markers returns every field except the reader
as it was. -/
private abbrev Marks (p : Parser) :=
  Returns (fun (out : reader.Reader × raw.Tree × alloc.vec.Vec decimal.Magnitude ×
      declarations.Declarations × katlang_kernel.parser.Stack × Option raw.Node × grammar.Run) =>
    ∃ r x, out = (r,p.tree,p.numbers,p.declarations,p.stack,p.result,x))

private theorem marks : ∀ p x, Marks p (grammar.Parser.tildes_loop p x) := by
  apply grammar.Parser.tildes_loop.fixpoint_induct
    (motive := fun loop => ∀ p x, Marks p (loop p x))
  · frame_admissible
  intro loop ih p x out run
  dsimp only at run
  obtain ⟨tilde,_,run⟩ := returned run
  cases tilde
  · cases Result.ok_injective run; exact ⟨_,_,rfl⟩
  obtain ⟨same,_,run⟩ := returned run
  cases same
  · cases Result.ok_injective run; exact ⟨_,_,rfl⟩
  obtain ⟨⟨_,r⟩,_,run⟩ := returned run
  obtain ⟨y,_,run⟩ := returned run
  exact ih {p with input := r} y out run

/-- Rejecting a run of Grace markers changes only the reader. -/
private theorem rejected (run : grammar.Parser.reject_grace p = .ok q) :
    ∃ r, q = {p with input := r} := by
  rw [grammar.Parser.reject_grace] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,count,run⟩ := returned run
  rw [grammar.Parser.tildes] at count
  obtain ⟨_,loop,count⟩ := returned count
  obtain ⟨_,_,rfl⟩ := marks _ _ _ loop
  cases Result.ok_injective count
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨_,rfl⟩

end SourcePostfixPaths

open SourcePostfixPaths

/-- Every return of a postfix step. Either nothing changed, or the
parser `u` waits for one more postfix step and the last result `n` goes
on from there. For a star, an argument list, a bracket and a dot, the
call that returned `q` is named and left to its own proof. A retired
colon and a misplaced Grace marker keep the tree and the declarations.
There `k` takes over the root and the paths of `n`, and a marker keeps
`n` itself. The new result is `k`, or `k` waits as the receiver of a
retired selection whose selector is parsed next. Nothing is assumed about
the input, so the reader may already have stopped. -/
theorem source_postfix_paths {p q : Parser} (call : expression.Parser.postfix p = .ok q) :
    q = p ∨
    ∃ (n : raw.Node) (u : Parser), p.result = some n ∧
      Parser.expression p .Postfix = .ok u ∧
      (expression.Parser.postfix_spread u n = .ok q ∨
       expression.Parser.arguments u (.Call n) = .ok q ∨
       expression.Parser.brackets u (some n) = .ok q ∨
       (∃ r dot, expression.Parser.dot {u with input := r} n dot = .ok q) ∨
       (q.tree = u.tree ∧ q.declarations = u.declarations ∧
         ∃ k, (∀ xs : List Job,
           Frontier u.tree (.row n :: xs) → Frontier u.tree (.row k :: xs)) ∧
           (∀ i, Contains u.tree i (.row n) → Contains u.tree i (.row k)) ∧
           ((q.stack = u.stack ∧ q.result = some k) ∨
             ∃ r v, Parser.expression {u with input := r} (.Retired k p.input.at) = .ok v ∧
               Parser.expression v .Primary = .ok q))) := by
  rw [expression.Parser.postfix] at call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  case isFalse => exact .inl (Result.ok_injective call).symm
  obtain ⟨t,_,call⟩ := returned call
  obtain ⟨n,read,call⟩ := returned call
  have last := ParserRoom.Uses.Expr.last_result read
  cases kind : t.kind <;> rw [kind] at call
  case Star =>
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · obtain ⟨u,push,call⟩ := returned call
      exact .inr ⟨n,u,last,push,.inl call⟩
    exact .inl (Result.ok_injective call).symm
  case LParen | LBrace =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · obtain ⟨u,push,call⟩ := returned call
      exact .inr ⟨n,u,last,push,.inr (.inl call)⟩
    exact .inl (Result.ok_injective call).symm
  case LBracket =>
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · exact .inl (Result.ok_injective call).symm
    obtain ⟨u,push,call⟩ := returned call
    exact .inr ⟨n,u,last,push,.inr (.inr (.inl call))⟩
  case Dot =>
    obtain ⟨u,push,call⟩ := returned call
    obtain ⟨⟨_,r⟩,_,call⟩ := returned call
    exact .inr ⟨n,u,last,push,.inr (.inr (.inr (.inl ⟨r,t,call⟩)))⟩
  case Tilde =>
    obtain ⟨u,push,call⟩ := returned call
    obtain ⟨_,rfl⟩ := rejected call
    obtain ⟨_,rfl⟩ := scheduled push
    exact .inr ⟨n,_,last,push,.inr (.inr (.inr (.inr
      ⟨rfl,rfl,n,fun _ live => live,fun _ path => path,.inl ⟨rfl,last⟩⟩)))⟩
  case Colon =>
    obtain ⟨u,push,call⟩ := returned call
    refine .inr ⟨n,u,last,push,.inr (.inr (.inr (.inr ?_)))⟩
    obtain ⟨⟨_,r⟩,_,call⟩ := returned call
    obtain ⟨k,peel,call⟩ := returned call
    obtain ⟨root,path⟩ := strip {u with input := r} _ _ peel
    obtain ⟨_,_,call⟩ := returned call
    split at call
    case' isTrue =>
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      split at call
      · obtain ⟨_,plan,call⟩ := returned call
        obtain ⟨_,rfl⟩ := scheduled plan
        obtain ⟨_,rfl⟩ := scheduled call
        exact ⟨rfl,rfl,k,root,path,.inr ⟨r,_,plan,call⟩⟩
    all_goals
      obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      exact ⟨rfl,rfl,k,root,path,.inl ⟨rfl,rfl⟩⟩
  all_goals exact .inl (Result.ok_injective call).symm

end RustM4.SourceAdmission
