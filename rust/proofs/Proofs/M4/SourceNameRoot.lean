import Proofs.M4.SourceFrontierOperand

/-! A name in a primary expression becomes the newest live root. The
reference is stored first and uses no other node. Attached markers
wrap it in a second node, which retires the reference and is live in
its place. Markers without a name leave a placeholder, which has no
operands either. In every case the older roots stay as they were. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel parser SourceImage.Discovery SourceBranches.Expansion

namespace SourceNameRoot

open Access.Root

variable {a b c : raw.Tree} {p q u : Parser} {n : raw.Node} {xs : List Job}

/-- Nodes are added at the end, and the other tables stay the same. -/
private structure Grows (a b : raw.Tree) : Prop where
  rest : b = {a with nodes := b.nodes}
  front : a.nodes.val <+: b.nodes.val

private theorem Grows.trans (one : Grows a b) (two : Grows b c) : Grows a c :=
  ⟨two.rest.trans (congrArg (fun t : raw.Tree => {t with nodes := c.nodes}) one.rest),
    one.front.trans two.front⟩

/-- A new node replaces its operands at the front of the live roots. -/
private theorem emitted {f : raw.Form} {span depth}
    (call : raw.Tree.emit a f span depth = .ok (n,b)) :
    Grows a b ∧
      ∀ xs, Frontier a (SourceFormJobs.uses a f ++ xs) → Frontier b (.row n :: xs) := by
  rw [raw.Tree.emit] at call
  refine ⟨?_,fun _ prior => Frontier.push (e := ⟨f,span,span,depth⟩) prior call⟩
  rw [raw.Tree.push_expr] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨rfl,_,(Host.pushedAny push).symm⟩

/-- Reading a token or reporting a problem changes only the input. -/
private def Same (p q : Parser) :=
  q.tree = p.tree ∧ q.declarations = p.declarations ∧ q.stack = p.stack

private theorem Same.trans (one : Same p u) (two : Same u q) : Same p q :=
  ⟨two.1.trans one.1,two.2.1.trans one.2.1,two.2.2.trans one.2.2⟩

/-- The marker loop returns the parser field by field. -/
private abbrev Tildes (p : Parser) :=
  Returns (fun (out : reader.Reader × raw.Tree × alloc.vec.Vec decimal.Magnitude ×
      declarations.Declarations × parser.Stack × Option raw.Node × grammar.Run) =>
    out.2.1 = p.tree ∧ out.2.2.2.1 = p.declarations ∧ out.2.2.2.2.1 = p.stack)

private theorem tildes_loop : ∀ p x, Tildes p (grammar.Parser.tildes_loop p x) := by
  apply grammar.Parser.tildes_loop.fixpoint_induct
    (motive := fun loop => ∀ p x, Tildes p (loop p x))
  · frame_admissible
  intro loop ih p x out run
  dsimp only at run
  obtain ⟨tilde,_,run⟩ := returned run
  cases tilde
  · cases Result.ok_injective run;exact ⟨rfl,rfl,rfl⟩
  obtain ⟨same,_,run⟩ := returned run
  cases same
  · cases Result.ok_injective run;exact ⟨rfl,rfl,rfl⟩
  obtain ⟨⟨_,r⟩,_,run⟩ := returned run
  obtain ⟨y,_,run⟩ := returned run
  exact ih {p with input := r} y out run

private theorem tildes {input first run}
    (call : grammar.Parser.tildes {p with input} first = .ok (run,q)) : Same p q := by
  rw [grammar.Parser.tildes] at call
  obtain ⟨⟨_,_,_,_,_,_,_⟩,loop,call⟩ := returned call
  cases Result.ok_injective call
  exact tildes_loop _ _ _ loop

/-- The register holds one more live root above the older ones. -/
private structure Supplies (p q : Parser) (xs : List Job) : Prop where
  stack : q.stack = p.stack
  tables : q.declarations = p.declarations
  tree : Grows p.tree q.tree
  root : ∃ k, q.result = some k ∧ Frontier q.tree (.row k :: xs)

private theorem placeholder {input span}
    (call : expression.Parser.placeholder {u with input} span = .ok q)
    (same : Same p u) (prior : Frontier p.tree xs) : Supplies p q xs := by
  obtain ⟨tree,tables,stack⟩ := same
  rw [expression.Parser.placeholder,expression.Parser.yield_node,tree] at call
  obtain ⟨⟨_,_⟩,make,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨grown,root⟩ := emitted make
  exact ⟨stack,tables,grown,_,rfl,root _ prior⟩

/-- Without attached markers the bare reference stays the root. Attached
markers, before or after the name, store the wrapper over it. -/
private theorem reference {token grace span attached}
    (call : grammar.Parser.reference u token grace span attached = .ok (n,q))
    (same : Same p u) (prior : Frontier p.tree xs) :
    Supplies p {q with result := some n} xs := by
  obtain ⟨tree,tables,stack⟩ := same
  rw [grammar.Parser.reference,tree] at call
  obtain ⟨⟨_,_⟩,make,call⟩ := returned call
  obtain ⟨one,bare⟩ := emitted make
  cases attached
  case' false => obtain ⟨_,_,call⟩ := returned call
  case' true =>
    simp only [↓reduceIte] at call
    split at call
    case' isFalse => split at call
  all_goals
    first
    | (cases Result.ok_injective call
       exact ⟨stack,tables,one,_,rfl,bare _ prior⟩)
    | (obtain ⟨⟨_,_⟩,wrap,call⟩ := returned call
       cases Result.ok_injective call
       obtain ⟨two,outer⟩ := emitted wrap
       exact ⟨stack,tables,one.trans two,_,rfl,outer _ (bare _ prior)⟩)

end SourceNameRoot

open SourceNameRoot

/-- Every return from `name` puts a new live root above the older ones.
Attached Grace markers make it the wrapper, not the reference below it.
A reported problem, such as a missing name, still leaves a root, so the
theorem assumes nothing about the journal or the tokens. The waiting
actions, the declarations and every older node are unchanged. -/
theorem source_name_root {p q : Parser} {xs : List Job}
    (prior : Frontier p.tree xs)
    (call : grammar.Parser.name p = .ok q) :
    q.stack = p.stack ∧ q.declarations = p.declarations ∧
    q.tree = {p.tree with nodes := q.tree.nodes} ∧ p.tree.nodes.val <+: q.tree.nodes.val ∧
    ∃ k, q.result = some k ∧ Frontier q.tree (.row k :: xs) := by
  suffices done : Supplies p q xs from
    ⟨done.stack,done.tables,done.tree.rest,done.tree.front,done.root⟩
  rw [grammar.Parser.name] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨marked,_,call⟩ := returned call
  cases marked
  case' false =>
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    have start : Same p p := ⟨rfl,rfl,rfl⟩
  case' true =>
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,marks,call⟩ := returned call
    have start : Same p _ := tildes marks
    obtain ⟨_,_,call⟩ := returned call
    split at call
    case' isTrue =>
      obtain ⟨_,_,call⟩ := returned call
      split at call
      case' isTrue =>
        obtain ⟨_,_,call⟩ := returned call
        obtain ⟨_,_,call⟩ := returned call
        obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    case isTrue.isFalse | isFalse =>
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      exact placeholder call start prior
  all_goals
    obtain ⟨⟨_,u⟩,marks,call⟩ := returned call
    obtain ⟨v,adjust,call⟩ := returned call
    have after : Same p u := start.trans (tildes marks)
    have ready : Same p v := by
      split at adjust
      · cases Result.ok_injective adjust;exact after
      obtain ⟨_,_,adjust⟩ := returned adjust
      cases Result.ok_injective adjust
      exact after
    obtain ⟨_,_,call⟩ := returned call
    try split at call
    all_goals
      obtain ⟨⟨_,_⟩,read,call⟩ := returned call
      cases Result.ok_injective call
      exact reference read ready prior

end RustM4.SourceAdmission
