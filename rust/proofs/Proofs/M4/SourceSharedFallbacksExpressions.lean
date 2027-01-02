import Proofs.M4.UseSpelling
import Proofs.M4.SourceSharedFallbacksEdits

/-! Only the name after a dot needs care in an expression step. It is stored
when its receiver is known, before any other dot can lead to it, so the
choice for it is still free. The dot itself follows now or after its
arguments. -/

namespace RustM4.Configured.SourceSharedFallbacks

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedComparison (State)

variable {a : raw.Tree} {s : katlang_kernel.parser.Stack} {p : Parser} {h : Cell} {α β γ : Type}

private theorem scope {id place} :
    Stays h (declarations.Parser.scope p id place) p.tree p.stack := by
  unfold declarations.Parser.scope
  shared_walk []

private theorem begin_block {id} :
    Stays h (declarations.Parser.start_block p id) p.tree p.stack := scope

private theorem begin_group {id} :
    Stays h (declarations.Parser.start_parentheses p id) p.tree p.stack := scope

/-! ## Names -/

private theorem tildes {first} : Stays h (grammar.Parser.tildes p first) p.tree p.stack := by
  rintro ⟨_,q⟩ call
  have keep := ParserRoom.Uses.Expr.tildes call
  change Moves h p.tree p.stack q.tree q.stack
  rw [keep.tree,keep.stack]
  exact id

/-- A name is one new expression, or two when a Grace mark is attached to it. -/
private theorem named {token grace span attached} {f : raw.Node} {q : Parser}
    (call : grammar.Parser.reference p token grace span attached = .ok (f,q)) :
    q.stack = p.stack ∧ ∃ t, Naming (forms p.tree) t ∧ forms q.tree = forms p.tree ++ t ∧
      f.val < (forms q.tree).length ∧ bare (forms q.tree) f.val = (forms p.tree).length := by
  unfold grammar.Parser.reference at call
  obtain ⟨⟨i,b⟩,make,call⟩ := returned call
  obtain ⟨place,cells⟩ := emitted make
  cases attached
  case' false => obtain ⟨_,_,call⟩ := returned call
  case' true =>
    simp only [↓reduceIte] at call
    split at call
    case' isFalse => split at call
  all_goals
    first
    | (cases Result.ok_injective call
       exact ⟨rfl,_,.inl rfl,cells,by simp [cells,place],by simp [bare,cells,place,ofForm]⟩)
    | (obtain ⟨⟨_,_⟩,wrap,call⟩ := returned call
       obtain ⟨last,more⟩ := emitted wrap
       cases Result.ok_injective call
       rw [cells,List.append_assoc] at more
       rw [cells] at last
       refine ⟨rfl,_,.inr rfl,by rw [more,← place]; rfl,?_,?_⟩ <;> rw [more,last]
       · simp
       simp [bare,ofForm,place])

private theorem reference {token grace span attached} :
    Stays h (grammar.Parser.reference p token grace span attached) p.tree p.stack := by
  rintro ⟨_,q⟩ call old
  obtain ⟨stack,_,new,cells,_⟩ := named call
  change Held h q.tree q.stack
  rw [stack]
  exact old.grow cells fun _ _ _ => new.sound

/-- What the parser knows after the name of a dot. The name can follow every
stored receiver. -/
private def Free (a : raw.Tree) (s : katlang_kernel.parser.Stack)
    (r : Option (source.Span × raw.Node) × Parser) : Prop :=
  match r.1 with
  | none => Moves .other a s r.2.tree r.2.stack
  | some y => ∀ m < (forms r.2.tree).length, Held .other a s →
      Held (.dot m y.2.val) r.2.tree r.2.stack

private theorem then_reference {token grace span attached} {loc : source.Span} :
    Returns (Free p.tree p.stack) (Aeneas.Std.bind
      (grammar.Parser.reference p token grace span attached)
      (Aeneas.Std.uncurry fun f q => .ok (some (loc,f),q))) := by
  intro r call
  obtain ⟨⟨f,q⟩,step,rest⟩ := returned call
  cases Result.ok_injective rest
  obtain ⟨stack,t,new,cells,low,key⟩ := named step
  rintro m stored ⟨K,xs,fine,jobs,all⟩
  obtain ⟨L,more,later,own⟩ := fine.name new m
  refine ⟨L,xs,cells ▸ more,stack ▸ jobs,fun x mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · refine ⟨stored,low,?_⟩
    change _ = L (bare (forms q.tree) f.val)
    rw [key,own,cells]
  change Sound L (forms q.tree) x
  rw [cells]
  exact later x (all x (List.mem_cons_of_mem _ mem))

private theorem then_any {P : β → Prop} {m : Result α} {k : α → Result β}
    (tail : ∀ x, Returns P (k x)) : Returns P (Aeneas.Std.bind m k) := by
  intro r call
  obtain ⟨x,_,rest⟩ := returned call
  exact tail x r rest

private theorem then_both {P : β → Prop} {m : Result (α × γ)} {k : α → γ → Result β}
    (tail : ∀ x y, Returns P (k x y)) :
    Returns P (Aeneas.Std.bind m (Aeneas.Std.uncurry k)) := then_any fun ⟨x,y⟩ => tail x y

private theorem then_tildes {first}
    {k : grammar.Run → Parser → Result (Option (source.Span × raw.Node) × Parser)}
    (tail : ∀ x q, Returns (Free q.tree q.stack) (k x q)) :
    Returns (Free p.tree p.stack)
      (Aeneas.Std.bind (grammar.Parser.tildes p first) (Aeneas.Std.uncurry k)) := by
  intro r call
  obtain ⟨⟨x,q⟩,step,rest⟩ := returned call
  have keep := ParserRoom.Uses.Expr.tildes step
  exact keep.tree ▸ keep.stack ▸ tail x q r rest

private theorem nameless {q : Parser} (tree : q.tree = a) (stack : q.stack = s) :
    Returns (Free a s) (.ok (none,q)) := by
  intro r call
  cases Result.ok_injective call
  subst tree stack
  exact fun old => old

private theorem dot_name {token} :
    Returns (Free p.tree p.stack) (grammar.Parser.dot_name p token) := by
  unfold grammar.Parser.dot_name
  repeat' first
    | exact then_reference
    | exact nameless rfl rfl
    | refine then_tildes fun _ _ => ?_
    | refine then_both fun _ _ => ?_
    | refine then_any fun _ => ?_
    | split
    | dsimp only

/-- The receiver is read after the name, so it is stored. -/
private theorem then_name {token} {n : raw.Node}
    {k : Option (source.Span × raw.Node) → Parser → Result Parser}
    {u : source.Span → raw.Node → Parser → raw.Expr → Result Parser}
    (none : ∀ q, k none q = .ok q)
    (some : ∀ l f q, k (some (l,f)) q = Aeneas.Std.bind (raw.Tree.expr q.tree n) (u l f q))
    (tail : ∀ l f q e, Stays (.dot n.val f.val) (u l f q e) q.tree q.stack) :
    Stays .other (Aeneas.Std.bind (grammar.Parser.dot_name p token) (Aeneas.Std.uncurry k))
      p.tree p.stack := by
  intro r call old
  obtain ⟨⟨o,q⟩,step,rest⟩ := returned call
  have free := dot_name _ step
  cases o with
  | none =>
    cases Result.ok_injective ((none q).symm.trans rest)
    exact free old
  | some y =>
    obtain ⟨e,read,rest⟩ := returned ((some _ _ q).symm.trans rest)
    have low : n.val < (forms q.tree).length := by
      have := (List.getElem?_eq_some_iff.mp (SourceScheduledResolution.Aside.read read)).choose
      simpa [forms] using this
    exact (tail _ _ _ _ r rest (free _ low old)).drop

private theorem then_choice [State β] {b : Bool} {x y : α} {k : α → Result β}
    (left : Stays h (k x) a s) (right : Stays h (k y) a s) :
    Stays h (Aeneas.Std.bind (if b then .ok x else .ok y) k) a s := by
  cases b
  · rwa [ite_eq_right Bool.false_ne_true,bind_ok]
  rwa [ite_eq_left rfl,bind_ok]

/-! ## Tokens -/

private theorem placeholder {span} :
    Stays h (expression.Parser.placeholder p span) p.tree p.stack := by
  unfold expression.Parser.placeholder
  shared_walk [yield_node]

private theorem after_token {token} :
    Stays h (expression.Parser.after_token p token) p.tree p.stack := by
  unfold expression.Parser.after_token
  shared_walk [placeholder]

private theorem delimited {what} (fits : Fits h (waiting what)) :
    Stays h (expression.Parser.delimited p what) p.tree p.stack := by
  unfold expression.Parser.delimited
  shared_walk [begin_block,begin_group]

private theorem brackets {lhs} : Stays h (expression.Parser.brackets p lhs) p.tree p.stack := by
  unfold expression.Parser.brackets
  shared_walk []

private theorem prefix_not : Stays h (expression.Parser.prefix_not p) p.tree p.stack := by
  unfold expression.Parser.prefix_not
  shared_walk []

private theorem junk {t issue} : Stays h (grammar.Parser.junk p t issue) p.tree p.stack := by
  unfold grammar.Parser.junk
  shared_walk [placeholder]

private theorem unexpected {t} : Stays h (grammar.Parser.unexpected p t) p.tree p.stack := by
  unfold grammar.Parser.unexpected
  shared_walk [placeholder]

private theorem initial_star {t} : Stays h (grammar.Parser.initial_star p t) p.tree p.stack := by
  unfold grammar.Parser.initial_star
  shared_walk [placeholder]

private theorem identifier : Stays h (grammar.Parser.name p) p.tree p.stack := by
  unfold grammar.Parser.name
  shared_walk [tildes,reference,placeholder]

private theorem recover_operand :
    Stays h (grammar.Parser.recover_operand p) p.tree p.stack := by
  unfold grammar.Parser.recover_operand
  shared_walk [placeholder,after_token]

private theorem primary : Stays h (grammar.Parser.primary p) p.tree p.stack := by
  unfold grammar.Parser.primary
  shared_walk [recover_operand,then_text,yield_node,identifier,initial_star,prefix_not,
    delimited,brackets,junk,unexpected]

/-! ## Operators -/

private theorem level : Stays h (expression.Parser.level p) p.tree p.stack := by
  unfold expression.Parser.level
  shared_walk []

private theorem power : Stays h (expression.Parser.power p) p.tree p.stack := by
  unfold expression.Parser.power
  shared_walk []

private theorem operand {n issue} :
    Stays h (expression.Parser.operand p n issue) p.tree p.stack := by
  unfold expression.Parser.operand
  shared_walk []

private theorem negate {op} : Stays h (expression.Parser.negate p op) p.tree p.stack := by
  unfold expression.Parser.negate
  shared_walk [operand,yield_node]

private theorem unary : Stays h (expression.Parser.unary p) p.tree p.stack := by
  unfold expression.Parser.unary
  shared_walk [level,placeholder,after_token,negate]

private theorem operators {min} :
    Stays h (expression.Parser.operators p min) p.tree p.stack := by
  unfold expression.Parser.operators
  shared_walk []

private theorem begin_expression {min} :
    Stays h (expression.Parser.begin_expression p min) p.tree p.stack := by
  unfold expression.Parser.begin_expression
  shared_walk [level,prefix_not]

private theorem more {out lines} :
    Stays h (expression.Parser.more p out lines) p.tree p.stack := by
  rw [expression.Parser.more.eq_def]
  shared_walk []

private theorem chained {form left child op} (fits : Fits h (ofForm form)) :
    Stays h (expression.Parser.chained p form left child op) p.tree p.stack := by
  unfold expression.Parser.chained
  shared_walk [yield_node]

private theorem binary {left op} :
    Stays h (expression.Parser.binary p left op) p.tree p.stack := by
  unfold expression.Parser.binary
  shared_walk [operand,chained]

private theorem comparison {n chain depth op} :
    Stays h (expression.Parser.comparison p n chain depth op) p.tree p.stack := by
  unfold expression.Parser.comparison
  shared_walk [operand,chained]

/-! ## Calls and postfix forms -/

private theorem complete_call {supply args opening} (fits : Fits h (supplied supply)) :
    Stays h (expression.Parser.complete_call p supply args opening) p.tree p.stack := by
  rw [expression.Parser.complete_call.eq_def]
  cases supply <;> dsimp only <;> shared_walk [chained]

private theorem close_brackets {lhs items start} :
    Stays h (expression.Parser.close_brackets p lhs items start) p.tree p.stack := by
  rw [expression.Parser.close_brackets.eq_def]
  shared_walk [chained,yield_node]

private theorem close_body {what id start} (fits : Fits h (waiting what)) :
    Stays h (expression.Parser.close_body p what id start) p.tree p.stack := by
  rw [expression.Parser.close_body.eq_def]
  cases what <;> shared_walk [complete_call,yield_node]

private theorem retired {n start} :
    Stays h (expression.Parser.retired p n start) p.tree p.stack := by
  unfold expression.Parser.retired
  shared_walk [chained]

private theorem reject_grace : Stays h (grammar.Parser.reject_grace p) p.tree p.stack := by
  unfold grammar.Parser.reject_grace
  shared_walk [tildes]

private theorem postfix_spread {n} :
    Stays h (expression.Parser.postfix_spread p n) p.tree p.stack := by
  unfold expression.Parser.postfix_spread
  shared_walk [chained]

private theorem arguments {supply} (fits : Fits h (supplied supply)) :
    Stays h (expression.Parser.arguments p supply) p.tree p.stack := by
  unfold expression.Parser.arguments
  shared_walk [delimited]

private theorem dot {receiver token} :
    Stays .other (expression.Parser.dot p receiver token) p.tree p.stack := by
  unfold expression.Parser.dot
  repeat' first
    | refine then_name (fun _ => rfl) (fun _ _ _ => rfl) fun _ _ _ _ =>
        then_skip fun _ => then_choice ?_ ?_
    | with_reducible apply arguments
    | with_reducible apply complete_call
    | shared_step

private theorem postfix_step :
    Stays .other (expression.Parser.postfix p) p.tree p.stack := by
  unfold expression.Parser.postfix
  shared_walk [postfix_spread,arguments,brackets,dot,reject_grace]

/-- The step that reads arguments stores the dot that it kept. -/
theorem expressions {x} : Stays (awaited (.Expr x)) (expression.Parser.parse_expression p x)
    p.tree p.stack := by
  rw [expression.Parser.parse_expression.eq_def]
  cases x with
  | List =>
    change Stays .other _ _ _
    shared_walk []
  | More => exact more
  | Expression => exact begin_expression
  | Operators => exact operators
  | Binary => exact binary
  | Compare => exact comparison
  | Unary => exact unary
  | Negate => exact negate
  | Power => exact power
  | Postfix => exact postfix_step
  | Primary => exact primary
  | Body => exact close_body (.inr rfl)
  | Brackets => exact close_brackets
  | Retired => exact retired

end RustM4.Configured.SourceSharedFallbacks
