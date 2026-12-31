import Proofs.M4.SourceOwnedOpenEdits

/-! An expression step creates lists for brackets, new scopes and
rewritten calls. Each one has a place by the end of the step. Recovery,
placeholders, retired forms and refused chains are included. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedOpen

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

variable {a : raw.Tree} {s : katlang_kernel.parser.Stack} {p : Parser} {i : raw.Bundle}
  {ds : List raw.Body} {gs : List raw.Bundle}

/-! ## Delimiters -/

private theorem new_scope {id place} :
    Stays (id :: ds) gs [] (declarations.Parser.scope p id place) p.tree p.stack := by
  unfold declarations.Parser.scope
  owned_walk []

private theorem begin_block {id} :
    Stays (id :: ds) gs [] (declarations.Parser.start_block p id) p.tree p.stack := new_scope

private theorem begin_group {id} :
    Stays (id :: ds) gs [] (declarations.Parser.start_parentheses p id) p.tree p.stack := new_scope

private theorem delimited {what} :
    Stays ds gs [] (expression.Parser.delimited p what) p.tree p.stack := by
  unfold expression.Parser.delimited
  owned_walk [then_enter,begin_block,begin_group]

private theorem brackets {lhs} :
    Stays ds gs [] (expression.Parser.brackets p lhs) p.tree p.stack := by
  unfold expression.Parser.brackets
  refine then_drop fun _ _ => then_drop fun _ _ => ?_
  split
  · refine then_bundle fun _ _ => then_spent (first := hold_items) (tail := fun _ => ?_)
    owned_walk []
  owned_walk []

/-! ## Tokens -/

private theorem tildes_loop : ∀ (p : Parser) x,
    Stays ds gs [] (grammar.Parser.tildes_loop p x) p.tree p.stack := by
  apply grammar.Parser.tildes_loop.fixpoint_induct
    (motive := fun loop => ∀ (p : Parser) x, Stays ds gs [] (loop p x) p.tree p.stack)
  · frame_admissible
  intro loop ih p x
  dsimp only
  owned_walk [ih]

private theorem tildes {first} :
    Stays ds gs [] (grammar.Parser.tildes p first) p.tree p.stack := by
  unfold grammar.Parser.tildes
  owned_walk [tildes_loop]

private theorem placeholder {span} :
    Stays ds gs [] (expression.Parser.placeholder p span) p.tree p.stack := by
  unfold expression.Parser.placeholder
  owned_walk [yield_node]

private theorem reference {token grace span attached} :
    Stays ds gs [] (grammar.Parser.reference p token grace span attached) p.tree p.stack := by
  unfold grammar.Parser.reference
  owned_walk []

private theorem after_token {token} :
    Stays ds gs [] (expression.Parser.after_token p token) p.tree p.stack := by
  unfold expression.Parser.after_token
  owned_walk [placeholder]

private theorem prefix_not :
    Stays ds gs [] (expression.Parser.prefix_not p) p.tree p.stack := by
  unfold expression.Parser.prefix_not
  owned_walk []

private theorem junk {t issue} :
    Stays ds gs [] (grammar.Parser.junk p t issue) p.tree p.stack := by
  unfold grammar.Parser.junk
  owned_walk [placeholder]

private theorem unexpected {t} :
    Stays ds gs [] (grammar.Parser.unexpected p t) p.tree p.stack := by
  unfold grammar.Parser.unexpected
  owned_walk [placeholder]

private theorem initial_star {t} :
    Stays ds gs [] (grammar.Parser.initial_star p t) p.tree p.stack := by
  unfold grammar.Parser.initial_star
  owned_walk [placeholder]

private theorem identifier : Stays ds gs [] (grammar.Parser.name p) p.tree p.stack := by
  unfold grammar.Parser.name
  owned_walk [tildes,reference,placeholder]

private theorem recover_operand :
    Stays ds gs [] (grammar.Parser.recover_operand p) p.tree p.stack := by
  unfold grammar.Parser.recover_operand
  owned_walk [placeholder,after_token]

private theorem primary : Stays ds gs [] (grammar.Parser.primary p) p.tree p.stack := by
  unfold grammar.Parser.primary
  owned_walk [recover_operand,then_text,yield_node,identifier,initial_star,prefix_not,
    delimited,brackets,junk,unexpected]

/-! ## Operators -/

private theorem level : Stays ds gs [] (expression.Parser.level p) p.tree p.stack := by
  unfold expression.Parser.level
  owned_walk []

private theorem power : Stays ds gs [] (expression.Parser.power p) p.tree p.stack := by
  unfold expression.Parser.power
  owned_walk []

private theorem operand_node {n issue} :
    Stays ds gs [] (expression.Parser.operand p n issue) p.tree p.stack := by
  unfold expression.Parser.operand
  owned_walk []

private theorem negate {op} :
    Stays ds gs [] (expression.Parser.negate p op) p.tree p.stack := by
  unfold expression.Parser.negate
  owned_walk [operand_node,yield_node]

private theorem unary : Stays ds gs [] (expression.Parser.unary p) p.tree p.stack := by
  unfold expression.Parser.unary
  owned_walk [level,placeholder,after_token,negate]

private theorem operators {min} :
    Stays ds gs [] (expression.Parser.operators p min) p.tree p.stack := by
  unfold expression.Parser.operators
  owned_walk []

private theorem begin_expression {min} :
    Stays ds gs [] (expression.Parser.begin_expression p min) p.tree p.stack := by
  unfold expression.Parser.begin_expression
  owned_walk [level,prefix_not]

private theorem more {out lines} :
    Stays ds gs [] (expression.Parser.more p out lines) p.tree p.stack := by
  rw [expression.Parser.more.eq_def]
  owned_walk []

/-- A chain above the depth limit stops the reader before anything is stored. -/
private theorem chained {form left child op} (fine : Fine gs (operand form)) :
    Stays ds gs [] (expression.Parser.chained p form left child op) p.tree p.stack := by
  unfold expression.Parser.chained
  owned_walk [yield_node]

private theorem binary {left op} :
    Stays ds gs [] (expression.Parser.binary p left op) p.tree p.stack := by
  unfold expression.Parser.binary
  owned_walk [operand_node,chained]

private theorem new_links : Stays ds gs [] (raw.Tree.chain a) a s := by
  unfold raw.Tree.chain
  owned_walk []

private theorem link {id op n} : Stays ds gs [] (raw.Tree.link a id op n) a s := by
  unfold raw.Tree.link
  owned_walk []

private theorem comparison {n chain depth op} :
    Stays ds gs [] (expression.Parser.comparison p n chain depth op) p.tree p.stack := by
  unfold expression.Parser.comparison
  owned_walk [operand_node,new_links,link,chained]

/-! ## Calls and postfix forms -/

/-- A spread receiver and its arguments are copied into a new list. Any other
call takes the argument list itself. -/
private theorem complete_call {supply args opening} (fine : Fine gs args) :
    Stays ds gs [] (expression.Parser.complete_call p supply args opening) p.tree p.stack := by
  rw [expression.Parser.complete_call.eq_def]
  cases supply <;> cases args <;> owned_walk [chained]

private theorem close_brackets {lhs start} :
    Stays ds gs [i] (expression.Parser.close_brackets p lhs i start) p.tree p.stack := by
  rw [expression.Parser.close_brackets.eq_def]
  owned_walk [chained,yield_node]

/-- The arguments are a new list with one block, or the rows of the closed scope. -/
private theorem then_arguments {m : Result (raw.Tree × raw.Bundle)}
    {k : raw.Tree → raw.Bundle → Result Parser}
    (first : Returns (fun r => ∀ js, Held ds gs a s js → Held ds (r.2 :: gs) r.1 s js) m)
    (tail : ∀ t i, Stays ds (i :: gs) [] (k t i) t s) :
    Stays ds gs [] (Aeneas.Std.bind m (Aeneas.Std.uncurry k)) a s := by
  intro r call js h
  obtain ⟨⟨t,i⟩,step,rest⟩ := returned call
  obtain ⟨ys,stack,own,rest⟩ := tail t i r rest js (first _ step js h)
  exact ⟨ys,stack,own.less,rest⟩

private theorem close_body {what id start} :
    Stays ds gs [] (expression.Parser.close_body p what id start) p.tree p.stack := by
  rw [expression.Parser.close_body.eq_def]
  refine then_drop fun _ _ => then_skip fun _ => then_skip fun _ => then_skip fun _ => ?_
  cases what with
  | Arguments =>
    refine then_skip fun _ => then_arguments ?_ fun _ _ => complete_call fun _ e => ?_
    · rintro ⟨_,_⟩ call js h
      split at call
      · obtain ⟨⟨_,_⟩,node,call⟩ := returned call
        obtain ⟨⟨_,_⟩,make,call⟩ := returned call
        obtain ⟨_,add,call⟩ := returned call
        cases Result.ok_injective call
        have stored : Held ds gs _ p.stack js := emit (fun _ e => by cases e) _ node js h
        have fresh : Held ds gs _ p.stack (_ :: js) := stored.tree fun _ own => own.bundle make
        obtain ⟨xs,stack,own,rest⟩ := put _ add (_ :: js) fresh
        exact ⟨xs,stack,own.spend,rest⟩
      obtain ⟨v,read,call⟩ := returned call
      cases Result.ok_injective call
      obtain ⟨xs,stack,own,rest⟩ := h
      exact ⟨xs,stack,own.output (List.mem_of_getElem? (ParserRoom.Blocks.read_body read)),rest⟩
    cases e
    exact List.mem_cons_self
  | _ => owned_walk [complete_call,yield_node]

private theorem retired {n start} :
    Stays ds gs [] (expression.Parser.retired p n start) p.tree p.stack := by
  unfold expression.Parser.retired
  owned_walk [chained]

private theorem reject_grace :
    Stays ds gs [] (grammar.Parser.reject_grace p) p.tree p.stack := by
  unfold grammar.Parser.reject_grace
  owned_walk [tildes]

private theorem dot_name {token} :
    Stays ds gs [] (grammar.Parser.dot_name p token) p.tree p.stack := by
  unfold grammar.Parser.dot_name
  owned_walk [tildes,reference]

private theorem postfix_spread {n} :
    Stays ds gs [] (expression.Parser.postfix_spread p n) p.tree p.stack := by
  unfold expression.Parser.postfix_spread
  owned_walk [chained]

private theorem arguments {supply} :
    Stays ds gs [] (expression.Parser.arguments p supply) p.tree p.stack := by
  unfold expression.Parser.arguments
  owned_walk [delimited]

private theorem dot {receiver token} :
    Stays ds gs [] (expression.Parser.dot p receiver token) p.tree p.stack := by
  unfold expression.Parser.dot
  owned_walk [dot_name,arguments,complete_call]

private theorem postfix_step :
    Stays ds gs [] (expression.Parser.postfix p) p.tree p.stack := by
  unfold expression.Parser.postfix
  owned_walk [postfix_spread,arguments,brackets,dot,reject_grace]

/-- A bracket frame hands its list to the finished expression. No other
expression frame holds one. -/
theorem expressions {x} : Stays ds gs (buffer (.Expr x)).toList
    (expression.Parser.parse_expression p x) p.tree p.stack := by
  rw [expression.Parser.parse_expression.eq_def]
  cases x with
  | List =>
    change Stays ds gs [] _ _ _
    owned_walk []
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
  | Body => exact close_body
  | Brackets => exact close_brackets
  | Retired => exact retired

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedOpen
