import Proofs.M4.SourceOwnedComparisonEdits

/-! Every expression step except a comparison is quiet. Recovery,
placeholders, retired forms and singleton groups are included. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedComparison

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

variable {a : raw.Tree} {s : katlang_kernel.parser.Stack} {p : Parser}

private theorem scope {id place} : Stays (declarations.Parser.scope p id place) p.tree p.stack := by
  unfold declarations.Parser.scope
  stays_walk []

private theorem begin_block {id} :
    Stays (declarations.Parser.start_block p id) p.tree p.stack := scope

private theorem begin_group {id} :
    Stays (declarations.Parser.start_parentheses p id) p.tree p.stack := scope

/-! ## Tokens -/

private theorem tildes_loop : ∀ (p : Parser) x,
    Stays (grammar.Parser.tildes_loop p x) p.tree p.stack := by
  apply grammar.Parser.tildes_loop.fixpoint_induct
    (motive := fun loop => ∀ (p : Parser) x, Stays (loop p x) p.tree p.stack)
  · frame_admissible
  intro loop ih p x
  dsimp only
  stays_walk [ih]

private theorem tildes {first} : Stays (grammar.Parser.tildes p first) p.tree p.stack := by
  unfold grammar.Parser.tildes
  stays_walk [tildes_loop]

theorem yield_node {form span chain} (plain : Plain form) :
    Stays (expression.Parser.yield_node p form span chain) p.tree p.stack := by
  unfold expression.Parser.yield_node
  stays_walk []

private theorem placeholder {span} :
    Stays (expression.Parser.placeholder p span) p.tree p.stack := by
  unfold expression.Parser.placeholder
  stays_walk [yield_node]

private theorem reference {token grace span attached} :
    Stays (grammar.Parser.reference p token grace span attached) p.tree p.stack := by
  unfold grammar.Parser.reference
  stays_walk []

private theorem after_token {token} :
    Stays (expression.Parser.after_token p token) p.tree p.stack := by
  unfold expression.Parser.after_token
  stays_walk [placeholder]

private theorem delimited {what} : Stays (expression.Parser.delimited p what) p.tree p.stack := by
  unfold expression.Parser.delimited
  stays_walk [begin_block,begin_group]

private theorem brackets {lhs} : Stays (expression.Parser.brackets p lhs) p.tree p.stack := by
  unfold expression.Parser.brackets
  stays_walk []

private theorem prefix_not : Stays (expression.Parser.prefix_not p) p.tree p.stack := by
  unfold expression.Parser.prefix_not
  stays_walk []

private theorem junk {t issue} : Stays (grammar.Parser.junk p t issue) p.tree p.stack := by
  unfold grammar.Parser.junk
  stays_walk [placeholder]

private theorem unexpected {t} : Stays (grammar.Parser.unexpected p t) p.tree p.stack := by
  unfold grammar.Parser.unexpected
  stays_walk [placeholder]

private theorem initial_star {t} : Stays (grammar.Parser.initial_star p t) p.tree p.stack := by
  unfold grammar.Parser.initial_star
  stays_walk [placeholder]

private theorem identifier : Stays (grammar.Parser.name p) p.tree p.stack := by
  unfold grammar.Parser.name
  stays_walk [tildes,reference,placeholder]

private theorem recover_operand : Stays (grammar.Parser.recover_operand p) p.tree p.stack := by
  unfold grammar.Parser.recover_operand
  stays_walk [placeholder,after_token]

/-- The form of a text token is never a comparison. -/
theorem then_text {β : Type} [State β] {t} {k : raw.Form → Result β}
    (tail : ∀ f, Plain f → Stays (k f) a s) :
    Stays (Aeneas.Std.bind (grammar.text_form t) k) a s := by
  intro r call
  obtain ⟨f,step,rest⟩ := returned call
  refine tail f ?_ r rest
  unfold grammar.text_form at step
  split at step
  · simp at step
  · simp at step
  cases Result.ok_injective step
  intro _ _ h
  cases h

private theorem primary : Stays (grammar.Parser.primary p) p.tree p.stack := by
  unfold grammar.Parser.primary
  stays_walk [recover_operand,then_text,yield_node,identifier,initial_star,prefix_not,
    delimited,brackets,junk,unexpected]

/-! ## Operators -/

private theorem level : Stays (expression.Parser.level p) p.tree p.stack := by
  unfold expression.Parser.level
  stays_walk []

private theorem power : Stays (expression.Parser.power p) p.tree p.stack := by
  unfold expression.Parser.power
  stays_walk []

private theorem operand {n issue} : Stays (expression.Parser.operand p n issue) p.tree p.stack := by
  unfold expression.Parser.operand
  stays_walk []

private theorem negate {op} : Stays (expression.Parser.negate p op) p.tree p.stack := by
  unfold expression.Parser.negate
  stays_walk [operand,yield_node]

private theorem unary : Stays (expression.Parser.unary p) p.tree p.stack := by
  unfold expression.Parser.unary
  stays_walk [level,placeholder,after_token,negate]

private theorem operators {min} : Stays (expression.Parser.operators p min) p.tree p.stack := by
  unfold expression.Parser.operators
  stays_walk []

private theorem begin_expression {min} :
    Stays (expression.Parser.begin_expression p min) p.tree p.stack := by
  unfold expression.Parser.begin_expression
  stays_walk [level,prefix_not]

private theorem more {out lines} : Stays (expression.Parser.more p out lines) p.tree p.stack := by
  rw [expression.Parser.more.eq_def]
  stays_walk []

/-! ## Calls and postfix forms -/

private theorem chained {form left child op} (plain : Plain form) :
    Stays (expression.Parser.chained p form left child op) p.tree p.stack := by
  unfold expression.Parser.chained
  stays_walk [yield_node]

private theorem complete_call {supply args opening} :
    Stays (expression.Parser.complete_call p supply args opening) p.tree p.stack := by
  rw [expression.Parser.complete_call.eq_def]
  stays_walk [chained]

private theorem close_brackets {lhs items atPos} :
    Stays (expression.Parser.close_brackets p lhs items atPos) p.tree p.stack := by
  rw [expression.Parser.close_brackets.eq_def]
  stays_walk [chained,yield_node]

private theorem close_body {what id start} :
    Stays (expression.Parser.close_body p what id start) p.tree p.stack := by
  rw [expression.Parser.close_body.eq_def]
  stays_walk [complete_call,yield_node]

private theorem retired {n atPos} : Stays (expression.Parser.retired p n atPos) p.tree p.stack := by
  unfold expression.Parser.retired
  stays_walk [chained]

private theorem reject_grace : Stays (grammar.Parser.reject_grace p) p.tree p.stack := by
  unfold grammar.Parser.reject_grace
  stays_walk [tildes]

private theorem dot_name {token} : Stays (grammar.Parser.dot_name p token) p.tree p.stack := by
  unfold grammar.Parser.dot_name
  stays_walk [tildes,reference]

private theorem postfix_spread {n} :
    Stays (expression.Parser.postfix_spread p n) p.tree p.stack := by
  unfold expression.Parser.postfix_spread
  stays_walk [chained]

private theorem arguments {supply} :
    Stays (expression.Parser.arguments p supply) p.tree p.stack := by
  unfold expression.Parser.arguments
  stays_walk [delimited]

private theorem dot {receiver token} :
    Stays (expression.Parser.dot p receiver token) p.tree p.stack := by
  unfold expression.Parser.dot
  stays_walk [dot_name,arguments,complete_call]

private theorem postfix_step : Stays (expression.Parser.postfix p) p.tree p.stack := by
  unfold expression.Parser.postfix
  stays_walk [postfix_spread,arguments,brackets,dot,reject_grace]

private theorem binary {left op} : Stays (expression.Parser.binary p left op) p.tree p.stack := by
  unfold expression.Parser.binary
  stays_walk [operand,chained]

theorem expressions {x} (other : ∀ n c d pos, x ≠ .Compare n c d pos) :
    Stays (expression.Parser.parse_expression p x) p.tree p.stack := by
  rw [expression.Parser.parse_expression.eq_def]
  cases x with
  | List => stays_walk []
  | More => exact more
  | Expression => exact begin_expression
  | Operators => exact operators
  | Binary => exact binary
  | Compare => exact (other _ _ _ _ rfl).elim
  | Unary => exact unary
  | Negate => exact negate
  | Power => exact power
  | Postfix => exact postfix_step
  | Primary => exact primary
  | Body => exact close_body
  | Brackets => exact close_brackets
  | Retired => exact retired

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedComparison
