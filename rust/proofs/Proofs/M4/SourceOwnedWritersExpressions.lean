import Proofs.M4.SourceOwnedWritersFrame

/-! No expression step schedules a writer. Recovery, placeholders and
retired forms are included. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedWriters

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

variable {p : Parser}

private theorem scope {id place} :
    Keeps Ready (declarations.Parser.scope p id place) p.stack := by
  unfold declarations.Parser.scope
  writers_walk []

private theorem begin_block {id} :
    Keeps Ready (declarations.Parser.start_block p id) p.stack := scope

private theorem begin_group {id} :
    Keeps Ready (declarations.Parser.start_parentheses p id) p.stack := scope

/-! ## Tokens -/

private theorem tildes_loop : ∀ (p : Parser) x,
    Keeps Ready (grammar.Parser.tildes_loop p x) p.stack := by
  apply grammar.Parser.tildes_loop.fixpoint_induct
    (motive := fun loop => ∀ (p : Parser) x, Keeps Ready (loop p x) p.stack)
  · frame_admissible
  intro loop ih p x
  dsimp only
  writers_walk [ih]

private theorem tildes {first} : Keeps Ready (grammar.Parser.tildes p first) p.stack := by
  unfold grammar.Parser.tildes
  writers_walk [tildes_loop]

private theorem yield_node {form span chain} :
    Keeps Ready (expression.Parser.yield_node p form span chain) p.stack := by
  unfold expression.Parser.yield_node
  writers_walk []

private theorem placeholder {span} :
    Keeps Ready (expression.Parser.placeholder p span) p.stack := by
  unfold expression.Parser.placeholder
  writers_walk [yield_node]

private theorem reference {token grace span attached} :
    Keeps Ready (grammar.Parser.reference p token grace span attached) p.stack := by
  unfold grammar.Parser.reference
  writers_walk []

private theorem after_token {token} :
    Keeps Ready (expression.Parser.after_token p token) p.stack := by
  unfold expression.Parser.after_token
  writers_walk [placeholder]

private theorem delimited {what} : Keeps Ready (expression.Parser.delimited p what) p.stack := by
  unfold expression.Parser.delimited
  writers_walk [begin_block,begin_group]

private theorem brackets {lhs} : Keeps Ready (expression.Parser.brackets p lhs) p.stack := by
  unfold expression.Parser.brackets
  writers_walk []

private theorem prefix_not : Keeps Ready (expression.Parser.prefix_not p) p.stack := by
  unfold expression.Parser.prefix_not
  writers_walk []

private theorem junk {t issue} : Keeps Ready (grammar.Parser.junk p t issue) p.stack := by
  unfold grammar.Parser.junk
  writers_walk [placeholder]

private theorem unexpected {t} : Keeps Ready (grammar.Parser.unexpected p t) p.stack := by
  unfold grammar.Parser.unexpected
  writers_walk [placeholder]

private theorem initial_star {t} : Keeps Ready (grammar.Parser.initial_star p t) p.stack := by
  unfold grammar.Parser.initial_star
  writers_walk [placeholder]

private theorem identifier : Keeps Ready (grammar.Parser.name p) p.stack := by
  unfold grammar.Parser.name
  writers_walk [tildes,reference,placeholder]

private theorem recover_operand : Keeps Ready (grammar.Parser.recover_operand p) p.stack := by
  unfold grammar.Parser.recover_operand
  writers_walk [placeholder,after_token]

private theorem primary : Keeps Ready (grammar.Parser.primary p) p.stack := by
  unfold grammar.Parser.primary
  writers_walk [recover_operand,yield_node,identifier,initial_star,prefix_not,delimited,
    brackets,junk,unexpected]

/-! ## Operators -/

private theorem level : Keeps Ready (expression.Parser.level p) p.stack := by
  unfold expression.Parser.level
  writers_walk []

private theorem power : Keeps Ready (expression.Parser.power p) p.stack := by
  unfold expression.Parser.power
  writers_walk []

private theorem operand {n issue} :
    Keeps Ready (expression.Parser.operand p n issue) p.stack := by
  unfold expression.Parser.operand
  writers_walk []

private theorem negate {op} : Keeps Ready (expression.Parser.negate p op) p.stack := by
  unfold expression.Parser.negate
  writers_walk [operand,yield_node]

private theorem unary : Keeps Ready (expression.Parser.unary p) p.stack := by
  unfold expression.Parser.unary
  writers_walk [level,placeholder,after_token,negate]

private theorem operators {min} : Keeps Ready (expression.Parser.operators p min) p.stack := by
  unfold expression.Parser.operators
  writers_walk []

private theorem begin_expression {min} :
    Keeps Ready (expression.Parser.begin_expression p min) p.stack := by
  unfold expression.Parser.begin_expression
  writers_walk [level,prefix_not]

private theorem more {out lines} : Keeps Ready (expression.Parser.more p out lines) p.stack := by
  rw [expression.Parser.more.eq_def]
  writers_walk []

/-! ## Calls and postfix forms -/

private theorem chained {form left child op} :
    Keeps Ready (expression.Parser.chained p form left child op) p.stack := by
  unfold expression.Parser.chained
  writers_walk [yield_node]

private theorem complete_call {supply args opening} :
    Keeps Ready (expression.Parser.complete_call p supply args opening) p.stack := by
  rw [expression.Parser.complete_call.eq_def]
  writers_walk [chained]

private theorem close_brackets {lhs items atPos} :
    Keeps Ready (expression.Parser.close_brackets p lhs items atPos) p.stack := by
  rw [expression.Parser.close_brackets.eq_def]
  writers_walk [chained,yield_node]

private theorem close_body {what id start} :
    Keeps Ready (expression.Parser.close_body p what id start) p.stack := by
  rw [expression.Parser.close_body.eq_def]
  writers_walk [complete_call,yield_node]

private theorem retired {n atPos} :
    Keeps Ready (expression.Parser.retired p n atPos) p.stack := by
  unfold expression.Parser.retired
  writers_walk [chained]

private theorem reject_grace : Keeps Ready (grammar.Parser.reject_grace p) p.stack := by
  unfold grammar.Parser.reject_grace
  writers_walk [tildes]

private theorem dot_name {token} : Keeps Ready (grammar.Parser.dot_name p token) p.stack := by
  unfold grammar.Parser.dot_name
  writers_walk [tildes,reference]

private theorem postfix_spread {n} :
    Keeps Ready (expression.Parser.postfix_spread p n) p.stack := by
  unfold expression.Parser.postfix_spread
  writers_walk [chained]

private theorem arguments {supply} :
    Keeps Ready (expression.Parser.arguments p supply) p.stack := by
  unfold expression.Parser.arguments
  writers_walk [delimited]

private theorem dot {receiver token} :
    Keeps Ready (expression.Parser.dot p receiver token) p.stack := by
  unfold expression.Parser.dot
  writers_walk [dot_name,arguments,complete_call]

private theorem postfix_step : Keeps Ready (expression.Parser.postfix p) p.stack := by
  unfold expression.Parser.postfix
  writers_walk [postfix_spread,arguments,brackets,dot,reject_grace]

private theorem binary {left op} :
    Keeps Ready (expression.Parser.binary p left op) p.stack := by
  unfold expression.Parser.binary
  writers_walk [operand,chained]

/-- The first match also returns the operand, the links and the depth, so
that part of the result is opened by hand. -/
private theorem comparison {first chain previous op} :
    Keeps Ready (expression.Parser.comparison p first chain previous op) p.stack := by
  unfold expression.Parser.comparison
  refine then_skip fun _ => then_fields (first := ?_) (tail := ?_)
  · writers_walk [operand]
  rintro _ _ _ _ _ ⟨_,_,_,_⟩
  simp only [Access.Placement.Pass.uncurryPair]
  writers_walk [operand,chained]

theorem expressions {x} : Keeps Ready (expression.Parser.parse_expression p x) p.stack := by
  rw [expression.Parser.parse_expression.eq_def]
  cases x with
  | List => writers_walk []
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

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedWriters
