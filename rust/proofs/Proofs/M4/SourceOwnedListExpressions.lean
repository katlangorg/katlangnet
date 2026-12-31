import Proofs.M4.SourceOwnedListEdits

/-! Expression handlers. A delimiter allocates its bundle and hands it to
a new body or to the bracket job. Closing it spends the bundle. All other
handlers schedule jobs that hold no bundle. Recovery, placeholders,
retired forms and singleton groups are included. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedList

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

variable {a : raw.Tree} {p : Parser} {hs ks : List raw.Bundle} {xs : List Action}

/-! ## Tokens -/

private theorem tildes_loop : ∀ (p : Parser) x,
    Stays (grammar.Parser.tildes_loop p x) p.tree p.stack := by
  apply grammar.Parser.tildes_loop.fixpoint_induct
    (motive := fun loop => ∀ (p : Parser) x, Stays (loop p x) p.tree p.stack)
  · frame_admissible
  intro loop ih p x
  dsimp only
  owns_walk [ih]

private theorem tildes {first} : Stays (grammar.Parser.tildes p first) p.tree p.stack := by
  unfold grammar.Parser.tildes
  owns_walk [tildes_loop]

theorem yield_node {form span chain} (h : Held p.tree p.stack ks xs)
    (ready : Ready p.tree ks xs form) :
    Leaves ks (expression.Parser.yield_node p form span chain) := by
  unfold expression.Parser.yield_node
  owns_walk []

private theorem placeholder {span} :
    Stays (expression.Parser.placeholder p span) p.tree p.stack := by
  unfold expression.Parser.placeholder
  owns_walk [yield_node]

private theorem reference {token grace span attached} :
    Stays (grammar.Parser.reference p token grace span attached) p.tree p.stack := by
  unfold grammar.Parser.reference
  owns_walk []

private theorem after_token {token} :
    Stays (expression.Parser.after_token p token) p.tree p.stack := by
  unfold expression.Parser.after_token
  owns_walk [placeholder]

private theorem junk {t issue} : Stays (grammar.Parser.junk p t issue) p.tree p.stack := by
  unfold grammar.Parser.junk
  owns_walk [placeholder]

private theorem unexpected {t} : Stays (grammar.Parser.unexpected p t) p.tree p.stack := by
  unfold grammar.Parser.unexpected
  owns_walk [placeholder]

private theorem initial_star {t} : Stays (grammar.Parser.initial_star p t) p.tree p.stack := by
  unfold grammar.Parser.initial_star
  owns_walk [placeholder]

private theorem identifier : Stays (grammar.Parser.name p) p.tree p.stack := by
  unfold grammar.Parser.name
  owns_walk [tildes,reference,placeholder]

private theorem recover_operand : Stays (grammar.Parser.recover_operand p) p.tree p.stack := by
  unfold grammar.Parser.recover_operand
  owns_walk [placeholder,after_token]

/-- The form of a text token uses no bundle. -/
theorem then_text {β : Type} {P : β → Prop} {t} {f : raw.Form → Result β}
    (tail : ∀ g, operand g = none → Returns P (f g)) :
    Returns P (Aeneas.Std.bind (grammar.text_form t) f) := by
  refine then_known (Q := fun g => operand g = none) ?_ tail
  unfold grammar.text_form
  split
  · exact refused
  · exact refused
  exact done rfl

/-! ## Delimiters -/

private theorem scope {id place} (h : Held p.tree p.stack ks xs) (below : Based id xs) :
    Leaves ks (declarations.Parser.scope p id place) := by
  unfold declarations.Parser.scope
  exact then_skip fun _ => then_skip fun _ => last (plan h rfl below)

private theorem delimited {what} : Stays (expression.Parser.delimited p what) p.tree p.stack := by
  intro hs xs h
  unfold expression.Parser.delimited
  refine then_drop fun _ _ => then_drop fun _ _ => then_drop fun _ _ => ?_
  split
  · refine then_skip fun _ => then_bundle h fun _ _ h => then_body h fun _ _ h new => ?_
    refine then_known (enclose h new) fun _ h => ?_
    split <;> exact scope h (.inr ⟨_,_,_,rfl⟩)
  owns_walk []

private theorem brackets {lhs} : Stays (expression.Parser.brackets p lhs) p.tree p.stack := by
  unfold expression.Parser.brackets
  owns_walk []

private theorem prefix_not : Stays (expression.Parser.prefix_not p) p.tree p.stack := by
  unfold expression.Parser.prefix_not
  owns_walk []

private theorem primary : Stays (grammar.Parser.primary p) p.tree p.stack := by
  unfold grammar.Parser.primary
  owns_walk [recover_operand,then_text,yield_node,identifier,initial_star,prefix_not,
    delimited,brackets,junk,unexpected]

/-! ## Operators -/

private theorem level : Stays (expression.Parser.level p) p.tree p.stack := by
  unfold expression.Parser.level
  owns_walk []

private theorem power : Stays (expression.Parser.power p) p.tree p.stack := by
  unfold expression.Parser.power
  owns_walk []

private theorem right {n issue} : Stays (expression.Parser.operand p n issue) p.tree p.stack := by
  unfold expression.Parser.operand
  owns_walk []

private theorem negate {op} : Stays (expression.Parser.negate p op) p.tree p.stack := by
  unfold expression.Parser.negate
  owns_walk [right,yield_node]

private theorem unary : Stays (expression.Parser.unary p) p.tree p.stack := by
  unfold expression.Parser.unary
  owns_walk [level,placeholder,after_token,negate]

private theorem operators {min} : Stays (expression.Parser.operators p min) p.tree p.stack := by
  unfold expression.Parser.operators
  owns_walk []

private theorem begin_expression {min} :
    Stays (expression.Parser.begin_expression p min) p.tree p.stack := by
  unfold expression.Parser.begin_expression
  owns_walk [level,prefix_not]

private theorem chained {form left child op} (h : Held p.tree p.stack ks xs)
    (ready : Ready p.tree ks xs form) :
    Leaves ks (expression.Parser.chained p form left child op) := by
  unfold expression.Parser.chained
  owns_walk [yield_node]

private theorem binary {left op} : Stays (expression.Parser.binary p left op) p.tree p.stack := by
  unfold expression.Parser.binary
  owns_walk [right,chained]

private theorem comparison {left chain depth op} :
    Stays (expression.Parser.comparison p left chain depth op) p.tree p.stack := by
  unfold expression.Parser.comparison
  owns_walk [right,chained]

/-! ## Calls and postfix forms -/

private theorem Spare.sole {k} (h : Spare a ks xs k) : ∀ j, some k = some j → Spare a ks xs j :=
  fun _ eq => Option.some.inj eq ▸ h

private theorem complete_call {supply args opening} (h : Held p.tree p.stack ks xs)
    (spare : ∀ k, args = some k → Spare p.tree ks xs k) :
    Leaves ks (expression.Parser.complete_call p supply args opening) := by
  rw [expression.Parser.complete_call.eq_def]
  cases supply with
  | Call =>
    cases args with
    | none => exact refused
    | some k => exact then_skip fun _ => chained h (spare k rfl).ready
  | Member => exact then_skip fun _ => chained h spare
  | SpreadReceiver =>
    refine then_bundle h fun _ _ h => then_tree h put fun _ h => then_tree h ?_ fun _ h => ?_
    · owns_walk []
    exact then_skip fun _ => chained h.spend.1 h.spend.2.ready

private theorem close_brackets {lhs items pos} (h : Held p.tree p.stack (items :: ks) xs) :
    Leaves ks (expression.Parser.close_brackets p lhs items pos) := by
  obtain ⟨h,spare⟩ := h.spend
  rw [expression.Parser.close_brackets.eq_def]
  refine then_skip fun _ => then_skip fun _ => ?_
  cases lhs with
  | none => exact then_skip fun _ => yield_node h spare.ready
  | some => exact then_skip fun _ => chained h spare.ready

private theorem then_spare {β : Type} {P : β → Prop} {s} {m : Result (raw.Tree × raw.Bundle)}
    {f : raw.Tree → raw.Bundle → Result β}
    (first : Returns (fun r => Held r.1 s ks xs ∧ Spare r.1 ks xs r.2) m)
    (tail : ∀ t k, Held t s ks xs → Spare t ks xs k → Returns P (f t k)) :
    Returns P (Aeneas.Std.bind m (Aeneas.Std.uncurry f)) :=
  then_known first fun ⟨t,k⟩ ⟨h,spare⟩ => tail t k h spare

/-- Arguments either reuse the output of the closed body or wrap the whole
body as one new row. -/
private theorem close_body {what i pos} (h : Held p.tree p.stack ks xs)
    (out : ∀ k, Outputs p.tree i k → Spare p.tree ks xs k) :
    Leaves ks (expression.Parser.close_body p what i pos) := by
  rw [expression.Parser.close_body.eq_def]
  refine then_drop fun _ _ => then_skip fun _ => then_skip fun _ => then_skip fun _ => ?_
  cases what with
  | Group => exact then_known (group h out) fun ⟨_,_⟩ next => done ⟨_,next⟩
  | Block => exact yield_node h (plain rfl)
  | Arguments =>
    refine then_skip fun _ => ?_
    refine then_spare (s := p.stack) (ks := ks) (xs := xs) ?_ fun _ _ h spare =>
      complete_call h spare.sole
    split
    · exact then_emit h (plain rfl) fun _ _ h => then_bundle h fun _ _ h =>
        then_tree h put fun _ h => done h.spend
    exact then_scope fun _ body => done ⟨h,out _ body⟩
  | Trailing =>
    exact then_emit h (plain rfl) fun _ _ h => then_bundle h fun _ _ h => then_tree h put
      fun _ h => complete_call h.spend.1 h.spend.2.sole

private theorem retired {n pos} : Stays (expression.Parser.retired p n pos) p.tree p.stack := by
  intro hs xs h
  unfold expression.Parser.retired
  exact then_skip fun _ => then_skip fun _ => then_skip fun _ => then_skip fun _ =>
    then_bundle h fun _ _ h => then_tree h put fun _ h => then_skip fun _ =>
      chained h.spend.1 h.spend.2.ready

private theorem reject_grace : Stays (grammar.Parser.reject_grace p) p.tree p.stack := by
  unfold grammar.Parser.reject_grace
  owns_walk [tildes]

private theorem dot_name {token} : Stays (grammar.Parser.dot_name p token) p.tree p.stack := by
  unfold grammar.Parser.dot_name
  owns_walk [tildes,reference]

private theorem postfix_spread {n} :
    Stays (expression.Parser.postfix_spread p n) p.tree p.stack := by
  unfold expression.Parser.postfix_spread
  owns_walk [chained]

private theorem arguments {supply} :
    Stays (expression.Parser.arguments p supply) p.tree p.stack := by
  unfold expression.Parser.arguments
  owns_walk [delimited]

private theorem dot {receiver token} :
    Stays (expression.Parser.dot p receiver token) p.tree p.stack := by
  have bare {q : Parser} {supply opening} :
      Stays (expression.Parser.complete_call q supply none opening) q.tree q.stack :=
    fun _ _ h => complete_call h nofun
  unfold expression.Parser.dot
  owns_walk [dot_name,arguments,bare]

private theorem postfix_step : Stays (expression.Parser.postfix p) p.tree p.stack := by
  unfold expression.Parser.postfix
  owns_walk [postfix_spread,arguments,brackets,dot,reject_grace]

/-! ## Lists -/

/-- A finished row leaves the owner below in place for the next one. -/
private theorem more {out lines} (h : Held p.tree p.stack ks xs)
    (below : Rests p.tree (.Expr (.More out lines)) xs) :
    Leaves ks (expression.Parser.more p out lines) := by
  rw [expression.Parser.more.eq_def]
  refine then_skip fun _ => then_known (put (a := p.tree)) fun t step => ?_
  replace h := h.edit step
  replace below : Rests t (.Expr (.List out lines)) xs := below.edit step
  owns_walk []

theorem expressions {step} (own : Owned p.tree hs (.Expr step :: xs))
    (rest : Machine.Pending p.stack xs) :
    Leaves hs (expression.Parser.parse_expression p step) := by
  obtain ⟨below,next⟩ := own.next
  have h : Held p.tree p.stack _ xs := ⟨rest,next⟩
  rw [expression.Parser.parse_expression.eq_def]
  cases step with
  | List => exact then_known (expr h rfl rfl below) fun _ h => last (expr h rfl rfl trivial)
  | More => exact more h below
  | Expression => exact begin_expression h
  | Operators => exact operators h
  | Binary => exact binary h
  | Compare => exact comparison h
  | Unary => exact unary h
  | Negate => exact negate h
  | Power => exact power h
  | Postfix => exact postfix_step h
  | Primary => exact primary h
  | Body => exact close_body h fun _ => own.closed
  | Brackets => exact close_brackets h
  | Retired => exact retired h

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedList
