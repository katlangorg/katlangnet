import Proofs.Driver.Expressions
import Proofs.Driver.Brackets
import Proofs.Driver.MemberCall
import Proofs.Driver.ComparisonLoop
import Proofs.Driver.RowStep
import Proofs.Driver.InitialScope

/-! Unary expressions include a fresh nesting level. They read postfixes before power and the right operand of a power starts at unary. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage

section

open diagnostics lexer reader Grammar Machine expression grammar

variable {w : SourceFile} {r : Mask} {u : raw.Tree} {p a : Point}

variable {m q : Parser} {xs ys : List Action} {e : Term}

theorem unaryRule {i : Nat} (rec' : Unary w (i+1)) (primary : Atoms w i) (post : Postfix w i) :
    Unary w i := by
  intro r p m xs lo live budget
  apply Runs.child
  change Runs _ _ _ _ (unaryTerm w.s) _ _
  unfold unaryTerm
  apply weightedTerm live (budget.space (by decide)) (unaryLimit w m)
  intro fits start
  apply Runs.inspect
  dsimp only [join]
  rw [show (nested p).index = p.index from rfl]
  by_cases neg : (w.s.word p.index).kind = .Minus
  · rw [ite_eq_left neg]
    exact minusOperand (p := nested p) live.live rec' lo start
      (show Allows w (enterOne m) (nested p) (.Exit::xs) 51 by
        change Allows w m p (.Exit::xs) 51
        apply budget.small; simp)
      neg (minusStep (p := p) (m := m) live fits (budget.slots (by decide)) neg)
  rw [ite_eq_right neg]
  have first : Steps w.text m (.Expr .Unary :: xs) (enterOne m)
      (.Expr .Primary :: .Expr .Postfix :: .Expr .Power :: .Exit :: xs) :=
    primaryStart live.real.toAligned live.live (by rw [live.clock];exact neg)
      (by rw [live.depth,live.budget];exact fits) (budget.slots (by decide))
  have grant : Allows w (enterOne m) (nested p) (.Expr .Postfix :: .Expr .Power :: .Exit :: xs) 49 := by
    change Allows w m p (.Expr .Postfix :: .Expr .Power :: .Exit :: xs) 49
    apply budget.small; simp
  apply Runs.earlier _ first
  apply (primary (p := nested p) lo start (grant.small (ys := .Expr .Postfix :: .Expr .Power :: .Exit :: xs) (by omega))).seq
  intro q a e got
  have next : Allows w q a (.Expr .Power :: .Exit :: xs) (amount e+16) := by
    apply got.allow grant
    simp;omega
  apply (post (lo.trans got.forward) got.toLive got.placed
    (next.small (ys := .Expr .Power :: .Exit :: xs) (by omega))).seq
  intro u c x part'
  have complete := got.merge part' (price := 42) (due := 350) (by decide) (by decide) (by decide)
  have tail : Allows w u c (.Exit :: xs) (amount x+2) := by
    apply part'.allow next
    simp;omega
  have power := powerTerm rec' (lo.trans complete.forward) complete.toLive complete.placed tail
  exact power.map (fun _ _ _ g => complete.merge g (by decide) le_rfl (by decide))

end

/-! Composition of the expression and list judgements at one input position. -/

section

open diagnostics lexer reader Grammar Machine expression grammar

variable {w : SourceFile} {a : Point}

structure Terms (w : SourceFile) (i : Nat) : Prop where
  comparisons : Comparisons w i
  operators : Operators w i
  arguments : Arguments w i
  suffixes : Postfix w i
  atoms : Atoms w i
  unary : Unary w i
  expressions : Expressions w i
  slots : SlotLists w i

/-- At the same cursor these dependencies are acyclic. Every invocation of
the induction hypotheses is on a strictly shorter remainder. -/
theorem termRules {i : Nat} (scopes : Scopes w (i+1)) (next : Terms w (i+1)) :
    Terms w i := by
  have cmp := comparisonRule next.expressions next.comparisons
  have ops := operatorsRule next.operators cmp next.expressions
  have args := argumentsRule scopes
  have post := postfixRule next.suffixes args next.arguments (selectRule next.slots) next.atoms
  have primary := atomRule scopes next.slots next.expressions next.unary
  have un := unaryRule next.unary primary post
  have expr := expressionRule next.expressions un ops
  exact ⟨cmp,ops,args,post,primary,un,expr,slotsRule next.slots expr⟩

end

/-! Every recursive path makes progress in the physical cursor or lexer substitution. -/

section

open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

variable {w : SourceFile} {r : Mask} {p a : Point} {v : Reader}

variable {i : Nat}

variable {s : Source} {g : Group} {m q : Parser} {zone : Zone} {items : Items}
  {xs ys : List Action}

variable {next : Items}

open Machine (Steps dispatch)

/-- Remaining row handlers can request an expression at their own
position and any nested form at a strictly later position. -/
def RowHandlers :=
  ∀ (w : SourceFile) (i : Nat), Terms w i → NonterminalRows w i

structure RowSyntax (w : SourceFile) (i : Nat) : Prop where
  rows : Rows w i
  terms : Terms w i

theorem Cursor.top (h : Cursor w p v) :
    positionOf p ≤ w.s.page.words.length + 2097153 :=
  Nat.add_le_add h.limit (mark_bound p)

theorem beyondFile (past : w.s.page.words.length + 2097153 < i) : RowSyntax w i := by
  constructor
  · intro zone m p items xs lo ready
    obtain ⟨_,_,_,h⟩ := ready
    exact (past.not_ge (lo.trans h.top)).elim
  constructor
  · intro r m q p xs e links n c d lo h
    exact (past.not_ge (lo.trans h.live.top)).elim
  · intro k r p m xs left lo h
    exact (past.not_ge (lo.trans h.top)).elim
  · intro r p m q xs ys frame e supply loc g cost lo h
    exact (past.not_ge (lo.trans h.top)).elim
  · intro r p m xs left lo h
    exact (past.not_ge (lo.trans h.top)).elim
  · intro r p m xs lo h
    exact (past.not_ge (lo.trans h.top)).elim
  · intro r p m xs lo h
    exact (past.not_ge (lo.trans h.top)).elim
  · intro k r p m xs lo h
    exact (past.not_ge (lo.trans h.top)).elim
  intro r p m xs id lines es lo h
  exact (past.not_ge (lo.trans h.top)).elim

theorem allRows (handle : RowHandlers) (w : SourceFile) (i : Nat) :
    RowSyntax w i := by
  by_cases stop : w.s.page.words.length + 2097153 < i
  · exact beyondFile stop
  have next := allRows handle w (i+1)
  have terms := termRules (scopesRule next.rows) next.terms
  exact ⟨rowsRule next.rows (handle w i terms),terms⟩
termination_by w.s.page.words.length+2097154-i
decreasing_by omega

theorem fromRows (handle : RowHandlers) : Total language :=
  whole fun w => programOf (allRows handle w 0).rows

end

end RustM3.Driver
