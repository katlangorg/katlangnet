import Proofs.Driver.PostfixDepth

/-! Infix, prefix and power productions do not enlarge an outer member chain. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures

section

variable {t : raw.Tree} {a : Point}

variable {x : Pat} {i : Nat}

variable {s : Source} {e : Term}

theorem boundedPrefix (s : Source) (op : Token) (e : Term) :
    Produces Bounded (prefixTerm s op e) := by
  unfold prefixTerm
  apply ignoring;intro _
  apply ignoring;intro _
  exact .value trivial

theorem boundedNegation (s : Source) :
    Produces Bounded (negation s) := by
  unfold negation
  apply ignoring;intro _
  apply ignoring;intro _
  exact boundedPrefix _ _ _

theorem boundedNeg (s : Source) :
    Produces Bounded (Grammar.minus s) := by
  unfold Grammar.minus looseMinus
  repeat' first
    | exact Produces.value trivial
    | exact boundedPrefix _ _ _
    | exact givenPart fun _ next => next
    | apply ignoring
    | (intro)
    | dsimp only
    | split

theorem boundedProduct (s : Source) (t n : Token) (x y : Term) :
    Produces Bounded (combine s t n x y) := by
  unfold combine
  apply ignoring;intro _
  apply ignoring;intro _
  exact boundedChain _ _ _ _ _ (by intros;trivial)

theorem boundedPower (s : Source) (h : Bounded e) :
    Produces Bounded (powerSuffix s e) := by
  unfold powerSuffix
  apply ignoring;intro _
  split
  · apply ignoring;intro _
    apply ignoring;intro _
    exact boundedProduct _ _ _ _ _
  exact .value h

theorem boundedUnary (s : Source) :
    Produces Bounded (unaryTerm s) := by
  apply Produces.weight
  apply ignoring;intro _
  split
  · exact boundedNeg _
  apply Produces.use
  intro x a
  apply Produces.use
  intro y b
  exact boundedPower _ (b a)

theorem boundedComparisons (s : Source) (left : Term) (links : List Link) :
    Produces Bounded (Grammar.comparisons s left links) := by
  unfold Grammar.comparisons comparisonTail
  apply ignoring;intro _
  apply ignoring;intro _
  apply ignoring;intro _
  apply ignoring;intro _
  apply ignoring;intro _
  split
  · exact givenPart fun _ next => next
  exact boundedChain _ _ _ _ _ (by intros;trivial)

theorem boundedTail (s : Source) (min : Nat) (e : Term) :
    Produces (shapeBound (.infixTail min e)) (infixTail s min e) := by
  apply mapping
  intro ok
  unfold infixTail
  apply ignoring;intro i
  dsimp only
  split
  · exact .value ok
  split
  · exact .use fun _ a => givenPart fun _ next => next a
  apply ignoring;intro _
  apply ignoring;intro _
  apply Produces.seq (boundedProduct _ _ _ _ _)
  exact fun _ a => givenPart fun _ next => next a

theorem boundedExpression (s : Source) (k : Nat) :
    Produces Bounded (Grammar.expression s k) := by
  apply Produces.weight
  apply ignoring;intro _
  dsimp only
  split
  · apply Produces.seq (boundedNegation _)
    exact fun _ a => givenPart fun _ next => next a
  exact .use fun _ a => givenPart fun _ next => next a

end

/-! Grouping can return a member from an output row. Atomic syntax otherwise introduces no member path. -/

section

variable {t : raw.Tree} {a : Point}

variable {x : Pat} {i : Nat}

variable {s : Source} {e : Term}

local macro "nonMember" : tactic => `(tactic|
  repeat' first
    | exact Produces.value trivial
    | exact Produces.no
    | apply ignoring
    | (intro)
    | dsimp only
    | split)

theorem boundedVariable (s : Source) : Produces Bounded (variableTerm s) := by
  unfold variableTerm variableRest reference
  nonMember

def filledBound : Option Term → Prop
  | none => True
  | some e => Bounded e

theorem boundedMissing (s : Source) (i : Nat) :
    Produces filledBound (missing s i) := by
  unfold missing atBoundary
  nonMember

theorem boundedLiterals (s : Source) (t : Token) :
    Produces Bounded (Grammar.literal s t) := by
  unfold Grammar.literal
  apply ignoring;intro _
  split <;> first | exact .no | exact .value trivial

theorem boundedStar (s : Source) (t : Token) :
    Produces Bounded (standaloneStar s t) := by
  unfold standaloneStar
  apply ignoring;intro _
  apply ignoring;intro _
  apply ignoring;intro i
  split
  · exact givenPart fun _ next => next
  apply ignoring;intro _
  exact .value trivial

theorem boundedInvalid (s : Source) (t : Token) :
    Produces Bounded (unexpected s t) := by
  unfold unexpected
  nonMember

theorem boundedMisplaced (s : Source) (t : Token) (kind : Problem) (plain : Plain kind) :
    Produces Bounded (misplaced s t kind plain) := by
  unfold misplaced
  nonMember

theorem enclosureRows (s : Source) :
    Produces (fun x => RowBound (output x.2)) (enclosure s false) := by
  unfold enclosure
  apply ignoring; intro t
  dsimp only
  split
  all_goals
    apply Produces.seq (P := fun body => RowBound (output body))
    · apply Produces.weight
      exact givenPart fun _ h => h (by simp [RowBound])
    intro body h
    apply ignoring;intro _
    exact .value h

theorem enclosedBound (s : Source) :
    Produces Bounded (do
      let (loc,a) ← enclosure s false
      pure (groupTerm loc a)) := by
  apply Produces.seq (enclosureRows s)
  rintro ⟨g,b⟩ h
  exact .value (groupedBody g b h)

set_option maxHeartbeats 1300000 in
theorem boundedPrimary (s : Source) (i : Nat) :
    Produces Bounded (primaryTerm s i) := by
  unfold primaryTerm
  dsimp only
  cases (s.word i).kind <;> dsimp only <;> first
    | exact boundedInvalid _ _
    | exact boundedLiterals _ _
    | exact boundedVariable _
    | exact enclosedBound _
    | exact boundedStar _ _
    | exact boundedMisplaced _ _ _ _
    | (split <;> exact boundedMisplaced _ _ _ _)
    | (apply ignoring;intro _;exact boundedNegation s)
    | (apply ignoring;rintro ⟨_,_⟩;exact .value trivial)

theorem boundAtom (s : Source) : Produces Bounded (atom s) := by
  unfold atom
  apply ignoring
  intro i
  split
  · apply Produces.seq (boundedMissing s i)
    rintro (_|a) h
    · exact boundedPrimary s _
    exact .value h
  exact boundedPrimary s _

end

/-! Declaration processing preserves the bound on terminal rows. -/

section

variable {t : raw.Tree}

variable {i j : Nat}

variable {s : Source} {items : Items}

def preserved (i : Items) := RowBound i.rows

local macro "keepRows" : tactic => `(tactic|
  repeat' first
    | exact Produces.value (by assumption)
    | exact Produces.no
    | apply ignoring
    | (intro)
    | dsimp only
    | split)

theorem assignmentRows (s : Source) (pl : Grammar.Place) (h : RowBound items.rows) :
    Produces preserved (assignmentRule s pl items) := by
  unfold assignmentRule
  keepRows

theorem openRows (s : Source) (pl : Grammar.Place) (h : RowBound items.rows) :
    Produces preserved (openRule s pl items) := by
  unfold openRule
  keepRows

theorem propertyRows (s : Source) (id : source.Span) (publ : Bool) (h : RowBound items.rows) :
    Produces preserved (propertyRule s items id publ) := by
  unfold propertyRule
  keepRows

theorem armRows (s : Source) (i j : Nat) (publ : Bool) (h : RowBound items.rows) :
    Produces preserved (clauseRule s items i j publ) := by
  unfold clauseRule
  keepRows

theorem namedRows (s : Source) (pl : Grammar.Place) (publ : Bool) (close : Option Nat)
    (h : RowBound items.rows) : Produces preserved (namedRule s pl items publ close) := by
  unfold namedRule
  repeat' first
    | exact propertyRows _ _ _ h
    | exact armRows _ _ _ _ h
    | apply ignoring
    | (intro)
    | dsimp only
    | split

theorem boundedRows (s : Source) (pl : Grammar.Place) (h : RowBound items.rows) :
    Produces preserved (scopeItem s pl items) := by
  unfold scopeItem
  apply ignoring;intro i
  apply ignoring;intro _
  apply ignoring;intro _
  apply ignoring;intro j
  let b := {items with seen := true}
  have before : RowBound b.rows := h
  unfold rowChoice
  cases s.label j <;> dsimp only <;> first
    | exact .no
    | exact namedRows _ _ _ _ before
    | exact openRows _ _ before
    | exact assignmentRows _ _ before
    | (apply Produces.use;intro xs rest;exact .value (h.add rest))
    | keepRows

theorem boundScope (s : Source) (pl : Grammar.Place) (items : Items) :
    Produces (shapeBound (.scope pl items)) (Grammar.scope s pl items) := by
  apply mapping
  intro prior
  unfold Grammar.scope
  apply ignoring;intro t
  split
  · cases pl <;> dsimp only <;> split
    all_goals
      first
        | apply ignoring;intro _
          exact .value prior
        | apply ignoring;intro _
          apply ignoring;intro _
          exact givenPart fun _ next => next prior
  apply Produces.seq (boundedRows s pl prior)
  exact fun _ h => givenPart fun _ next => next h

end

/-! Every derived open list satisfies the chain bound, including grouped and recovered inputs. -/

section

variable {w : SourceFile} {t : raw.Tree} {p a : Point}

variable {x : Pat}

variable {xs : List Term} {e : Term} {s : Source}

theorem consBound (h : Bounded e) (rest : RowBound xs) : RowBound (e::xs) := by
  intro x mem
  rcases List.mem_cons.mp mem with rfl|a
  · exact h
  exact rest x a

theorem boundedSlots (s : Source) (mode : LineMode) :
    Produces RowBound (Grammar.slots s mode) := by
  unfold Grammar.slots
  apply Produces.seq (P := Bounded)
  · exact givenPart fun _ next => next
  intro e h
  apply ignoring;intro continue'
  split
  · exact .use fun _ tail => .value (consBound h tail)
  exact .value (consBound h (by simp [RowBound]))

theorem boundedTarget (s : Source) : Produces Bounded (Grammar.target s) := by
  unfold Grammar.target
  apply ignoring;intro t
  split
  · exact givenPart fun _ next => next
  apply ignoring;intro _
  exact .value trivial

theorem boundedOpens (s : Source) : Produces RowBound (openList s) := by
  unfold openList
  apply Produces.seq (boundedTarget s)
  intro x h
  repeat' first
    | exact Produces.value (consBound h (by simp [RowBound]))
    | exact Produces.use fun _ tail => .value (consBound h tail)
    | apply ignoring
    | (intro)
    | dsimp only
    | split

theorem everyBound (s : Source) {α : Type} (n : Category α) :
    Produces (shapeBound n) (syntaxRules s n) := by
  cases n with
  | atom => exact boundAtom _
  | unary => exact boundedUnary _
  | expression min => exact boundedExpression s min
  | comparisons left prior => exact boundedComparisons s left prior
  | infixTail min left => exact boundedTail s min left
  | «postfix» left => exact boundedPostfix s left
  | slots mode => exact boundedSlots s mode
  | scope pl items => exact boundScope s pl items
  | opens => exact boundedOpens s
  | patterns | pattern | targets => exact .anything _ (fun _ => trivial)

theorem Read.boundedTarget (h : Read w (Grammar.target w.s) p a e) : dotSteps e ≤ 256 :=
  Bounded.limit (e := e) ((Driver.boundedTarget w.s).holds (everyBound w.s) h) |>.2

theorem Read.boundedList (h : Read w (part Category.opens) p a xs) : RowBound xs :=
  Produces.holds (P := RowBound) (everyBound w.s) h (givenPart fun _ next => next)

end

end RustM3.Driver
