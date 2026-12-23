import Proofs.Driver.TokenCursor
import Proofs.PagePosition

/-! Local introduction rules for source derivations. Each read relates specific starting and ending attributes. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar

section

variable {w : SourceFile} {p a : Point}

abbrev Read (w : SourceFile) {α : Type} (rule : Judgement α) (p a : Point) (x : α) : Prop :=
  Derives (syntaxRules w.s) rule p (.endOf a x)

abbrev Quit (w : SourceFile) {α : Type} (rule : Judgement α) (p a : Point) : Prop :=
  Derives (syntaxRules w.s) rule p (.halted a)

variable {α β : Type} {x : α} {y : β} {act : Judgement α} {f : α → Judgement β} {b : Point}

theorem Read.seq (first : Read w act p a x) (second : Read w (f x) a b y) :
    Read w (act >>= f) p b y := thenDo first second

theorem Read.abort (first : Read w act p a x) (second : Quit w (f x) a b) :
    Quit w (act >>= f) p b := thenDo first second

theorem Quit.seq (first : Quit w act p a) :
    Quit w (act >>= f) p a := terminate first

theorem seen (w : SourceFile) (p : Point) : Read w see p p p := now p

theorem moved (w : SourceFile) (p a : Point) : Read w (give a) p a () := changeTo p a
theorem pos (w : SourceFile) (p : Point) : Read w position p p p.index := .view (.value _ _)
theorem look (w : SourceFile) (p : Point) : Read w (peek w.s) p p (w.s.word p.index) :=
  .view (.value _ _)
theorem lastWord (w : SourceFile) (p : Point) :
    Read w (preceding w.s) p p (w.s.previous p.index) := .view (.value _ _)
theorem eat (w : SourceFile) (p : Point) :
    Read w (consume w.s) p (advancePoint w p) (w.s.word p.index) :=
  .view (.pass (.value _ _))
theorem own (w : SourceFile) (p : Point) :
    Read w (claim w.s) p (ownedBy w p) () := .view (.pass (.value _ _))
theorem discard (w : SourceFile) (p : Point) :
    Read w (skip w.s) p (ownedBy w (advancePoint w p)) () := .view (.pass (.view (.pass (.value _ _))))
theorem emit (w : SourceFile) (p : Point) (d : Detail) (loc : source.Span) (severity : Severity) :
    Read w (tell d loc severity) p (said p ⟨d,some loc,severity⟩) () :=
  .view (.pass (.value _ _))

theorem error (w : SourceFile) (p : Point) (why : Problem) (loc : source.Span)
    (h : Plain why := by trivial) :
    Read w (issue why loc h) p (said p (Grammar.report why loc h)) () :=
  .view (.pass (.value _ _))

theorem failOn (w : SourceFile) (p : Point) (why : Problem) (loc : source.Span)
    (h : Plain why := by trivial) :
    Quit w (stop (α := α) why loc h) p (said p (Grammar.report why loc h)) :=
  .view (.pass (.stop _))

end

/-! Returning to a caller can leave an outstanding token at the current position. -/

section

variable {w : SourceFile} {p : Point} {v : Reader}

open recovery

def AtEnd (w : SourceFile) (p : Point) := w.s.word p.index
def Missed (w : SourceFile) (p : Point) (k : Kind) :=
  said p (Grammar.report (.Expected k (AtEnd w p).kind) (AtEnd w p).span)

theorem expected_ne (e : End) : Recovery.expected e ≠ .EndOfFile := by
  cases e <;> simp [Recovery.expected]

theorem expected_injective : Function.Injective Recovery.expected := by
  intro e f h;cases e <;> cases f <;> simp [Recovery.expected] at *

theorem released {e : End} (h : Cursor w p v) (promised : p.expected = Recovery.expected e :: rest) :
    ∃ cs, Recovery.Matches v.owed (e::cs) ∧ cs.map Recovery.expected = rest := by
  obtain ⟨cs,ok,eq⟩ := h.opens
  rw [promised] at eq
  cases cs with
  | nil => contradiction
  | cons c cs =>
    obtain ⟨same,tail⟩ := List.cons.inj eq
    rw [expected_injective same] at ok
    exact ⟨cs,ok,tail⟩

theorem handling {k : Kind} (h : (AtEnd w p).kind ≠ k)
    (notTaken : ¬ (terminal (AtEnd w p).kind = true ∧ (AtEnd w p).kind ≠ .EndOfFile ∧
      (AtEnd w p).kind ∉ p.expected)) :
    Derives (syntaxRules w.s) (closer w.s k) p (.endOf (Missed w p k) ()) := by
  unfold closer
  refine Derives.view ?_
  simp only [AtEnd] at h notTaken
  dsimp only [join]
  rw [ite_eq_right h]
  refine .view (.pass ?_)
  dsimp only [join]
  rw [ite_eq_right (by simpa [Bool.and_eq_true, and_assoc, bne_iff_ne] using notTaken)]
  exact .value _ _

end

/-! A second coordinate of progress for recovery without advancement of the significant token cursor. -/

section

variable {w : SourceFile} {p a : Point}

/-- A second progress coordinate, the last rejected unit taken as a
stand-in. It contributes at most one step per source unit, even if a
production returns without consuming the current significant token. -/
def mark : Option source.Offset → Nat
  | none => 0
  | some i => min (i.val+1) 2097153

def positionOf (p : Point) := p.index + mark p.used

theorem mark_bound (p : Point) : mark p.used ≤ 2097153 := by
  cases p.used <;> simp [mark]

theorem mark_step {o : Option source.Offset} {x : Token} {bad : Option Token} {l : Option Line}
    (eq : Recovery.substitute bad o l = some x) :
    mark o ≤ mark (some x.span.start) := by
  cases o with
  | none => exact Nat.zero_le _
  | some i =>
    obtain ⟨_,site⟩ := Option.filter_eq_some_iff.mp eq
    simp at site
    simp only [mark];omega

theorem from_raw (w : SourceFile) {i : Nat} {x : Token} (eq : w.s.missed i = some x) :
    x ∈ w.initial.input.tape.tokens.val := by
  unfold Source.missed at eq
  cases atI : w.s.trivia[i]? <;> rw [atI] at eq
  case none => contradiction
  case some gap =>
    obtain ⟨k,opt,n⟩ := gap
    cases opt with
    | none => contradiction
    | some j =>
      have pos : w.s.rawTokens[j]? = some x := eq
      rw [w.start.location.raw] at pos
      exact List.mem_of_getElem? pos

theorem mark_strict {o : Option source.Offset} {x : Token} {l : Option Line} {i : Nat}
    (eq : Recovery.substitute (w.s.missed i) o l = some x) :
    mark o < mark (some x.span.start) := by
  obtain ⟨raw,site⟩ := Option.filter_eq_some_iff.mp eq
  have inside := (Location.page w.start.lexical (by rfl)).1.1 _ (from_raw w raw)
  have size := inside.1.trans (inside.2.1.trans w.start.bound)
  cases o <;> simp [mark] at site ⊢; omega

end

end RustM3.Driver
