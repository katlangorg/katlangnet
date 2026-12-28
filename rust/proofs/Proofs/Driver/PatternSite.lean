import Proofs.Driver.ParserState
import Proofs.Driver.WritePatterns

/-! Non-overlapping spelling intervals on the significant token page. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine patterns

section

variable {w : SourceFile} {a : Point}

def offset (w : SourceFile) (i : Nat) := (w.s.word i).span.start.val

theorem endBefore {i j : Nat} (w : SourceFile) (lt : i < j)
    (bound : j ≤ w.s.page.words.length) :
    (w.s.word i).span.end.val ≤ offset w j := by
  have pair := (Location.page w.start.lexical (by rfl)).1.2
  have order : List.Pairwise (fun a b : Token => a.span.end.val ≤ b.span.start.val)
      w.s.page.full := by
    rw [←w.start.location.visible,Layout.significant]
    exact pair.filter _
  have x := w.s.page.position i
  have y := w.s.page.position j
  simp only [min_eq_left (le_trans lt.le bound)] at x
  simp only [min_eq_left bound] at y
  obtain ⟨il,e⟩ := List.getElem?_eq_some_iff.mp x
  obtain ⟨jl,f⟩ := List.getElem?_eq_some_iff.mp y
  have before := List.pairwise_iff_getElem.mp order _ _ il jl lt
  rwa [e,f] at before

theorem offset_between (w : SourceFile) {i j : Nat} (le : i ≤ j) (bound : j ≤ w.s.page.words.length) :
    offset w i ≤ offset w j := by
  rcases Nat.lt_or_eq_of_le le with lt|rfl
  · exact (situated w i).1.trans (endBefore w lt bound)
  exact le_rfl

theorem offset_end (w : SourceFile) (i : Nat) :
    offset w i ≤ w.text.val.length :=
  (situated w i).1.trans (situated w i).2.1

def RangeAt (i j : Nat) (s : source.Span) : Prop :=
  i ≤ s.start.val ∧ s.start.val ≤ s.end.val ∧ s.end.val ≤ j

theorem RangeAt.widen {i j a b : Nat} {s : source.Span} (h : RangeAt i j s)
    (left : a ≤ i) (right : j ≤ b) : RangeAt a b s :=
  ⟨left.trans h.1,h.2.1,h.2.2.trans right⟩

theorem inRange {i j : Nat} (w : SourceFile) (lt : i < j)
    (bound : j ≤ w.s.page.words.length) :
    RangeAt (offset w i) (offset w j) (w.s.word i).span :=
  ⟨le_rfl,(situated w i).1,endBefore w lt bound⟩

end

/-! Binders occur in source order. String contents occupy disjoint intervals and numbers index the actual literal table. -/

section

variable {w : SourceFile} {t : raw.Tree} {p a : Point}

open RustM3.Lex

theorem hasWidth {xs i l c n ts ns ds} (g : Spells xs i l c n ts ns ds)
    (x : lexer.Token) (h : x ∈ ts) (ne : x.kind ≠ .EndOfFile) :
    x.span.start.val < x.span.end.val := by
  induction g with
  | eof ok =>
    obtain rfl := List.mem_singleton.mp h
    simp [ok.kind,eofAt] at ne
  | lf _ _ ih | space _ _ _ ih => exact ih h
  | token _ _ _ ok pos _ _ ih =>
    rcases List.mem_cons.mp h with rfl|e
    · rw [ok.start];exact pos
    exact ih e

theorem wordWidth (w : SourceFile) {i : Nat} (ne : (w.s.word i).kind ≠ .EndOfFile) :
    (w.s.word i).span.start.val < (w.s.word i).span.end.val :=
  hasWidth w.start.lexical _ (member w i) ne

def guardAt (w : SourceFile) (i j : Nat) : Pat → Prop
  | .bind s _ => RangeAt i j s ∧ s.start.val < s.end.val
  | .num _ n _ => n < w.initial.numbers.val.length
  | .string s _ => RangeAt i j s
  | _ => True

inductive Trail (w : SourceFile) : Nat → Nat → List Pat → Prop where
  | nil {i j} : i ≤ j → Trail w i j []
  | cons {i j k x xs} : i ≤ j → guardAt w i j x → Trail w j k xs → Trail w i k (x::xs)

variable {i j k l : Nat} {ps qs : List Pat} {x : Pat}

theorem extendGuard (h : guardAt w i j x) (le : k ≤ i) :
    guardAt w k j x := by
  cases x <;> first | exact h | exact ⟨h.1.widen le le_rfl,h.2⟩ | exact RangeAt.widen h le le_rfl

theorem Trail.le (h : Trail w i j ps) : i ≤ j := by
  induction h with
  | nil le => exact le
  | cons le _ _ ih => exact le.trans ih

theorem Trail.left (h : Trail w i j ps) (start : k ≤ i) : Trail w k j ps := by
  cases h with
  | nil le => exact .nil (start.trans le)
  | cons le g t => exact .cons (start.trans le) (extendGuard g start) t

theorem Trail.append (h : Trail w i j ps) (tail : Trail w j k qs) : Trail w i k (ps++qs) := by
  induction h with
  | nil le => exact tail.left le
  | cons le g _ ih => exact .cons le g (ih tail)

theorem Trail.right (h : Trail w i j ps) (last : j ≤ k) : Trail w i k ps := by
  simpa using h.append (.nil last)

abbrev InOrder (w : SourceFile) (p a : Point) (ps : List Pat) :=
  Trail w (offset w p.index) (offset w a.index) (flattened ps)

theorem inOrderOne (le : p.index ≤ a.index) (bound : a.index ≤ w.s.page.words.length)
    (g : guardAt w (offset w p.index) (offset w a.index) x) (leaf : descendants x = []) :
    InOrder w p a [x] := by
  unfold InOrder
  rw [flattened,leaf,List.nil_append,flattened]
  exact .cons (offset_between w le bound) g (.nil le_rfl)

end

/-! A raw string content span stays strictly past its opening quote and inside the token. -/

section

variable {w : SourceFile} {u : raw.Tree}

open RustM3.Lex

theorem contentBounds {xs i l c n j u x} (shape : TokenAt x i l c (classify xs i n u))
    (kind : x.kind = .StringLiteral) (payload : x.payload = .Content j) :
    RangeAt x.span.start.val x.span.end.val j := by
  have k := shape.kind.symm.trans kind
  have raw := shape.payload
  rw [payload] at raw
  unfold RangeAt
  rw [shape.start,shape.stop]
  unfold RustM3.Lex.classify at k raw ⊢
  split
  next test =>
    rw [ite_eq_left test] at raw
    simp [quoted,data] at raw
    simp only [quoted];omega
  next test =>
    rw [ite_eq_right test] at k
    split at k
    · simp [numeral] at k
    split at k
    · simp only [reservedWord,keyword] at k
      split_ifs at k
    exact False.elim ((symbolOther i u xs[i+1]?).2 k)

theorem contentsInside {xs i l c n ts ns ds} (g : Spells xs i l c n ts ns ds)
    (x : lexer.Token) (h : x ∈ ts) (kind : x.kind = .StringLiteral) {j}
    (payload : x.payload = .Content j) :
    RangeAt x.span.start.val x.span.end.val j := by
  induction g with
  | eof ok =>
    obtain rfl := List.mem_singleton.mp h
    simp [ok.kind,eofAt] at kind
  | lf _ _ ih | space _ _ _ ih => exact ih h
  | token _ _ _ ok _ _ _ ih =>
    rcases List.mem_cons.mp h with rfl|e
    · exact contentBounds ok kind payload
    exact ih e

theorem contentRange {i j : Nat} {s : source.Span} (w : SourceFile) (lt : i < j)
    (bound : j ≤ w.s.page.words.length) (kind : (w.s.word i).kind = .StringLiteral)
    (payload : (w.s.word i).payload = .Content s) :
    RangeAt (offset w i) (offset w j) s :=
  (contentsInside w.start.lexical _ (member w i) kind payload).widen le_rfl (endBefore w lt bound)

end

end RustM3.Driver
