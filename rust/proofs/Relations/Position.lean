import Relations.Document
import Relations.Observation

/-! A coordinate is the result of reading exactly the preceding units.
A stored token supplies a fast equivalent coordinate at every offset in
the closed interval between its boundaries. Its text is still half open. -/

namespace RustM3.Location

open Aeneas.Std katlang_kernel RustM2 lexer

def atOffset (xs : List U16) (n : Nat) : Nat × Nat :=
  (xs.take n).foldl advance (1,1)

def Within (xs : List U16) (t : Token) : Prop :=
  t.span.start.val ≤ t.span.end.val ∧ t.span.end.val ≤ xs.length ∧
  ∀ n, t.span.start.val ≤ n → n ≤ t.span.end.val →
    atOffset xs n = (t.line.val,t.column.val + (n-t.span.start.val))

def OnPage (xs : List U16) (ts : List Token) : Prop :=
  (∀ t ∈ ts, Within xs t) ∧
  List.Pairwise (fun a b => a.span.end.val ≤ b.span.start.val) ts

abbrev Reach (ts : List Token) (n : Nat) : Prop :=
  ∃ t ∈ ts, t.span.start.val ≤ n ∧ n ≤ t.span.end.val

def AlignedText : Prop :=
  ∀ text cap, ∃ l, lexer.tokenize text cap = .ok l ∧ OnPage text.val l.items.val

def Coordinates : Prop :=
  ∀ (text : Text) (i : Usize), text.val.length ≤ 2097152 → i.val ≤ text.val.length →
    ∃ p, source.position text i = .ok (.Ok p) ∧ (p.line.val,p.column.val) = atOffset text.val i.val

def Supplied (ts : List Token) (s : Option source.Span) : Prop :=
  match s with
  | none => True
  | some span =>
    span.start.val ≤ span.end.val ∧ Reach ts span.start.val ∧ Reach ts span.end.val

abbrev Spot := Option ((Nat × Nat) × (Nat × Nat))

def locate (xs : List U16) (s : Option source.Span) : Spot :=
  s.map fun a => (atOffset xs a.start.val,atOffset xs a.end.val)

def Lexical : Prop :=
  ∀ text cap, ∃ l, lexer.tokenize text cap = .ok l ∧ OnPage text.val l.items.val ∧
    ∀ d ∈ l.diagnostics.prefix.val, Supplied l.items.val d.location

end RustM3.Location
