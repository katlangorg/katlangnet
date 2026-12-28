import Relations.Inference
import Relations.Clauses
import Relations.Roles
import Relations.Split

/-! Syntactic attributes for the source grammar. The page omits comments
and bad tokens. A second relation records the intervening raw positions,
so recovery can use one already-reported character in place of a missing
expression. No raw tree, cursor implementation or continuation is an
input to the grammar. -/

namespace RustM3.Grammar

open Aeneas.Std katlang_kernel lexer Layout

abbrev Span := source.Span

def ceiling : reader.Profile → Nat
  | .Reference => 384
  | .Nested used => 384 - used.val
  | .Native => 8192

structure Source where
  text : Clauses.Input
  page : Page
  budget : Nat
  rawTokens : List Token
  trivia : List (Nat × Option Nat × Nat)
  label : Nat → layout.Head
  decoration : Nat → Bool
  splitAt : Nat → Bool

def Decorated (p : Page) (i : Nat) : Prop :=
  (p.word i).kind = .Tilde ∧ ∃ j, Streak p i j ∧ (p.word j).kind = .Dot

structure OnPage (s : Source) (text : Units) (ts : List Token) (ns : List (Nat × Nat))
    (profile : reader.Profile) : Prop where
  units : s.text = ⟨text.val,ns⟩
  raw : s.rawTokens = ts
  limit : s.budget = ceiling profile
  visible : significant ts = s.page.full
  gaps : View ts 0 none 0 s.trivia
  heads : ∀ i, Role s.page i (s.label i)
  decor : ∀ i, s.decoration i = true ↔ Decorated s.page i
  split : ∀ i, s.splitAt i = true ↔ Recovery.splitHead s.page i

def Source.word (s : Source) := s.page.word

def Source.missed (s : Source) (i : Nat) : Option Token := do
  let (_,some n,_) ← s.trivia[i]? | none
  s.rawTokens[n]?

def Source.previous (s : Source) (i : Nat) :=
  if i = 0 then (s.missed i).getD (s.word 0) else s.word (i-1)

def Source.faults (s : Source) (i : Nat) :=
  (s.trivia[i]?.map (fun r => r.2.2)).getD 0

def Source.before (s : Source) (i : Nat) : Token :=
  let rawIndex := (s.trivia[i]?.map Prod.fst).getD 0
  s.rawTokens[rawIndex-1]?.getD s.page.eof

def Source.canContinue (s : Source) (i : Nat) : Bool :=
  continues (s.previous i) (s.word i) (s.word (i+1)) (declares (s.label i))

def Source.same (s : Source) (i : Nat) : Bool :=
  decide ((s.word i).line = (s.previous i).line)

def Source.spreads (s : Source) (i : Nat) (used : Option source.Offset) : Bool :=
  let prior := s.before i
  let operand := if prior.kind = .Bad ∧ used = some prior.span.start then prior else s.previous i
  spread operand (s.word i) (s.word (i+1)) (declares (s.label (i+1))) (s.decoration (i+1))

def Source.spelling (s : Source) (loc : Span) : List U16 :=
  (s.text.units.take loc.end.val).drop loc.start.val

/-- An ordinal spelling denotes a complete source interval. A truncated
prefix of a range ending outside the source cannot spell a keyword. -/
def Source.spells (s : Source) (loc : Span) (word : String) : Bool :=
  decide (loc.start.val ≤ loc.end.val ∧ loc.end.val ≤ s.text.units.length ∧
    s.spelling loc = RustM2.Encoding.units word)

def adjacent (a b : Token) := decide (a.span.end.val = b.span.start.val)

def across (a b : Span) : Span := ⟨a.start,b.end⟩

def after (t : Token) : Span := ⟨t.span.end,t.span.end⟩

def terminal (k : Kind) : Bool := match k with
  | .RParen | .RBrace | .RBracket | .EndOfFile => true
  | _ => false

end RustM3.Grammar
