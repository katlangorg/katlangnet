import Relations.Regions

/-! Line-local declaration heads. An arbitrary run is specified by
its inclusive left endpoint and first non-member. A clause requires the
actual matching close, rather than a prefix that only looks like a head. -/
namespace RustM3.Layout
open Aeneas.Std katlang_kernel lexer

def Mark (p : Page) (i j : Nat) : Prop :=
  (p.word j).kind = .Star ∧ (p.word j).line = (p.word i).line

def After (p : Page) (i j : Nat) : Prop :=
  i < j ∧ j ≤ p.words.length ∧ (∀ k, i < k → k < j → Mark p i k) ∧ ¬Mark p i j

def Equals (p : Page) (i j : Nat) : Prop :=
  (p.word j).kind = .Equals ∧ (p.word j).line = (p.word i).line

def Clause (p : Page) (i r : Nat) : Prop :=
  (p.word (i+1)).kind = .LParen ∧ (p.word (i+1)).line = (p.word i).line ∧
  Region p (i+2) r ∧ (p.word r).kind = .RParen ∧
  ∃ e, After p r e ∧ Equals p r e

def MaybeClose (p : Page) (i : Nat) (o : Option layout.Index) : Prop :=
  (∀ r, o = some r → Clause p i r.val) ∧
  (∀ r, Clause p i r → o.map UScalar.val = some r)

end RustM3.Layout
