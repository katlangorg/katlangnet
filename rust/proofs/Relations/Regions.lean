import Relations.Lines

/-! The declaration lookahead grammar consumes a balanced prefix of a
physical token stream. These rules cover successful, partial, missing
and wrongly nested delimiter runs. They use no memo or parser cursor. -/

namespace RustM3.Layout
open katlang_kernel lexer

inductive Region (p : Page) : Nat → Nat → Prop where
  | empty (i) : Region p i i
  | atom {i j} :
    ¬opener (p.word i).kind → ¬closer (p.word i).kind →
    (p.word i).kind ≠ .EndOfFile → Region p (i+1) j → Region p i j
  | group {i r j} :
    Surrounds (p.word i).kind (p.word r).kind →
    Region p (i+1) r → Region p (r+1) j → Region p i j

structure Boundary (p : Page) (i stop : Nat) : Prop where
  balanced : Region p i stop
  maximal : ∀ j, Region p i j → j ≤ stop
  atClose : ∀ j, Region p i j → closer (p.word j).kind → stop = j

def sameRun (t n : Token) : Prop :=
  (t.kind = .Star ∧ n.kind = .Star ∧ t.line = n.line) ∨ (t.kind = .Tilde ∧ n.kind = .Tilde)

def Streak (p : Page) (i j : Nat) : Prop :=
  i < j ∧ j ≤ p.words.length ∧
  (∀ k, i ≤ k → k+1 < j → sameRun (p.word k) (p.word (k+1))) ∧
  ¬sameRun (p.word (j-1)) (p.word j)

end RustM3.Layout
