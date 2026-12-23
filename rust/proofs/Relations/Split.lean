import Relations.Lines

/-! A split declaration is recognized from the physical line prefix. -/

namespace RustM3.Recovery

open katlang_kernel RustM3.Layout

def begins (p : Page) (l i : Nat) := i = 0 ∨ (p.word (i-1)).line.val < l

/-- A line prefix ending at i can close the d pending right
parentheses. At depth zero the caller supplies the first right
parenthesis. The outermost left parenthesis has to open the line. -/
inductive HeadPrefix (p : Page) (l : Nat) : Nat → Nat → Prop where
  | more {i d} : (p.word i).line.val = l → (p.word i).kind ≠ .Equals →
      (p.word i).kind ≠ .RParen → (p.word i).kind ≠ .LParen →
      HeadPrefix p l i d → HeadPrefix p l (i+1) d
  | right {i d} : (p.word i).line.val = l → (p.word i).kind = .RParen →
      HeadPrefix p l i (d+1) → HeadPrefix p l (i+1) d
  | left {i d} : (p.word i).line.val = l → (p.word i).kind = .LParen →
      1 < d → HeadPrefix p l i (d-1) → HeadPrefix p l (i+1) d
  | first {i d} : (p.word i).line.val = l → (p.word i).kind = .LParen →
      d ≤ 1 → begins p l i → HeadPrefix p l (i+1) d

def splitHead (p : Page) (i : Nat) :=
  let l := (p.word i).line.val
  begins p l i ∨ (p.word (i-1)).kind = .RParen ∧ HeadPrefix p l i 0

end RustM3.Recovery
