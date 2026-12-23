import Relations.Layout
import Proofs.Coordinates

/-! Q-65 continuation and the star decision. The table covers every
token, including those that cannot begin an operand. -/

namespace RustM3.Layout

open Aeneas.Std katlang_kernel lexer

set_option maxHeartbeats 2400000

theorem isClose (k : Kind) :
    ∃ b, layout.closer k = .ok b ∧ (b = true ↔ closer k) := by
  cases k <;> simp [layout.closer,closer]

def matchFor (k : Kind) : Option Kind :=
  match k with
  | .LParen => some .RParen
  | .LBracket => some .RBracket
  | .LBrace => some .RBrace
  | _ => none

theorem closes (k t : Kind) :
    ∃ b, layout.closes k t = .ok b ∧ (b = true ↔ Surrounds k t) := by
  have eq : Surrounds k t ↔ matchFor k = some t := by
    constructor
    · intro h; cases h <;> rfl
    · intro h; cases k <;> simp [matchFor] at h <;> subst t <;> constructor
  rw [eq]
  cases k <;> try exact ⟨false,rfl,by simp [matchFor]⟩
  all_goals cases t <;> simp [layout.closes,matchFor]

theorem priorityValue (k : Kind) : ∃ n, layout.precedence k = .ok n ∧ n.val = priority k := by
  cases k <;> simp [layout.precedence,priority]

theorem startsAt (k : Kind) : layout.starts k = .ok (starts k) := by
  cases k <;> rfl

theorem unaryStart (k : Kind) : layout.unary k = .ok (unary k) := by
  cases k <;> simp [layout.unary,startsAt,unary,starts]

theorem across (k : Kind) : layout.across k = .ok (crosses k) := by
  cases k <;> simp [layout.across,layout.precedence,crosses,priority,UScalar.lt_equiv]

theorem canStand (t n : Token) : layout.independent t n = .ok (alone t n) := by
  cases t with
  | mk k s l c p f =>
    cases k <;> simp [layout.independent,alone,startsAt,unaryStart,adjacency]
    cases unary n.kind <;> simp

theorem continuation (p t n : Token) (d : Bool) :
    layout.continues p t n d = .ok (continues p t n d) := by
  simp only [layout.continues,RustM2.eqval,continues]
  split
  · cases t with
    | mk k s l c v f =>
      cases k <;> simp [sameLine,across]
  · simp [across,canStand]
    cases crosses t.kind <;> cases d <;> simp

theorem star (p t n : Token) (d g : Bool) :
    layout.postfix p t n d g = .ok (spread p t n d g) := by
  unfold layout.postfix spread
  cases n with
  | mk k s l c v f =>
    cases k <;> simp [endToken,bne_iff_ne,RustM2.eqval,unaryStart,unary,starts,adjacency]
    all_goals split_ifs <;> simp_all

end RustM3.Layout
