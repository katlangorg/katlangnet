import Proofs.Tags
import Proofs.LinePolicy

/-! A delimiter obligation is a stack of expected tokens, one per
currently open production. The compact counters record multiplicities.
Foregoing a token is progress because the corresponding production
returns. No closer is both discarded and promised to an enclosing owner. -/

namespace RustM3.Recovery

open Aeneas.Std katlang_kernel lexer recovery RustM3.Layout

def expected : End → Kind
  | .Paren => .RParen
  | .Bracket => .RBracket
  | .Brace => .RBrace

structure Matches (s : Owed) (stack : List End) : Prop where
  paren : s.paren.val = (stack.map expected).count .RParen
  bracket : s.bracket.val = (stack.map expected).count .RBracket
  brace : s.brace.val = (stack.map expected).count .RBrace

def close (k : Kind) (w : End) (stack : List End) : Close :=
  if k = expected w then .Here
  else if k ∈ [.RParen,.RBracket,.RBrace] ∧ k ∉ stack.map expected then .Wrong
  else .Leave

theorem empty : ∃ s, Owed.empty = .ok s ∧ Matches s [] := by
  refine ⟨_,rfl,?_⟩
  constructor <;> simp

theorem push {s : Owed} {stack : List End} (h : Matches s stack) (w : End)
    (room : stack.length < Usize.max) :
    ∃ r, Owed.enter s w = .ok r ∧ Matches r (w::stack) := by
  have bound (k : Kind) : (stack.map expected).count k < Usize.max := by
    have := List.count_le_length (a := k) (l := stack.map expected)
    simp only [List.length_map] at this
    omega
  have a := add_val s.paren 1#usize (by simpa [h.paren] using bound .RParen)
  have b := add_val s.bracket 1#usize (by simpa [h.bracket] using bound .RBracket)
  have c := add_val s.brace 1#usize (by simpa [h.brace] using bound .RBrace)
  cases w <;> simp [Owed.enter,lift] <;> constructor <;>
    simp [a,b,c,h.paren,h.bracket,h.brace,expected]

theorem pop {s : Owed} {w : End} {stack : List End} (h : Matches s (w::stack)) :
    ∃ r, Owed.exit s w = .ok r ∧ Matches r stack := by
  cases w <;> simp [Owed.exit,lift] <;> constructor <;>
    simp [sub_val,h.paren,h.bracket,h.brace,expected]

theorem owner {s : Owed} {stack : List End} (h : Matches s stack) (k : Kind) :
    Owed.owns s k = .ok (decide (k ∈ stack.map expected)) := by
  have member (k : Kind) (m : k ∈ stack.map expected) :
      k = .RParen ∨ k = .RBracket ∨ k = .RBrace := by
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp m
    cases d <;> simp [expected]
  cases k <;> simp [Owed.owns,UScalar.lt_equiv,h.paren,h.bracket,h.brace,List.count_pos_iff,-List.mem_map]
  all_goals intro m; have := member _ m; simp at this

theorem expect {s : Owed} {stack : List End} (h : Matches s stack) (w : End) (t : Token) :
    Owed.decide s w t = .ok (close t.kind w stack) := by
  have e : End.kind w = .ok (expected w) := by cases w <;> rfl
  obtain ⟨b,read,eq⟩ := isClose t.kind
  simp only [Owed.decide,e,bind_ok,sameKind,decide_eq_true_iff,read,owner h,close]
  simp [eq,closer,-List.mem_map]
  split_ifs <;> simp_all [-List.mem_map]

theorem owed_wrong {s : Owed} {stack : List End} (h : Matches s stack) (w : End) (t : Token)
    (diff : t.kind ≠ expected w) (promised : t.kind ∈ stack.map expected) :
    Owed.decide s w t = .ok .Leave := by
  rw [expect h]
  simp [close,diff,promised]

end RustM3.Recovery
