import Proofs.BindingPower

/-! Terminating the postfix, power and infix tiers. Only the consumer's
binding power and the physical token boundary determine when infix
scanning stops. A comma can legally continue an item list without
continuing the item being parsed. -/

namespace RustM3.Machine

open Aeneas.Std katlang_kernel lexer parser reader expression Layout Recovery RustM2

variable {m : Parser} {text : Text} {xs : List Action} {p : Page}

def follows {r : Reader} (h : Aligned p r.tape) :=
  continues (h.left r.at.val) (p.word r.at.val) (p.word (r.at.val+1))
    (declares (h.cell r.at.val).head)

theorem readContinuation {r : Reader} (h : Aligned p r.tape) (le : r.at.val ≤ r.tape.end.val) :
    Reader.continues r = .ok (follows (r := r) h) := h.follows le

def postfixStart (k : Kind) :=
  k ∈ [Kind.Star,.LParen,.LBrace,.LBracket,.Colon,.Dot,.Tilde]

theorem stopPostfix (h : Aligned p m.input.tape) (le : m.input.at.val ≤ m.input.tape.end.val)
    (live : m.input.stopped = false) {n : raw.Node} (done : m.result = some n)
    (stop : ¬postfixStart (p.word m.input.at.val).kind ∨ follows (r := m.input) h = false) :
    Steps text m (.Expr .Postfix::xs) m xs := by
  apply Steps.keep live
  intro s _
  simp [dispatch,Parser.parse_expression,Parser.postfix,readContinuation h le,
    current h,Parser.last,done]
  intro go
  have ne := stop.resolve_right (by simp [go])
  cases k : (p.word m.input.at.val).kind <;> first | rfl | simp [postfixStart,k] at ne

theorem stopPower (h : Aligned p m.input.tape) (le : m.input.at.val ≤ m.input.tape.end.val)
    (live : m.input.stopped = false)
    (stop : (p.word m.input.at.val).kind ≠ .Caret ∨ follows (r := m.input) h = false) :
    Steps text m (.Expr .Power::xs) m xs := by
  apply Steps.keep live
  intro s _
  simp [dispatch,Parser.parse_expression,Parser.power,readContinuation h le,check h]
  rcases stop with ne|off
  · simp [ne]
  simp [off]

def ends (k : Kind) (min : Nat) (active : Bool) :=
  priority k = 0 ∨ priority k < min ∨ active = false

theorem stopOperators (h : Aligned p m.input.tape) (le : m.input.at.val ≤ m.input.tape.end.val)
    (live : m.input.stopped = false) (min : Usize)
    (stop : ends (p.word m.input.at.val).kind min.val (follows (r := m.input) h)) :
    Steps text m (.Expr (.Operators min)::xs) m xs := by
  obtain ⟨i,get,power⟩ := priorityValue (p.word m.input.at.val).kind
  apply Steps.keep live
  intro s _
  simp [dispatch,Parser.parse_expression,Parser.operators,current h,get,eqval,
    UScalar.lt_equiv,power,readContinuation h le]
  unfold ends at stop
  rcases stop with zero|low|off
  · simp [zero]
  · simp [low]
  simp [off]

def release (m : Parser) :=
  {m with input := over (over m.input 1#usize) 1#usize}

def Boundary (k : Kind) :=
  k ∈ [Kind.EndOfFile,.RParen,.RBracket,.RBrace,.Comma,.Semicolon,.Identifier]

theorem boundary (k : Kind) (atEnd : Boundary k) :
    ¬postfixStart k ∧ k ≠ .Caret ∧ priority k = 0 := by
  simp [Boundary] at atEnd
  rcases atEnd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [postfixStart,priority]

theorem endItem (h : Aligned p m.input.tape) (le : m.input.at.val ≤ m.input.tape.end.val)
    (live : m.input.stopped = false) {n : raw.Node} (done : m.result = some n)
    (atEnd : Boundary (p.word m.input.at.val).kind) (min : Usize) :
    Steps text m (tails min xs) (release m) xs := by
  obtain ⟨a,b,c⟩ := boundary _ atEnd
  apply (stopPostfix h le live done (.inl a)).trans
  apply (stopPower h le live (.inl b)).trans
  apply (exit live).trans
  apply (stopOperators (m := {m with input := over m.input 1#usize}) h le live min (.inl c)).trans
  exact exit live

end RustM3.Machine
