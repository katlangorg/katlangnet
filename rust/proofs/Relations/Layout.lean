import Relations.Document

/-! Supplemental syntactic judgements. These describe significant token
lists, independent of any cursor or memo. Head witnesses can cover only
a prefix and do not consume it. A balanced region may itself contain LF. -/

namespace RustM3.Layout

open Aeneas.Std katlang_kernel lexer

def skipped (t : Token) : Bool := match t.kind with
  | .Comment | .Bad => true
  | _ => false

def significant (ts : List Token) := ts.filter (fun t => !skipped t)

def badBefore (t : Token) (i : Nat) (prev : Option Nat) : Option Nat :=
  match t.kind with
  | .Bad => some i
  | _ => prev

def countFault (t : Token) := t.fault.isSome.toNat

/-- The gap before each significant token records its last bad unit and the cumulative fault count. -/
inductive View :
    List Token → Nat → Option Nat → Nat → List (Nat × Option Nat × Nat) → Prop where
  | done {i b f} : View [] i b f []
  | skip {t ts i b f xs} : skipped t = true →
    View ts (i+1) (badBefore t i b) (f + countFault t) xs →
    View (t::ts) i b f xs
  | keep {t ts i b f xs} : skipped t = false →
    View ts (i+1) none (f + countFault t) xs →
    View (t::ts) i b f ((i,b,f+countFault t)::xs)

inductive Surrounds : Kind → Kind → Prop where
  | paren : Surrounds .LParen .RParen
  | list : Surrounds .LBracket .RBracket
  | block : Surrounds .LBrace .RBrace

def closer (k : Kind) := k = .RParen ∨ k = .RBracket ∨ k = .RBrace

def opener (k : Kind) := k = .LParen ∨ k = .LBracket ∨ k = .LBrace

inductive Balanced : List Token → Prop where
  | empty : Balanced []
  | atom {t : Token} {ts} : ¬opener t.kind → ¬closer t.kind → t.kind ≠ .EndOfFile →
    Balanced ts → Balanced (t::ts)
  | region {l r : Token} {ts us} :
    Surrounds l.kind r.kind → Balanced ts → Balanced us → Balanced (l::ts ++ r::us)

def onLine (xs : List Token) (n : Nat) := ∀ t ∈ xs, t.line.val = n

def marks (k : Kind) (xs : List Token) := ∀ t ∈ xs, t.kind = k

inductive TargetList : List Token → Prop where
  | last {xs ys} {t : Token} : marks .Star xs → t.kind = .Identifier → marks .Star ys →
    TargetList (xs ++ t::ys)
  | cons {xs ys zs} {t c : Token} :
    marks .Star xs → t.kind = .Identifier → marks .Star ys → c.kind = .Comma →
    TargetList zs → TargetList (xs ++ t::ys ++ c::zs)

def assignment (ts : List Token) :=
  ∃ (xs : List Token) (e : Token) (rest : List Token), ts = xs ++ e::rest ∧ TargetList xs ∧
    onLine xs e.line.val ∧ e.kind = .Equals

def binding (ts : List Token) :=
  assignment ts ∧ ((ts.head?.map Token.kind) = some .Star ∨
    ∃ (xs : List Token) (c : Token) (rest : List Token), ts = xs ++ c::rest ∧ c.kind = .Comma ∧
      TargetList xs ∧ onLine xs c.line.val)

def property (ts : List Token) :=
  ∃ (t : Token) (xs : List Token) (e : Token) (rest : List Token), ts = t::xs ++ e::rest ∧ t.kind = .Identifier ∧
    marks .Star xs ∧ onLine (t::xs) e.line.val ∧ e.kind = .Equals

def clause (ts : List Token) (r : Token) :=
  ∃ (id l : Token) (inside xs : List Token) (e : Token) (rest : List Token),
    ts = id::l::inside ++ r::xs ++ e::rest ∧ id.kind = .Identifier ∧
    id.line = l.line ∧ l.kind = .LParen ∧ Balanced inside ∧ r.kind = .RParen ∧
    marks .Star xs ∧ onLine (r::xs) e.line.val ∧ e.kind = .Equals

def priority : Kind → Nat
  | .KeywordOr => 1
  | .KeywordXor => 2
  | .KeywordAnd => 3
  | .LessThan | .GreaterThan | .LessEqual | .GreaterEqual | .EqualEqual | .BangEqual => 5
  | .Plus | .Minus => 6
  | .Star | .Slash | .KeywordDiv | .KeywordMod => 7
  | _ => 0

def starts (k : Kind) : Bool := match k with
  | .Number | .StringLiteral | .KeywordTrue | .KeywordFalse | .Identifier | .Minus
  | .KeywordNot | .Tilde | .LParen | .LBrace | .LBracket | .KeywordOpen => true
  | _ => false

def unary (k : Kind) : Bool := match k with
  | .KeywordNot | .KeywordOpen => false
  | _ => starts k

def alone (t n : Token) : Bool := match t.kind with
  | .Minus => unary n.kind && decide (t.span.end.val = n.span.start.val)
  | _ => starts t.kind

def crosses (k : Kind) : Bool := match k with
  | .Dot | .Comma | .Caret => true
  | _ => priority k > 0

def sameLine (k : Kind) : Bool := match k with
  | .LParen | .LBrace | .LBracket | .Colon | .Tilde => true
  | _ => crosses k

def continues (p t n : Token) (declares : Bool) : Bool :=
  if t.line.val = p.line.val then sameLine t.kind
  else crosses t.kind && !declares && !(alone t n)

def endToken : Kind → Bool
  | .EndOfFile => true
  | _ => false

def spread (prev star next : Token) (declares decoration : Bool) : Bool :=
  if next.line.val ≠ star.line.val ∨ endToken next.kind then
    decide (prev.span.end.val = star.span.start.val)
  else !(unary next.kind) || declares || decoration

def declares : layout.Head → Bool
  | .None => false
  | _ => true

end RustM3.Layout
