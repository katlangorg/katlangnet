import Relations.Attributes

/-! Expression grammar, from comma precedence through right-associative powers. Each nonterminal synthesizes source extents independently of any representation. -/

namespace RustM3.Grammar

open Aeneas.Std katlang_kernel lexer diagnostics Layout Storage

def located (f : Syntax.Form) (loc : Span) : Term := .mk f (Syntax.atSpan loc)

def hole (loc : Span) : Term := located .placeholder loc

def extent (s : Source) (e : Term) (i : Nat) : Span :=
  let last := (s.previous i).span
  match e.site.extent with
  | none => last
  | some loc => across loc last

def chained (s : Source) (f : Syntax.Form) (left : Term) (child : Nat)
    (blame : Span) : Judgement Term := do
  if child ≥ 256 then return ← stop .Chain blame
  let i ← position
  let loc := extent s left i
  pure (.mk f (Syntax.atSpan loc (child+1)))

def underlying : Term → Term
  | .mk (.spread inner _) _ => underlying inner
  | e => e

def operand (s : Source) (e : Term) (why : Problem := .MisplacedSpread)
    (h : Plain why := by trivial) : Judgement Term := do
  if Syntax.isSpread e then
    let t ← peek s
    issue why (e.site.extent.getD t.span) h
  pure (underlying e)

def prefixTerm (s : Source) (op : Token) (e : Term) : Judgement Term := do
  let rhs ← operand s e
  pure (located (.unary op.kind rhs) (across op.span (← preceding s).span))

def negation (s : Source) : Judgement Term := do
  let op ← consume s
  prefixTerm s op (← part (.expression 4))

def expression (s : Source) (min : Nat) : Judgement Term :=
  weighted s 1 none do
    let t ← peek s
    let lhs ← if min ≤ 4 ∧ t.kind = .KeywordNot then negation s else part .unary
    part (.infixTail min lhs)

def productRight (s : Source) (t n : Token) (right : Term) : Judgement Term :=
  if t.kind = .Star ∧ t.line.val < n.line.val then operand s right .ContinuedSpread
  else operand s right

def combine (s : Source) (t n : Token) (left right : Term) : Judgement Term := do
  let a ← operand s left
  let b ← productRight s t n right
  chained s (.binary t.kind a b) a (max a.site.depth b.site.depth) t.span

def infixTail (s : Source) (min : Nat) (left : Term) : Judgement Term := do
  let i ← position
  let op := s.word i
  let power := priority op.kind
  if power = 0 ∨ power < min ∨ s.canContinue i = false then return left
  let term ← if power = 5 then part (.comparisons left []) else do
    let _ ← consume s
    combine s op (s.word (i+1)) left (← part (.expression (power+1)))
  part (.infixTail min term)

def comparisonHead (s : Source) (left : Term) (links : List Link) :=
  if links.isEmpty then operand s left else pure left

def comparisonTail (s : Source) (a : Term) (all : List Link) (t : Token) : Judgement Term := do
  let i ← position
  if priority (s.word i).kind = 5 ∧ s.canContinue i then
    return ← part (.comparisons a all)
  let child := all.foldl (fun n link => max n link.2.site.depth) a.site.depth
  chained s (.comparison a all) a child t.span

/-- All links on this level form one node. An earlier parenthesized
comparison is an operand, even when its own final link has the same
operator. -/
def comparisons (s : Source) (left : Term) (links : List Link) : Judgement Term := do
  let t ← consume s
  let right ← part (.expression 6)
  let a ← comparisonHead s left links
  let rhs ← operand s right
  comparisonTail s a (links ++ [(t.kind,rhs)]) t

def looseMinus (s : Source) (op : Token) (i : Nat) : Judgement Term := do
  issue .DetachedMinus op.span
  if terminal (s.word i).kind || declares (s.label i) then
    claim s
    return hole (after op)
  part .unary

def minus (s : Source) : Judgement Term := do
  let op ← consume s
  let i ← position
  let t := s.word i
  if t.kind ≠ .EndOfFile ∧ adjacent op t then return ← prefixTerm s op (← part .unary)
  if terminal t.kind then
    if let some bad ← substitute s (some op.line) then
      if adjacent op bad then return ← prefixTerm s op (hole bad.span)
  looseMinus s op i

def powerSuffix (s : Source) (a : Term) : Judgement Term := do
  let i ← position
  if (s.word i).kind = .Caret ∧ s.canContinue i then
    let op ← consume s
    return ← combine s op (s.word (i+1)) a (← part .unary)
  pure a

/-- Power binds more tightly than a leading minus. Its right operand
starts at unary, giving right associativity and permitting 2^-3. -/
def unaryTerm (s : Source) : Judgement Term :=
  weighted s 1 none do
    if (← peek s).kind = .Minus then return ← minus s
    let a ← part (.postfix (← part .atom))
    powerSuffix s a

def nextSlot (s : Source) (mode : LineMode) : Judgement Bool := do
  let i ← position
  let t := s.word i
  if t.kind = .Comma then
    if !s.canContinue i then return false
    let _ ← consume s
    return true
  if t.kind = .Semicolon then
    issue .Semicolon t.span
    let _ ← consume s
    let j ← position
    if !starts (s.word j).kind || declares (s.label j) then
      claim s
      return false
    return true
  if !(s.same i) && (mode matches .one) then return false
  if !starts t.kind || declares (s.label i) then return false
  if s.same i then separate s t .Unseparated
  pure true

def slots (s : Source) (mode : LineMode) : Judgement (List Term) := do
  let a ← part (.expression 0)
  if (← nextSlot s mode) then return a :: (← part (.slots mode))
  pure [a]

end RustM3.Grammar
