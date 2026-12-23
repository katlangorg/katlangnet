import Relations.Context

/-! Synthesized state and the vocabulary of nonterminals. The state
describes a boundary between significant tokens. Nesting counts active
syntax only. A hole and a deconstruction have source-order serials. -/
namespace RustM3.Grammar

open Aeneas.Std katlang_kernel lexer diagnostics Layout Storage

structure Point where
  index : Nat := 0
  notes : List Message := []
  expected : List Kind := []
  nesting : Nat := 0
  used : Option source.Offset := none
  owned : Option source.Offset := none
  separated : Option source.Offset := none
  reserved : Option source.Offset := none
  literals : Nat := 0
  holes : Nat := 0
  assignments : Nat := 0

def recoverable : Message → Bool
  | ⟨.simple .ReservedLoad _,_,_⟩ => false
  | m => isError m

def Point.errors (p : Point) := p.notes.countP recoverable

inductive Place where
  | file | parenthesis | braces

inductive LineMode where
  | one | several

structure Group where
  first : Syntax.Arm
  rest : List Syntax.Arm := []

structure Items where
  seen : Bool := false
  opened : Bool := false
  opens : List Syntax.Expression := []
  declarations : List Syntax.Declaration := []
  groups : List Group := []
  rows : List Syntax.Expression := []

abbrev Term := Syntax.Expression
abbrev Pat := Syntax.Pattern
abbrev Link := Kind × Term

inductive Category : Type → Type 1 where
  | expression (min : Nat) : Category Term
  | unary : Category Term
  | atom : Category Term
  | postfix (base : Term) : Category Term
  | infixTail (min : Nat) (left : Term) : Category Term
  | comparisons (first : Term) (links : List Link) : Category Term
  | slots (mode : LineMode) : Category (List Term)
  | scope (place : Place) (items : Items) : Category Syntax.Scope
  | opens : Category (List Term)
  | patterns : Category (List Pat)
  | pattern : Category Pat
  | targets : Category (List Pat)

abbrev Judgement := Premises Point Category
abbrev Productions := Rules Point Category

def revise (f : Point → Point) : Judgement Unit := .inspect (fun p => give (f p))

def tell (d : Detail) (loc : Span) (severity : Severity := .Error) : Judgement Unit :=
  revise fun p => {p with notes := p.notes ++ [⟨d,some loc,severity⟩]}

def issue (why : Problem) (loc : Span) (h : Plain why := by trivial) : Judgement Unit :=
  tell (.simple why h) loc

def stop {α : Type} (why : Problem) (loc : Span) (h : Plain why := by trivial) : Judgement α := do
  issue why loc h
  .halt

def position : Judgement Nat := .inspect fun p => .result p.index

def peek (s : Source) : Judgement Token := .inspect fun p => .result (s.word p.index)

def preceding (s : Source) : Judgement Token := .inspect fun p => .result (s.previous p.index)

def faultWeight (t : Token) : Nat := match t.kind with
  | .Number | .StringLiteral => t.fault.isSome.toNat
  | _ => 0

def Point.advance (p : Point) (t : Token) : Point :=
  {p with
    index := if t.kind = .EndOfFile then p.index else p.index+1
    literals := p.literals + faultWeight t}

def consume (s : Source) : Judgement Token := do
  let p ← see
  let t := s.word p.index
  give (p.advance t)
  pure t

def claim (s : Source) : Judgement Unit :=
  revise fun p => {p with owned := some (s.word p.index).span.start}

def skip (s : Source) : Judgement Unit := do
  let _ ← consume s
  claim s

def substitute (s : Source) (line : Option lexer.Line := none) : Judgement (Option Token) := do
  let p ← see
  let some t := s.missed p.index | return none
  if p.used.any (fun n => decide (t.span.start.val ≤ n.val)) ||
      line.any (fun n => decide (n ≠ t.line)) then return none
  give {p with used := some t.span.start}
  pure (some t)

def separate (s : Source) (t : Token) (why : Problem) (h : Plain why := by trivial) : Judgement Unit := do
  let p ← see
  if p.owned = some t.span.start ∨ p.separated = some t.span.start then return ()
  give {p with separated := some t.span.start}
  if (s.word p.index).span.start = t.span.start then
    if (← substitute s).isSome then return ()
  issue why t.span h

def binding (s : Source) (loc : Span) : Judgement Unit := do
  if s.spells loc "load" then
    revise fun p => {p with reserved := p.reserved.or (some loc.start)}
    issue .ReservedLoad loc

def expect (s : Source) (k : Kind) : Judgement Unit := do
  let t ← peek s
  if t.kind = k then
    let _ ← consume s
    pure ()
  else issue (.Expected k t.kind) t.span

def closer (s : Source) (k : Kind) : Judgement Unit := do
  let p ← see
  let t := s.word p.index
  if t.kind = k then
    let _ ← consume s
    return ()
  issue (.Expected k t.kind) t.span
  if terminal t.kind && t.kind != .EndOfFile && !p.expected.contains t.kind then skip s

def weighted {α} (s : Source) (weight : Nat) (k : Option Kind) (r : Judgement α) : Judgement α := do
  let p ← see
  if p.nesting + weight > s.budget then return ← stop .Nesting (s.word p.index).span
  give {p with nesting := p.nesting + weight, expected := k.toList ++ p.expected}
  let x ← r
  revise fun q => {q with nesting := p.nesting, expected := p.expected}
  if let some close := k then closer s close
  pure x

end RustM3.Grammar
