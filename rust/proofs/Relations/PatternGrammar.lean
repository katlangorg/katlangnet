import Relations.Operands

/-! Written patterns. An empty list of parameters differs from one empty group. Grace does not reorder a pattern. The marker meta is contextual. -/

namespace RustM3.Grammar

open Aeneas.Std katlang_kernel lexer diagnostics Layout Storage

def beginsPattern (k : Kind) : Bool := match k with
  | .Star | .Tilde | .Number | .Minus | .StringLiteral | .KeywordTrue | .KeywordFalse
  | .Identifier | .LParen | .LBracket => true
  | _ => false

def boundary (k : Kind) : Bool := terminal k || k == .Comma

def holePattern : Judgement Pat := do
  let p ← see
  give {p with holes := p.holes+1}
  pure (.hole p.holes)

def bindPattern (s : Source) (id : Span) (form : Syntax.NameKind) : Judgement Pat := do
  binding s id
  pure (.bind id form)

def postfixMarkers (s : Source) (k : Kind) : Judgement Nat :=
  markers s fun n => (s.word n).kind == k && s.canContinue n

def matchesCollect (p : Pat) : Bool := match p with
  | .bind _ (.collect _) => true
  | _ => false

def structuralPattern (s : Source) (t : Token) : Judgement Pat := do
  let _ ← consume s
  let p ← see
  let close := if t.kind = .LParen then Kind.RParen else .RBracket
  let ps ← if (s.word p.index).kind = close then pure [] else part .patterns
  let endToken ← peek s
  expect s close
  let loc := if endToken.kind = close then some (across t.span endToken.span) else none
  if t.kind = .LBracket then return .list ps loc
  if let some span := loc then
    if let [entry] := ps then
      if p.errors = (← see).errors ∧ matchesCollect entry = false then
        issue .SingletonPattern span
  pure (.seq ps loc)

def numeric (t : Token) (sign : Option Span) : Judgement Pat :=
  match t.payload with
  | .Number id =>
    let loc := match sign with
      | none => t.span
      | some a => across a t.span
    pure (.num sign.isSome id.val loc)
  | _ => .excluded

def minusPattern (s : Source) : Judgement Pat := do
  let op ← consume s
  let t ← peek s
  if t.kind ≠ .Number then
    issue .MissingNegativeNumber t.span
    claim s
    return ← holePattern
  let _ ← consume s
  if adjacent op t then return ← numeric t (some op.span)
  issue .DetachedNegativePattern op.span
  holePattern

def collectPattern (s : Source) : Judgement Pat := do
  let first ← consume s
  let n ← stars s
  let t ← peek s
  if n > 0 then
    if t.kind = .Identifier then
      let _ ← consume s
      issue (.RepeatedCollect t.span) (across first.span t.span)
      return ← bindPattern s t.span .fixed
    issue .MissingCollectName (across first.span (← preceding s).span)
    return ← holePattern
  if t.kind ≠ .Identifier then
    issue .MissingCollectName first.span
    if t.line = first.line ∧ boundary t.kind = false then return ← part .pattern
    return ← holePattern
  let _ ← consume s
  if !(adjacent first t) then
    issue (.DetachedCollect t.span) (across first.span t.span)
    return ← bindPattern s t.span .fixed
  if (← postfixMarkers s .Tilde) > 0 then issue .GraceOnCollector t.span
  bindPattern s t.span (.collect first.span)

def misplacedGrace (s : Source) : Judgement Pat := do
  let t ← consume s
  let _ ← tildes s
  let id ← peek s
  if id.kind = .Identifier ∧ s.same (← position) then
    let _ ← consume s
    let _ ← postfixMarkers s .Tilde
    issue .GraceInHead (across t.span (← preceding s).span)
    return ← bindPattern s id.span .fixed
  issue .GraceInHead (across t.span (← preceding s).span)
  if boundary id.kind then holePattern else part .pattern

def identifierPattern (s : Source) : Judgement Pat := do
  let t ← consume s
  let i ← position
  if s.spells t.span "meta" && s.same i && beginsPattern (s.word i).kind then
    let item ← part .pattern
    if let .bind loc .fixed := item then return .bind loc .metaRef
    issue .InvalidMeta (across t.span (← preceding s).span)
    return item
  if (← postfixMarkers s .Tilde) > 0 then
    issue .GraceInHead (across t.span (← preceding s).span)
  let j ← position
  if (s.word j).kind = .Star ∧ unary (s.word (j+1)).kind = false then
    if (← postfixMarkers s .Star) > 0 then
      issue (.SpreadInPattern t.span) (across t.span (← preceding s).span)
  bindPattern s t.span .fixed

def opener (k : Kind) : Bool := match k with
  | .LParen | .LBrace | .LBracket => true
  | _ => false

def unclosed (ts : List Token) : Bool :=
  ts.countP (fun t => opener t.kind) > ts.countP (fun t => terminal t.kind)

def takeWords (s : Source) (count : Nat) : Judgement Unit :=
  revise fun p => ((s.page.words.drop p.index).take count).foldl Point.advance p

/-- A brace is not a pattern. Skip up to the first balanced prefix
(or the physical end in its absence). Do not manufacture a binding. -/
def invalidPattern (s : Source) (t : Token) : Judgement Pat := do
  if boundary t.kind then
    if (← substitute s).isSome then return ← holePattern
  issue (.UnexpectedPattern t.kind) t.span
  if t.kind = .LBrace then
    let tail := s.page.words.drop (← position)
    let n := (List.range' 1 tail.length).findIdx (fun j => !(unclosed (tail.take j)))
    takeWords s (n+1)
    claim s
  else if !terminal t.kind then skip s
  holePattern

def bodyPat (s : Source) (t : Token) : Judgement Pat :=
  match t.kind with
  | .Star => collectPattern s
  | .Tilde => misplacedGrace s
  | .Number => do numeric (← consume s) none
  | .Minus => minusPattern s
  | .StringLiteral => do
    let _ ← consume s
    let .Content loc := t.payload | .excluded
    pure (.string loc t.span)
  | .KeywordTrue | .KeywordFalse => do
    let _ ← consume s
    pure (.boolean (t.kind == .KeywordTrue) t.span)
  | .Identifier => identifierPattern s
  | .LParen | .LBracket => structuralPattern s t
  | _ => invalidPattern s t

def patternTerm (s : Source) : Judgement Pat :=
  weighted s 1 none do
    bodyPat s (← peek s)

def patterns (s : Source) : Judgement (List Pat) := do
  let a ← part .pattern
  let i ← position
  let t := s.word i
  if t.kind = .Comma then
    let _ ← consume s
  else
    if !(s.same i) || !beginsPattern t.kind ||
        (t.kind == .Star && !unary (s.word (i+1)).kind) then return [a]
    separate s t .UnseparatedPattern
  pure (a :: (← part .patterns))

end RustM3.Grammar
