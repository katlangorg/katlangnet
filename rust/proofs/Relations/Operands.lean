import Relations.Infix

/-! Atoms and postfix formation. The token sequence fixes adjacency, declaration protection and the use of bad characters. A missing operand can return to a caller without taking its closer. -/

namespace RustM3.Grammar

open Aeneas.Std katlang_kernel lexer diagnostics Layout Storage

def leading (s : Source) (i : Nat) : Bool :=
  if i = 0 then false else
  i == 1 || (s.word (i-2)).line.val != (s.previous i).line.val

def mayRecover (s : Source) (i : Nat) : Bool :=
  !starts (s.word i).kind || !s.same i || (crosses (s.previous i).kind && leading s i)

def declarationAhead (s : Source) (i : Nat) : Bool :=
  (!s.same i || leading s i) && declares (s.label i)

def runLength (s : Source) (i : Nat) (test : Nat → Bool) : Nat :=
  ((List.range' i (s.page.words.length-i)).takeWhile test).length

def markers (s : Source) (test : Nat → Bool) : Judgement Nat := do
  let p ← see
  let n := runLength s p.index test
  give {p with index := p.index+n}
  pure n

def stars (s : Source) : Judgement Nat :=
  markers s fun n => (s.word n).kind == .Star

def tildes (s : Source) : Judgement Nat :=
  markers s fun n => (s.word n).kind == .Tilde && s.same n

def joint (s : Source) (i count : Nat) : Bool :=
  (List.range' i count).all (fun n => adjacent (s.previous n) (s.word n))

def reference (before after : Nat) (id whole : Span) (connected : Bool) : Judgement Term := do
  let base := located (.resolve id) id
  if !connected then
    issue (.DetachedGrace id) whole
    return base
  if before = 0 ∧ after = 0 then return base
  pure (located (.grace base before after) whole)

def badGrace (s : Source) (first : Token) : Judgement Span := do
  let span := across first.span (← preceding s).span
  issue .InvalidGrace span
  claim s
  pure span

def variableRest (s : Source) (i : Nat) : Judgement Term := do
  let first := s.word i
  let count := (← position)-i
  let id ← consume s
  let trailing ← tildes s
  let whole := across first.span (← preceding s).span
  let _ ← if !(joint s (i+count+1) trailing) then claim s else pure ()
  reference count trailing id.span whole (joint s (i+1) (count+trailing))

def variableTerm (s : Source) : Judgement Term := do
  let i ← position
  let first := s.word i
  if first.kind = .Tilde then
    let _ ← consume s
    let _ ← tildes s
    if (← peek s).kind ≠ .Identifier ∨ s.same (← position) = false then
      return hole (← badGrace s first)
  variableRest s i

def memberRest (s : Source) (i : Nat) : Judgement (Option (Span × Term)) := do
  let first := s.word i
  if (← peek s).kind ≠ .Identifier then
    if (← substitute s).isNone then
      issue .MissingMember (← peek s).span
      claim s
    return none
  let count := (← position)-i
  let id ← consume s
  let fallback ← reference count 0 id.span (across first.span id.span) (joint s (i+1) count)
  pure (some (id.span,fallback))

def memberName (s : Source) (dot : Token) : Judgement (Option (Span × Term)) := do
  let i ← position
  let first := s.word i
  if first.kind = .Tilde ∧ adjacent dot first then
    let _ ← tildes s
    if (← peek s).kind ≠ .Identifier ∨ s.same (← position) = false then
      let _ ← badGrace s first
      return none
  memberRest s i

def canCall (base : Term) : Bool := match base.form with
  | .resolve _ | .grace .. | .dot _ _ none _ => true
  | _ => false

def supplyStart (k : Kind) : Bool := match k with
  | .LParen | .LBrace => true
  | _ => false

def groupTerm (g : Span) (body : Syntax.Scope) : Term :=
  match body with
  | .mk [] [] output false => Syntax.group g output
  | _ => located (.block body) g

def groupItems (g : Span) (body : Syntax.Scope) : List Term :=
  match body with
  | .mk [] [] output false => output
  | _ => [located (.block body) g]

def enclosure (s : Source) (supply : Bool) : Judgement (Span × Syntax.Scope) := do
  let opener ← consume s
  let body ← if opener.kind = .LBrace then
      weighted s (if supply then 3 else 2) (some .RBrace) (part (.scope .braces {}))
    else weighted s (if supply then 1 else 2) (some .RParen) (part (.scope .parenthesis {}))
  pure (across opener.span (← preceding s).span,body)

def arguments (s : Source) : Judgement (List Term) := do
  let (g,body) ← enclosure s true
  pure (groupItems g body)

def brackets (s : Source) : Judgement (Span × List Term) := do
  let t ← consume s
  let items ← weighted s 1 (some .RBracket) do
    if (← peek s).kind = .RBracket then pure [] else part (.slots .several)
  pure (across t.span (← preceding s).span,items)

def member (s : Source) (base : Term) : Judgement Term := do
  let dot ← consume s
  let i ← position
  if declarationAhead s i then
    if (← substitute s).isNone then issue (.DeclarationMember (s.same i)) dot.span
    claim s
    return base
  let some (id,f) ← memberName s dot | return base
  let j ← position
  let args ← if supplyStart (s.word j).kind && s.canContinue j then
      pure (some (← arguments s))
    else pure none
  let form := (Syntax.dot base.site base id args f).form
  chained s form base base.site.depth dot.span

def postfixStar (s : Source) (p : Point) (base : Term) : Judgement Term := do
  let t ← consume s
  let prior := s.before p.index
  let operandEnd :=
    if prior.kind = .Bad ∧ p.used = some prior.span.start then prior else s.previous p.index
  if adjacent operandEnd t then
    return ← chained s (.spread base t.span) base base.site.depth t.span
  let _ ← markers s (fun n => (s.word n).kind == .Star && s.same n && s.spreads n p.used)
  tell (.detached base.form) (extent s base (← position))
  claim s
  pure base

def colon (s : Source) (base : Term) : Judgement Term := do
  let t ← consume s
  let a := underlying base
  let j ← position
  let k := (s.word j).kind
  if s.same j && unary k && k != .Minus then
    let x ← part .atom
    issue .RetiredColon (across t.span (← preceding s).span)
    return ← chained s (.project a [x]) a a.site.depth t.span
  issue .RetiredColon t.span
  pure a

def postfixTerm (s : Source) (base : Term) : Judgement Term := do
  let p ← see
  let i := p.index
  if !s.canContinue i then return base
  let t := s.word i
  match t.kind with
  | .Star =>
    if !s.spreads i p.used then return base
    part (.postfix (← postfixStar s p base))
  | .LBracket =>
    if p.owned = some t.span.start then return base
    let (_,items) ← brackets s
    part (.postfix (← chained s (.project base items) base base.site.depth t.span))
  | .Colon => part (.postfix (← colon s base))
  | .Tilde =>
    let _ ← consume s
    let _ ← tildes s
    let _ ← badGrace s t
    part (.postfix base)
  | .Dot => part (.postfix (← member s base))
  | .LParen | .LBrace =>
    if !canCall base then return base
    let args ← arguments s
    part (.postfix (← chained s (.call base args) base base.site.depth t.span))
  | _ => pure base

def atBoundary (s : Source) (i : Nat) : Judgement (Option Term) := do
  let t := s.word i
  let prev := s.previous i
  if prev.kind = .Star ∧ terminal t.kind then
    issue .MissingProduct prev.span
    return some (hole (after prev))
  if !(declares (s.label i)) then return none
  if let some bad ← substitute s then return some (hole bad.span)
  claim s
  issue (.MissingOperand prev.kind (s.same i)) prev.span
  pure (some (hole (after prev)))

def mayFill (s : Source) (i : Nat) : Bool :=
  let t := s.word i
  !starts t.kind && (terminal t.kind || t.kind == .Comma || t.kind == .Semicolon ||
    s.canContinue i)

def fillLine (s : Source) (i : Nat) :=
  if (s.previous i).kind = .Bad then some (s.word i).line else none

def missing (s : Source) (i : Nat) : Judgement (Option Term) := do
  if mayFill s i then
    if let some bad ← substitute s (fillLine s i) then return some (hole bad.span)
  atBoundary s i

def standaloneStar (s : Source) (t : Token) : Judgement Term := do
  issue .CollectInExpression t.span
  let _ ← stars s
  let i ← position
  if unary (s.word i).kind && s.same i then return ← part .unary
  claim s
  pure (hole t.span)

def misplaced (s : Source) (t : Token) (issueKind : Problem)
    (h : Plain issueKind := by trivial) : Judgement Term := do
  issue issueKind t.span h
  skip s
  pure (hole t.span)

def unexpected (s : Source) (t : Token) : Judgement Term := do
  let p ← see
  let owed := p.expected.contains t.kind
  if t.kind = .EndOfFile ∨ terminal t.kind = false ∨ owed ∨ p.expected = [] then
    issue (.Unexpected t.kind) t.span
    if !owed && t.kind != .EndOfFile then skip s
  pure (hole t.span)

def literal (s : Source) (t : Token) : Judgement Term := do
  let _ ← consume s
  match t.kind,t.payload with
  | .Number,.Number idx => pure (located (.num idx.val) t.span)
  | .StringLiteral,.Content loc => pure (located (.string loc t.fault.isSome) t.span)
  | .KeywordTrue,_ => pure (located (.boolean true) t.span)
  | .KeywordFalse,_ => pure (located (.boolean false) t.span)
  | _,_ => .excluded

def primaryTerm (s : Source) (i : Nat) : Judgement Term := do
  let t := s.word i
  match t.kind with
  | .Number | .StringLiteral | .KeywordTrue | .KeywordFalse => literal s t
  | .Identifier | .Tilde => variableTerm s
  | .LParen | .LBrace =>
    let (loc,a) ← enclosure s false
    pure (groupTerm loc a)
  | .LBracket =>
    let (loc,items) ← brackets s
    pure (located (.list items) loc)
  | .KeywordNot =>
    issue .MisplacedNot t.span
    negation s
  | .KeywordOpen => misplaced s t .ExpressionOpen
  | .Star => standaloneStar s t
  | .Semicolon => misplaced s t .Semicolon
  | .Colon => misplaced s t .InitialColon
  | .Equals => if s.splitAt i then misplaced s t .SplitEquals else misplaced s t .SameLineEquals
  | _ => unexpected s t

def atom (s : Source) : Judgement Term := do
  let i ← position
  if mayRecover s i then
    if let some e ← missing s i then return e
  primaryTerm s i

end RustM3.Grammar
