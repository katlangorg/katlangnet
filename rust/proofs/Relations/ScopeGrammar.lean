import Relations.AssignmentGrammar

/-! Root, braces and ordinary parentheses. Only the root can discard stray closers. The scope keeps both written order and group order. -/

namespace RustM3.Grammar

open Aeneas.Std katlang_kernel lexer diagnostics Layout Storage

def startTarget (s : Source) (i : Nat) (first : Bool) :=
  starts (s.word i).kind && (!declares (s.label i) || (first && (s.label i matches .Binding)))

def target (s : Source) : Judgement Term := do
  let t ← peek s
  if t.kind ≠ .StringLiteral then return ← part (.expression 0)
  let url ← literal s t
  let synthetic : Term := .mk .load ⟨none,none,0⟩
  pure (located (.call synthetic [url]) t.span)

def openList (s : Source) : Judgement (List Term) := do
  let a ← target s
  let i ← position
  let t := s.word i
  if t.kind = .Comma then
    let _ ← consume s
    if startTarget s (← position) false then return a :: (← part .opens)
    if (← substitute s).isNone then issue .MissingOpenItem t.span
    claim s
  else if s.same i && !(terminal t.kind) then
    if t.kind = .Semicolon then
      issue .OpenSemicolon t.span
      let _ ← consume s
    else
      if (← substitute s).isNone then issue .UnseparatedOpen t.span
      let _ ← stars s
    claim s
  pure [a]

def complain (loc : Span) (e : Term) (why : Problem) (h : Plain why := by trivial) :=
  report why (e.site.extent.getD loc) h

def ungrace (loc : Span) (e : Term) : List Message × Term :=
  match e.form with
  | .grace inner .. => ([complain loc e .GraceOpen],inner)
  | _ => ([],e)

/-- Reject calls outermost first. Diagnose markers from the base out to
the final member. A diagnostic recorded before this normalization keeps
its written operand. -/
def normalized (loc : Span) : Term → List Message × Term
  | .mk (.dot recv id args fallback) site =>
    let before := if args.isSome then [report (.CallOpen id) (site.extent.getD loc)] else []
    let (errors,r) := normalized loc recv
    let (more,f) := ungrace loc fallback
    (before ++ errors ++ more,.mk (.dot r id none f) site)
  | a => ungrace loc a

def leftmost : Term → Term
  | .mk (.dot recv _ none _) _ => leftmost recv
  | a => a

def checkTarget (s : Source) (loc : Span) (e : Term) : List Message :=
  let a := leftmost e
  match a.form with
  | .capture _ => [complain loc a .CapturedOpen]
  | .resolve _ | .block _ => []
  | _ => if isLoad s a then []
    else [⟨.badOpen a,some (a.site.extent.getD loc),.Error⟩]

def openRule (s : Source) (place : Place) (items : Items) : Judgement Items := do
  let t ← peek s
  if items.opened then issue .DuplicateOpen t.span
  if !items.declarations.isEmpty || !items.groups.isEmpty || !items.rows.isEmpty then
    issue .LateOpen t.span
  let _ ← consume s
  let i ← position
  if !s.same i || !startTarget s i true then
    if (← substitute s (some t.line)).isNone then issue .MissingOpenTarget t.span
    if place matches .parenthesis then issue .OpenInGroup t.span
    return {items with opened := true}
  let written ← part .opens
  let loc := (← peek s).span
  let result := written.map (normalized loc)
  let forms := result.map Prod.snd
  record (result.flatMap Prod.fst ++ forms.flatMap (checkTarget s loc))
  if place matches .parenthesis then issue .OpenInGroup (across t.span (← preceding s).span)
  pure {items with opened := true,opens := items.opens ++ forms}

def reservedLiteral (s : Source) (last : Nat) : Judgement Unit := do
  if (← peek s).kind = .KeywordPublic then
    let _ ← consume s
  let t ← peek s
  issue (.ReservedBoolean t.kind) t.span
  takeWords s (last + 1 - (← position))
  let _ ← stars s
  if (← peek s).kind = .Equals then
    let _ ← consume s
  claim s

def rowSeparator (s : Source) (items : Items) (i : Nat) : Judgement Unit := do
  let t := s.word i
  if items.seen && s.same i && (starts t.kind || declares (s.label i)) then
    separate s t .Unseparated

def rowGrace (s : Source) (i : Nat) : Judgement Unit := do
  let t := s.word i
  if s.label i matches .GracedProperty then
    let _ ← consume s
    let _ ← postfixMarkers s .Tilde
    issue .GraceOnProperty (across t.span (← preceding s).span)

def rowChoice (s : Source) (place : Place) (b : Items) (i : Nat) : Judgement Items := do
  match s.label i with
  | .Open => openRule s place b
  | .PublicOpen =>
    issue .PublicOpen (← peek s).span
    skip s
    pure b
  | .Property => namedRule s place b false none
  | .PublicProperty => namedRule s place b true none
  | .Clause j => namedRule s place b false (some j.val)
  | .PublicClause j => namedRule s place b true (some j.val)
  | .Reserved j =>
    reservedLiteral s j.val
    pure b
  | .Binding => assignmentRule s place b
  | .GracedProperty => .excluded
  | .None =>
    let rows ← part (.slots .several)
    pure {b with rows := b.rows ++ rows}

def scopeItem (s : Source) (place : Place) (items : Items) : Judgement Items := do
  let i ← position
  rowSeparator s items i
  rowGrace s i
  rowChoice s place {items with seen := true} (← position)

def scope (s : Source) (place : Place) (items : Items) : Judgement Syntax.Scope := do
  let t ← peek s
  if terminal t.kind then
    if t.kind ≠ .EndOfFile ∧ (place matches .file) then
      issue (.StrayCloser t.kind) t.span
      skip s
      return ← part (.scope place items)
    record (items.groups.flatMap familyChecks)
    let declarations := items.declarations ++ items.groups.map Group.declaration
    return .mk items.opens declarations items.rows (place matches .braces)
  part (.scope place (← scopeItem s place items))

def syntaxRules (s : Source) : Productions
  | _,.expression k => expression s k
  | _,.unary => unaryTerm s
  | _,.atom => atom s
  | _,.postfix a => postfixTerm s a
  | _,.infixTail min a => infixTail s min a
  | _,.comparisons a links => comparisons s a links
  | _,.slots mode => slots s mode
  | _,.scope place items => scope s place items
  | _,.opens => openList s
  | _,.patterns => patterns s
  | _,.pattern => patternTerm s
  | _,.targets => targets s

end RustM3.Grammar
