import Relations.Families

/-! Declaration heads and bodies. An explicit list creates an arm. Group checks use every written branch, while duplicate and arity checks protect recovered heads. -/

namespace RustM3.Grammar

open Aeneas.Std katlang_kernel lexer diagnostics Layout Storage

def report (p : Problem) (loc : Span) (h : Plain p := by trivial) : Message :=
  ⟨.simple p h,some loc,.Error⟩

def record (ms : List Message) : Judgement Unit :=
  revise fun p => {p with notes := p.notes ++ ms}

def lineOf (s : Source) (id : Span) : Nat :=
  ((s.page.words.find? (fun t => t.span.start == id.start)).map (fun t => t.line.val)).getD 0

def checkArm (s : Source) (g : Group) (h : Syntax.Head) : Judgement Unit := do
  if (armHead g.first).isPublic != h.isPublic then
    issue (.Visibility h.nameSpan) h.nameSpan
  if h.recovered then return ()
  if g.present s h.parameters then
    issue (.DuplicateBranch h.nameSpan) h.whole
    return ()
  let some base := g.arms[g.baseline]? | return ()
  let n := (armHead base).parameters.length
  if h.parameters.length != n then return ()
  if let some previous := g.catch s n then
    let other := armHead previous
    tell (.unreachable g.id other.parameters (lineOf s other.nameSpan)) h.headSpan .Warning

def markerMismatch (g : Group) : List Message :=
  let initial := (armHead g.first).marked.isSome
  match g.rest.find? (fun a => (armHead a).marked.isSome != initial) with
  | none => []
  | some a => [report (.MixedMarkers g.id) (armHead a).whole]

def inappropriate (id : Span) (a : Syntax.Arm) : List Message :=
  let h := armHead a
  (if h.parameters.any matchesCollect then [report (.DirectCollector id) h.whole] else []) ++
  (if (flattened h.parameters).any metaBinder then [report (.FamilyMeta id) h.whole] else [])

def arity (out : Bool) (a : Syntax.Arm) :=
  if out then (output (armBody a)).length else (armHead a).parameters.length

def mismatches (g : Group) (out : Bool) : List Message :=
  match g.arms[g.baseline]? with
  | none => []
  | some base =>
    let expected := arity out base
    g.arms.zipIdx.filterMap fun (a,i) =>
      let h := armHead a
      let n := arity out a
      if !h.recovered && expected != n then
        some ⟨.arity g.id g.baseline expected i n out,some h.whole,.Error⟩
      else none

/-- Visibility, duplicate heads and catch-all warnings are decided
when a clause is complete. These four lists wait for its whole group. -/
def familyChecks (g : Group) : List Message :=
  match g.data.kind with
  | .Ordinary => []
  | .Conditional =>
    markerMismatch g ++ g.arms.flatMap (inappropriate g.id) ++
      mismatches g false ++ mismatches g true

def outputMarker (s : Source) (id : Span) (clause : Bool) : Judgement (Option Span) := do
  let first ← peek s
  if first.kind ≠ .Star then return none
  let base ← preceding s
  let n ← stars s
  if !(adjacent base first) then issue (.DetachedOutput id clause) first.span
  if 1 < n then issue (.RepeatedOutput id clause) (across first.span (← preceding s).span)
  pure (some first.span)

def isLoad (s : Source) (e : Term) : Bool := match e.form with
  | .call (.mk (.resolve id) _) _ => s.spells id "load"
  | .call (.mk .load _) _ => true
  | _ => false

def moduleBody (s : Source) : Syntax.Scope → Bool
  | .mk [] [] [a] _ => isLoad s a
  | _ => false

def propertyRule (s : Source) (items : Items) (id : Span) (exposed : Bool) :
    Judgement Items := do
  let marker ← outputMarker s id false
  let _ ← consume s
  let b := bodyFor (← part (.slots .one))
  let mark ← match marker with
    | some m => do
      if moduleBody s b then
        issue (.MarkedModule id) m
        pure none
      else pure marker
    | none => pure none
  let d := Syntax.Declaration.single id b exposed mark
  pure {items with declarations := items.declarations ++ [d]}

def clauseRule (s : Source) (items : Items) (i j : Nat) (exposed : Bool) :
    Judgement Items := do
  let t := s.word i
  let id := t.span
  let p ← see
  expect s .LParen
  let ps ← if (← peek s).kind = .RParen then pure [] else part .patterns
  let q ← see
  if q.index < j then
    if q.errors = p.errors then issue (.Expected .RParen (s.word q.index).kind) (s.word q.index).span
    takeWords s (j-q.index)
  expect s .RParen
  let params ← checkedHead s id ps
  let marker ← outputMarker s id true
  expect s .Equals
  let damaged := p.errors != (← see).errors || t.fault.isSome || s.faults i != s.faults j
  let body := bodyFor (← part (.slots .one))
  let h : Syntax.Head := ⟨params,id,across id (s.word j).span,across id (← preceding s).span,
    damaged,exposed,marker⟩
  if let some g := items.groups.find? (sameGroup s id) then checkArm s g h
  pure {items with groups := Group.add s (.mk h body) items.groups}

def namedRule (s : Source) (place : Place) (items : Items) (exposed : Bool)
    (close : Option Nat) : Judgement Items := do
  if exposed then
    let _ ← consume s
  let i ← position
  let id := (s.word i).span
  binding s id
  if declared s items.declarations id || (close.isNone && items.groups.any (sameGroup s id)) then
    issue (.Duplicate id) id
  if place matches .parenthesis then issue .DeclarationInGroup id
  let _ ← consume s
  match close with
  | some stop => clauseRule s items i stop exposed
  | none => propertyRule s items id exposed

end RustM3.Grammar
