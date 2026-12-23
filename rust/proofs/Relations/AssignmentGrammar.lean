import Relations.GroupGrammar

/-! Assignment syntax. A certain count has a witness made of complete scalars, lists or sequences. A row is opened only where a spread is written. -/

namespace RustM3.Grammar

open Aeneas.Std katlang_kernel lexer diagnostics Layout Storage

inductive Known where
  | scalar
  | seq (xs : List Known)
  | list (xs : List Known)

def Known.contents : Known → List Known
  | .seq xs | .list xs => xs
  | .scalar => [.scalar]

def packed : List Known → Known
  | [x] => x
  | xs => .seq xs

mutual
  def certain : Term → Option Known
    | .mk (.num _) _ | .mk (.boolean _) _ | .mk (.string ..) _ | .mk .placeholder _ =>
      some .scalar
    | .mk .empty _ => some (.seq [])
    | .mk (.unary .Minus (.mk (.num _) _)) _
    | .mk (.unary .Minus (.mk .placeholder _)) _ => some .scalar
    | .mk (.list es) _ => (positions es).map Known.list
    | .mk (.capture es) _ => (positions es).map packed
    | .mk (.block (.mk [] [] (e::es) _)) _ => (positions (e::es)).map packed
    | _ => none
  def positions : List Term → Option (List Known)
    | [] => some []
    | .mk (.spread inner _) _ :: rest => do
      let v ← certain inner
      pure (v.contents ++ (← positions rest))
    | e :: rest => do
      let v ← certain e
      pure (v :: (← positions rest))
end

def predictedCount (rows : List Term) : Option Nat := do
  let values ← positions rows
  pure (packed values).contents.length

def targetItem (s : Source) : Judgement Pat := do
  let marker ← peek s
  let count ← stars s
  let t ← consume s
  let span := across marker.span t.span
  if count = 1 ∧ adjacent marker t = false then issue (.DetachedCollect t.span) span
  if count > 1 then issue (.RepeatedCollect t.span) span
  binding s t.span
  if (← peek s).kind = .Star then
    let first ← peek s
    let _ ← stars s
    issue (.MarkedTarget t.span) (across first.span (← preceding s).span)
  let mode := if count = 1 ∧ adjacent marker t then Syntax.NameKind.collect marker.span else .fixed
  pure (.bind t.span mode)

def targets (s : Source) : Judgement (List Pat) := do
  let a ← targetItem s
  if (← peek s).kind ≠ .Comma then return [a]
  let _ ← consume s
  pure (a :: (← part .targets))

def targetCover (ps : List Pat) : Option Span := do
  let .bind id k ← ps.head? | none
  let .bind z _ ← ps.getLast? | none
  let first := match k with
    | .collect marker => marker
    | _ => id
  pure (across first z)

def original (s : Source) (p q : Point) (before : Nat) : Bool :=
  let t := s.word q.index
  (p.index == 0 || !s.same p.index || (s.previous p.index).kind == .LBrace) &&
    p.errors == q.errors && p.used == q.used && q.literals == before &&
    (t.kind == .EndOfFile || !s.same q.index || q.expected.contains t.kind)

def clashes (s : Source) (items : Items) (names : List Span) : List Message :=
  names.zipIdx.filterMap fun (id,i) =>
    if declared s items.declarations id || items.groups.any (sameGroup s id) ||
        (names.take i).any (fun loc => decide (s.spelling id = s.spelling loc)) then
      some (report (.Duplicate id) id)
    else none

def assignmentRule (s : Source) (place : Place) (items : Items) : Judgement Items := do
  let p ← see
  let rawTargets ← part .targets
  let some span := targetCover rawTargets | .excluded
  if place matches .parenthesis then issue .DeclarationInGroup span
  expect s .Equals
  let before := (← see).literals
  let rows ← part (.slots .one)
  if excess rawTargets then
    let some (.bind id (.collect marker)) := rawTargets.find? matchesCollect | .excluded
    issue .MultipleAssignmentCollectors (across marker id)
  let ps := repair false false rawTargets
  let q ← see
  record (clashes s items (ps.filterMap patternName))
  revise fun r => {r with assignments := r.assignments+1}
  if original s p q before ∧ (immediateNames s ps).Nodup then
    if let some actual := predictedCount rows then
      let collects := ps.any matchesCollect
      let n := ps.length - collects.toNat
      if actual < n ∨ (collects = false ∧ n < actual) then tell (.count ps n collects actual) span .Warning
  let d := Syntax.Declaration.assignment q.assignments items.rows.length ps (.mk [] [] rows false)
  pure {items with declarations := items.declarations ++ [d]}

end RustM3.Grammar
