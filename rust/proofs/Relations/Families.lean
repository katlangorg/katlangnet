import Relations.PatternGrammar

/-! Head repair, match equivalence and whole-family classification. Equivalence is by recursive pattern shape and equal-name positions in source order. -/

namespace RustM3.Grammar

open Aeneas.Std katlang_kernel lexer diagnostics Layout Storage

def patternName : Pat → Option Span
  | .bind id _ => some id
  | _ => none

def metaBinder : Pat → Bool
  | .bind _ .metaRef => true
  | _ => false

def fixed : Pat → Bool
  | .bind _ .fixed => true
  | _ => false

def structural : Pat → Bool
  | .seq .. | .list .. => true
  | _ => false

mutual
  def descendants : Pat → List Pat
    | .seq ps _ | .list ps _ => flattened ps
    | _ => []
  def flattened : List Pat → List Pat
    | [] => []
    | p::ps => p :: (descendants p ++ flattened ps)
end

def immediateNames (s : Source) (ps : List Pat) := (ps.filterMap patternName).map s.spelling

def allNames (s : Source) (ps : List Pat) := immediateNames s (flattened ps)

def repeated (s : Source) (ps : List Pat) (test : Pat → Bool) : Bool :=
  let ids := allNames s ps
  (flattened ps).any fun p => test p &&
    (patternName p).any (fun loc => decide (1 < ids.count (s.spelling loc)))

def excess (ps : List Pat) : Bool :=
  let many := fun items : List Pat => decide (1 < items.countP matchesCollect)
  many ps || (flattened ps).any fun p => match p with
    | .seq items _ | .list items _ => many items
    | _ => false

def catchAll (s : Source) (ps : List Pat) : Bool :=
  !ps.isEmpty && ps.all fixed && decide (immediateNames s ps).Nodup

def removeMeta (s : Source) (ps : List Pat) : Bool :=
  Clauses.allEligible ps && ((ps.flatMap descendants).any metaBinder || repeated s ps metaBinder)

mutual
  def repairedItem (remove seen : Bool) : Pat → Pat
    | .seq ps span => .seq (repair remove false ps) span
    | .list ps span => .list (repair remove false ps) span
    | .bind id .metaRef => .bind id (if remove then .fixed else .metaRef)
    | .bind id (.collect mark) => .bind id (if seen then .fixed else .collect mark)
    | p => p
  def repair (remove seen : Bool) : List Pat → List Pat
    | [] => []
    | p::ps => repairedItem remove seen p :: repair remove (seen || matchesCollect p) ps
end

def checkedHead (s : Source) (id : Span) (ps : List Pat) : Judgement (List Pat) := do
  if excess ps then issue .MultipleCollectors id
  else if repeated s ps matchesCollect then issue .RepeatedCollectorName id
  let remove := removeMeta s ps
  if remove then issue .InvalidMeta id
  pure (repair remove false ps)

inductive Shape where
  | binder (position : Nat) (collecting : Bool)
  | hole (serial : Nat)
  | numeric (value : Option Int)
  | string (text : List U16)
  | boolean (value : Bool)
  | seq (children : Nat)
  | list (children : Nat)
  deriving DecidableEq

/-- Compare magnitudes by a common denominator of 10^6176.
Each binder is identified by the position of its first occurrence,
independent of how the spelling is stored or the tree is traversed. -/
def shape (s : Source) (names : List (List U16)) : Pat → Shape
  | .bind id k => .binder (names.idxOf (s.spelling id)) (k matches .collect _)
  | .hole i => .hole i
  | .num neg idx _ =>
    .numeric (s.text.numbers[idx]?.map (fun (c,q) =>
      let mag := Int.ofNat (c * 10^q)
      if neg then -mag else mag))
  | .string loc _ => .string (s.spelling loc)
  | .boolean b _ => .boolean b
  | .seq ps _ => .seq ps.length
  | .list ps _ => .list ps.length

def signature (s : Source) (ps : List Pat) :=
  (flattened ps).map (shape s (allNames s ps))

def armHead : Syntax.Arm → Syntax.Head
  | .mk h _ => h

def armBody : Syntax.Arm → Syntax.Scope
  | .mk _ b => b

def output : Syntax.Scope → List Term
  | .mk _ _ rows _ => rows

def bodyFor : List Term → Syntax.Scope
  | [.mk (.block b) _] => b
  | rows => .mk [] [] rows false

def Group.arms (g : Group) := g.first :: g.rest
def Group.id (g : Group) := (armHead g.first).nameSpan

def sameGroup (s : Source) (id : Span) (g : Group) :=
  decide (s.spelling id = s.spelling g.id)

def Group.data (g : Group) : Syntax.Family :=
  ⟨Clauses.kind g.arms,(armHead g.first).isPublic,g.arms.findSome? (fun b => (armHead b).marked)⟩

def Group.declaration (g : Group) : Syntax.Declaration :=
  .clauses g.data g.first g.rest

def presentIn (s : Source) (ps : List Pat) (prior : List Syntax.Arm) :=
  prior.any fun b =>
    let h := armHead b
    !h.recovered && decide (signature s h.parameters = signature s ps)

def Group.present (s : Source) (ps : List Pat) (g : Group) := presentIn s ps g.arms

def Group.baseline (g : Group) := g.arms.findIdx (fun a => !(armHead a).recovered)

/-- A duplicate never establishes the catch-all, even if an earlier
match-equivalent binder carried a meta marker. Only distinct intact
heads of the reference arity can establish or receive this warning. -/
def firstCover (s : Source) (n : Nat) (prior : List Syntax.Arm) :
    List Syntax.Arm → Option Syntax.Arm
  | [] => none
  | a::rest =>
    let h := armHead a
    if !h.recovered && h.parameters.length == n && !presentIn s h.parameters prior &&
        catchAll s h.parameters then some a
    else firstCover s n (prior ++ [a]) rest

def Group.catch (s : Source) (g : Group) (n : Nat) :=
  firstCover s n [] g.arms

def Group.add (s : Source) (a : Syntax.Arm) (gs : List Group) : List Group :=
  if gs.any (sameGroup s (armHead a).nameSpan) then
    gs.map (fun g => if sameGroup s (armHead a).nameSpan g then {g with rest := g.rest ++ [a]} else g)
  else gs ++ [⟨a,[]⟩]

def declared (s : Source) (ds : List Syntax.Declaration) (id : Span) : Bool :=
  ds.any fun d => match d with
    | .single other .. => decide (s.spelling id = s.spelling other)
    | .assignment _ _ ps _ => (immediateNames s ps).contains (s.spelling id)
    | .clauses _ a _ => decide (s.spelling id = s.spelling (armHead a).nameSpan)

end RustM3.Grammar
