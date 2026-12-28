import Relations.M4.Weights
import Relations.M4.Children

/-! Edges of a submitted syntax graph. The same row list can occur in an
iterative or a recursive expression context. Only an algorithm's real
payload is a child. In particular the ordinary head recorded as provenance
does not make the body a clause of itself. -/

namespace RustM4.Structural

open Aeneas.Std katlang_kernel

abbrev Arc := preflight.edges.Edge

def bare (part : Part) : Arc := ⟨part,none⟩

def rowEdge (n : graph.Node) := bare (.Expr n)

def subgroup (p : graph.Pattern) :=
  bare (.Patterns (match p.kind with
    | .List ps | .Sequence ps | .Unpack ps => ps
    | _ => 0#usize))

def termEdges (term : graph.Term) (atoms : List Ownership.Address) : List Arc :=
  match term with
  | .Block i => [bare (.Body i)]
  | .Capture r => [bare (.Rows r false)]
  | .List r => [bare (.Rows r true)]
  | .Call n r => [rowEdge n,bare (.Rows r false)]
  | .Select n r => [rowEdge n,bare (.Rows r true)]
  | .Dot n _ _ args k =>
      rowEdge n :: rowEdge k :: args.toList.map (fun r => bare (.Rows r false))
  | _ => atoms.map (fun x => rowEdge x.1)

def arms (xs : List graph.Arm) :=
  xs.flatMap fun a => [bare (.Head a.patterns),bare (.Body a.body)]

def payload (a : graph.Algorithm) : List Arc :=
  match a.kind with
  | .Family => arms a.arms.val
  | .Alias n _ _ => [rowEdge n]
  | _ => [bare (.Rows a.output false),bare (.Patterns a.parameters)]

def memberEdge (g : graph.Graph) (i : graph.Member) (e : Arc) : Prop :=
  ∃ p a, g.members.val[i.val]? = some p ∧ g.bodies.val[p.body.val]? = some a ∧
    e = ⟨.Body p.body,if a.module.isSome then p.site else none⟩

def contents (a : graph.Algorithm) (members : List Arc) : List Arc :=
  bare (.Rows a.opens false) :: (members ++ payload a)

def parents (a : graph.Algorithm) : List Arc :=
  a.parent.toList.map fun p => bare (.Level p)

def bodyEdges (a : graph.Algorithm) (members : List Arc) (last : Bool) : List Arc :=
  if last then contents a members ++ parents a else parents a ++ contents a members

/-- A host level contributes its opens and property edges. Its parameter
names belong to lookup. Neither output rows nor pattern trees are edges. -/
def levelContents (a : graph.Algorithm) (members : List Arc) : List Arc :=
  bare (.Rows a.opens false) :: members

def levelEdges (a : graph.Algorithm) (members : List Arc) (last : Bool) : List Arc :=
  if last then levelContents a members ++ parents a else parents a ++ levelContents a members

inductive Children (g : graph.Graph) (last : Bool) : Part → List Arc → Prop where
  | body {i : graph.Instance} {a members} : g.bodies.val[i.val]? = some a →
    List.Forall₂ (memberEdge g) a.properties.val members →
    (contents a members).length ≤ Usize.max →
    Children g last (.Body i) (bodyEdges a members last)
  | level {i : graph.Parent} {level a members} : g.levels.val[i.val]? = some level →
    g.bodies.val[level.view.val]? = some a →
    List.Forall₂ (memberEdge g) a.properties.val members →
    (levelContents a members).length ≤ Usize.max →
    Children g last (.Level i) (levelEdges a members last)
  | expr {n : graph.Node} {e xs} : g.nodes.val[n.val]? = some e →
    Ownership.children g e.term = some xs →
    Children g last (.Expr n) (termEdges e.term xs)
  | rows {r : graph.Rows} {xs b} : g.rows.val[r.val]? = some xs →
    Children g last (.Rows r b) (xs.val.map rowEdge)
  | patterns {p : graph.Patterns} {xs} : g.patterns.val[p.val]? = some xs →
    Children g last (.Patterns p) (xs.val.map subgroup)
  | head {p} : Children g last (.Head p) [bare (.Patterns p)]

end RustM4.Structural
