import Relations.M4.Spread

/-! A call of a declaration marked with an output star is opened where it
stands in a spreading slot. The slot belongs to the written node. A Grace
marker around that node does not hide the slot. -/

namespace RustM4.Spread

open Aeneas.Std katlang_kernel

def invokedAt (g : graph.Graph) (m : overlay.Map) (out : graph.Node) : Bool :=
  g.nodes.val[out.val]?.any fun e =>
    invoked e.term (((m.places.val[out.val]?).map (·.route)).getD .Pending)

def raw (m : overlay.Map) (n : graph.Node) : Option graph.Node :=
  m.places.val[n.val]?.bind written

def position (s : scope.Scopes) (n : graph.Node) : Option scope.Occurrence :=
  s.sites.val[n.val]?.join

/-- The slot that a written node fills, seen through its Grace markers. -/
inductive Placed (s : scope.Scopes) : graph.Node → Option walk.Position → Prop where
  | absent {n : graph.Node} : position s n = none → Placed s n none
  | stays {n : graph.Node} {p : scope.Occurrence} : position s n = some p →
      (p.position = .Grace → p.parent = none) → Placed s n (some p.position)
  | marker {n : graph.Node} {p : scope.Occurrence} {q : graph.Node}
      {r : Option walk.Position} : position s n = some p → p.position = .Grace →
      p.parent = some q → Placed s q r → Placed s n r

/-- The marker that applies to the occurrence `n`, whose result is `out`. -/
inductive Chosen (s : scope.Scopes) (m : overlay.Map) (g : graph.Graph) (n out : graph.Node)
    (marker : Option graph.Member) : Option graph.Member → Prop where
  | plain : marker = none → Chosen s m g n out marker none
  | read : invokedAt g m out = false → Chosen s m g n out marker none
  | made : raw m n = none → Chosen s m g n out marker none
  | slot {k : graph.Node} {p : Option walk.Position} : invokedAt g m out = true →
      raw m n = some k → Placed s k p →
      Chosen s m g n out marker (if p.any admits then marker else none)

end RustM4.Spread
