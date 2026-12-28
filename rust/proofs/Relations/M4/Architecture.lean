import Relations.M4.StructuralEdges

/-! The structural budget is a property of the submitted graph. The
inductive judgement requires a finite derivation, including on edges
costing zero. Reaching a shared child at a new depth incurs all its
costs again. Neither memo slots nor evaluator work appear in it. -/

namespace RustM4.Structural

open Aeneas.Std katlang_kernel

def iterative : graph.Term → Bool
  | .Unary .. | .Binary .. | .Comparison .. | .Select .. | .List .. => true
  | _ => false

def spread : graph.Term → Bool
  | .Spread .. => true
  | _ => false

def spine (g : graph.Graph) : Part → Bool
  | .Rows _ b => b
  | .Expr n => g.nodes.val[n.val]?.any fun e => iterative e.term
  | _ => false

def expansion (g : graph.Graph) : Part → Bool
  | .Expr n => g.nodes.val[n.val]?.any fun e => spread e.term
  | _ => false

/-- A group or list with no rows has no expression operand, even though
its stored rows are a vertex in the graph. -/
def populated (g : graph.Graph) (n : graph.Node) (next : List Arc) : Bool :=
  match (g.nodes.val[n.val]?.map (·.term) : Option graph.Term) with
  | some (.Capture r) | some (.List r) => g.rows.val[r.val]?.any fun v => !v.val.isEmpty
  | _ => !next.isEmpty

def bridge (g : graph.Graph) (q : Profile) (p target : Part) (next : List Arc) : Nat :=
  match q,target with
  | .Evaluation,.Expr n =>
    if populated g n next then
      if spine g p && !spine g target then 7
      else if expansion g p && !expansion g target then 8 else 0
    else 0
  | _,_ => 0

def Inspected (g : graph.Graph) (_q : Profile) (p : Part) (xs : List Arc) : Prop :=
  Children g false p xs

structure Diagram where
  nodes : List Part
  edges : Part → List Arc
  weight : Part → Nat
  extra : Part → Part → Nat

structure Layout (g : graph.Graph) (q : Profile) (d : Diagram) : Prop where
  capacity : d.nodes.length + 2 ≤ Usize.max
  bounded : ∀ p ∈ d.nodes, (d.edges p).length ≤ Usize.max
  arcs : ∀ p ∈ d.nodes, Inspected g q p (d.edges p)
  closed : ∀ p ∈ d.nodes, ∀ e ∈ d.edges p, e.part ∈ d.nodes
  charges : ∀ p ∈ d.nodes, ∀ site, ∃ nearest, Charge g q site p (d.weight p) nearest
  bridges : ∀ p ∈ d.nodes, ∀ e ∈ d.edges p,
    d.extra p e.part = bridge g q p e.part (d.edges e.part)

inductive Below (d : Diagram) : Part → Nat → Prop where
  | node {p h} (afford : d.weight p ≤ h)
      (fees : ∀ e ∈ d.edges p, d.weight p + d.extra p e.part ≤ h)
      (recurse : ∀ e ∈ d.edges p, Below d e.part (h - (d.weight p + d.extra p e.part))) :
      Below d p h

structure ExactHeight (d : Diagram) (p : Part) (h : Nat) : Prop where
  fits : Below d p h
  least : ∀ n, Below d p n → h ≤ n

inductive Descends (d : Diagram) : Part → Part → Prop where
  | edge {p} {e : Arc} : e ∈ d.edges p → Descends d p e.part
  | through {p r} {e : Arc} : e ∈ d.edges p → Descends d e.part r → Descends d p r

end RustM4.Structural
