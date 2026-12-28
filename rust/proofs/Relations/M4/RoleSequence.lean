import Relations.M4.WrittenRows
import Relations.M4.Weave

namespace RustM4.Roles

open Aeneas.Std katlang_kernel «structure» signature

inductive Uses (g : graph.Graph) (refs : References) (m : Inputs)
    (id : graph.Instance) (level : scope.Level) (out : List graph.Node) :
    List scope.Row → List Read → Prop
  | none : Uses g refs m id level out [] []
  | next {r : scope.Row} {rs xs ys} {p : overlay.Place} {e : graph.Expression}
      (source : refs.map.places.val[r.value.val]? = some p)
      (ready : Present g refs p.detected) (read : g.nodes.val[p.detected.val]? = some e)
      (walk : Path g refs m [.Visit p.detected (row g refs id level out p.detected e.term)] xs)
      (more : Uses g refs m id level out rs ys) :
      Uses g refs m id level out (r::rs) (xs ++ ys)

structure Reading (g : graph.Graph) (refs : References) (m : Inputs)
    (s : signature.System) (id : graph.Instance) (k : Key) (eq : signature.Equation)
    (xs : List Read) : Prop where
  head : s.signatures.val[id.val]? = some (.Known (.Equation k))
  stored : s.equations.val[k.val]? = some eq
  empty : eq.reads.val = []
  graphOK : ∃ b : graph.Algorithm, ∃ l : scope.Level, ∃ out,
    g.bodies.val[id.val]? = some b ∧ b.assignment = none ∧
    refs.scopes.levels.val[id.val]? = some l ∧ Ownership.containsRows g b.output out ∧
    Uses g refs m id l out l.written.val xs
  slots : Safe g s
  space : xs.length ≤ Usize.max
  small : Small xs
  inside : id.val < s.rows.val.length

def Filled (g : graph.Graph) (refs : References) (m : Inputs)
    (s : signature.System) (id : graph.Instance) (k : Key) (eq : signature.Equation)
    (xs : List Read) (z : signature.System) : Prop :=
  Weave g refs m s xs {s with uses := z.uses} ∧ z.signatures = s.signatures ∧
  (∃ o, z.rows.val[id.val]? = some o ∧ o.val = xs.map Prod.fst) ∧
  (∃ v, z.equations.val[k.val]? = some {eq with reads := v} ∧
    v.val = Equations.assemble s.signatures.val z.uses.val (xs.map Prod.fst) []) ∧
  ∀ j, j ≠ k.val → z.equations.val[j]? = s.equations.val[j]?

end RustM4.Roles
