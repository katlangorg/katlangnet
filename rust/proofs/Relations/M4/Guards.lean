import Relations.M4.Roles

/-! A possible structural miss can guard a demand by the first
recursive link on its receiver chain. Any definite structural, value,
or failure edge ends the search. -/

namespace RustM4.Roles

open Aeneas.Std katlang_kernel «structure» signature

def pendingEdge : Route → Bool
  | .Extension .May | .Intrinsic .May _ => true
  | _ => false

def continueAt (term : graph.Term) (route : Route) : Option graph.Node :=
  match term with
  | .Dot receiver _ _ none _ => if pendingEdge route then some receiver else none
  | _ => none

def key : Signature → Option Key
  | .Known (.Equation k) => some k
  | _ => none

def witness (s : signature.System) (ns : Namespace) : Option Key := do
  let .Runtime (some i) := ns | none
  let sig ← s.signatures.val[i.val]?
  let k ← key sig
  let e ← s.equations.val[k.val]?
  if e.link then some k else none

structure Catalog (s : signature.System) (ns : Namespace) : Prop where
  input : ∀ i, ns = .Runtime (some i) → i.val < s.signatures.val.length
  link : ∀ i sig k, ns = .Runtime (some i) → s.signatures.val[i.val]? = some sig →
    key sig = some k → k.val < s.equations.val.length

inductive Guarded (s : signature.System) (g : graph.Graph) (refs : References) :
    graph.Node → Option Key → Prop
  | inserted {n} (valid : Present g refs n) (synthetic : written refs.map n = none) :
      Guarded s g refs n none
  | link {n r k} (valid : Present g refs n) (stored : observation refs n = some r)
      (table : Catalog s r.receiver) (found : witness s r.receiver = some k) :
      Guarded s g refs n (some k)
  | last {n r} {e : graph.Expression} (valid : Present g refs n) (stored : observation refs n = some r)
      (table : Catalog s r.receiver) (absent : witness s r.receiver = none)
      (read : g.nodes.val[n.val]? = some e) (stop : continueAt e.term r.route = none) :
      Guarded s g refs n none
  | earlier {n r m k} {e : graph.Expression} (valid : Present g refs n) (stored : observation refs n = some r)
      (table : Catalog s r.receiver) (absent : witness s r.receiver = none)
      (read : g.nodes.val[n.val]? = some e) (more : continueAt e.term r.route = some m)
      (rest : Guarded s g refs m k) : Guarded s g refs n k

end RustM4.Roles
