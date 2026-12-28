import Relations.M4.RoleJobs

/-! A trace of consumers in written order. A value position is determined
by the incoming edge, before visiting the corresponding subtree. The
first spread makes later callback and loop positions unknown. -/

namespace RustM4.Roles

open Aeneas.Std katlang_kernel «structure» signature

def Connected (g : graph.Graph) (refs : References) : graph.Term → Prop
  | .Call n _ => Present g refs n
  | .Dot r _ _ rows f => Present g refs r ∧ Present g refs f ∧
    ∀ i, rows = some i → ∃ v, g.rows.val[i.val]? = some v
  | _ => True

abbrev Read := graph.Node × Role

inductive Path (g : graph.Graph) (refs : References) (m : Inputs) :
    Jobs → List Read → Prop
  | done : Path g refs m [] []
  | visit {n : graph.Node} {mode} {ts : Jobs} {xs} {e : graph.Expression}
      (ready : Present g refs n) (here : g.nodes.val[n.val]? = some e)
      (links : Connected g refs e.term)
      (space : ts.length + 3 ≤ Usize.max)
      (tail : Path g refs m (spawn g refs m n mode e.term ++ ts) xs) :
      Path g refs m (.Visit n mode :: ts) ((n,mode)::xs)
  | lastChild {n : graph.Node} {i : Usize} {ts : Jobs} {xs cs} {e : graph.Expression}
      (here : g.nodes.val[n.val]? = some e) (edges : Ownership.children g e.term = some cs)
      (endAt : cs[i.val]? = none) (tail : Path g refs m ts xs) :
      Path g refs m (.Children n i :: ts) xs
  | child {j : Usize} {n : graph.Node} {i : Usize} {ts : Jobs} {xs cs} {a : Ownership.Address} {e : graph.Expression}
      (here : g.nodes.val[n.val]? = some e) (edges : Ownership.children g e.term = some cs)
      (atI : cs[i.val]? = some a) (step : j.val = i.val + 1)
      (space : ts.length + 2 ≤ Usize.max)
      (tail : Path g refs m (.Visit a.1 .Value :: .Children n j :: ts) xs) :
      Path g refs m (.Children n i :: ts) xs
  | lastArg {r : graph.Rows} {i : Usize} {a} {ts : Jobs} {xs} {v : alloc.vec.Vec graph.Node} (rows : g.rows.val[r.val]? = some v)
      (endAt : v.val[i.val]? = none) (tail : Path g refs m ts xs) :
      Path g refs m (.Slot r i a :: ts) xs
  | arg {j k : Usize} {r : graph.Rows} {i : Usize} {a : roles.Argument} {ts : Jobs} {xs} {v : alloc.vec.Vec graph.Node} {n : graph.Node} {e : graph.Expression}
      (rows : g.rows.val[r.val]? = some v) (atI : v.val[i.val]? = some n)
      (step : j.val = i.val + 1) (index : k.val = a.index.val + 1)
      (here : g.nodes.val[n.val]? = some e) (ready : Present g refs n)
      (space : ts.length + 2 ≤ Usize.max)
      (tail : Path g refs m
        (.Visit n (argument a.kind a.index.val a.known a.guard) ::
         .Slot r j (nextSlot g refs m a n e.term k) :: ts) xs) :
      Path g refs m (.Slot r i a :: ts) xs

end RustM4.Roles
