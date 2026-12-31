import Proofs.M4.ChildOrder
import Proofs.M4.Stack

/-! Schedule the children of an expression that has no copy yet. Its own
departure lies below them, so every child is handled first. The loops
of the extracted visit differ only in the term that they read. Each
round puts the next child on top. The children therefore wait in
reverse order, and a repeated node waits once for each position. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel materialization.copy

namespace SourceCopyChildren

variable {g : graph.Graph} {t : graph.Term} {es : List Ownership.Address}

private def Rounds (g : graph.Graph) (t : graph.Term)
    (loop : Usize → walk.Pending materialization.copy.Task →
      Result (walk.Pending materialization.copy.Task)) : Prop :=
  ∀ i p, loop i p = do
    let o ← walk.child g t i
    match o with
    | none => .ok p
    | some x =>
      let (n,_) := x
      let q ← walk.Pending.push p (.Visit n)
      let j ← lift (core.num.Usize.saturating_add i 1#usize)
      loop j q

private theorem target (x : Ownership.Child) : (Ownership.address x).1 = x.1 := by
  obtain ⟨_,p⟩ := x
  cases p <;> rfl

private theorem schedule {loop} (rounds : Rounds g t loop)
    (order : Ownership.children g t = some es) (bound : es.length ≤ Usize.max)
    {rest : List Ownership.Address} {i : Usize} {s : walk.Pending materialization.copy.Task}
    {ys : List materialization.copy.Task} (left : es.drop i.val = rest) (work : Stack s ys)
    (room : ys.length + rest.length ≤ Usize.max) :
    ∃ w, loop i s = .ok w ∧
      Stack w ((rest.map fun a => materialization.copy.Task.Visit a.1).reverse ++ ys) := by
  induction rest generalizing i s ys with
  | nil =>
    obtain ⟨o,call,here⟩ := Ownership.child_order order i
    rw [List.getElem?_eq_none (List.drop_eq_nil_iff.mp left),Option.map_eq_none_iff] at here
    subst o
    exact ⟨s,by rw [rounds,call,bind_ok],work⟩
  | cons a rest ih =>
    rw [List.length_cons] at room
    have here : es[i.val]? = some a := by rw [←List.head?_drop,left];rfl
    have lt := (List.getElem?_eq_some_iff.mp here).choose
    obtain ⟨o,call,found⟩ := Ownership.child_order order i
    obtain ⟨⟨n,pos⟩,rfl,rfl⟩ := Option.map_eq_some_iff.mp (found.trans here)
    obtain ⟨q,put,more⟩ := work.push (.Visit n) (by omega)
    have next : (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 :=
      RustM3.Layout.inc_val i (by omega)
    obtain ⟨w,run,last⟩ := ih (by rw [next,←List.tail_drop,left];rfl) more
      (by rw [List.length_cons];omega)
    refine ⟨w,?_,by simpa [target] using last⟩
    rw [rounds,call]
    simp [put,lift,run]

private theorem returns {loop} (rounds : Rounds g t loop)
    (order : Ownership.children g t = some es) (c : Copies)
    {s : walk.Pending materialization.copy.Task} {ys : List materialization.copy.Task}
    (work : Stack s ys) (room : ys.length + es.length ≤ Usize.max) :
    ∃ w, (do let p ← loop 0#usize s; .ok ({c with work := p},g)) =
        Result.ok (({c with work := w} : Copies),g) ∧
      Stack w ((es.map fun a => materialization.copy.Task.Visit a.1).reverse ++ ys) := by
  obtain ⟨w,run,last⟩ := schedule rounds order (by omega) (i := 0#usize) (by simp) work room
  exact ⟨w,by rw [run,bind_ok],last⟩

end SourceCopyChildren

open SourceCopyChildren in
theorem source_copy_children {g : graph.Graph} {n : graph.Node} {e : graph.Expression}
    {c : Copies} {xs : List materialization.copy.Task} {es : List Ownership.Address}
    (miss : scope.Index.get c.nodes n 0#usize = .ok none)
    (read : g.nodes.val[n.val]? = some e) (ordinary : ∀ i, e.term ≠ .Block i)
    (children : Ownership.children g e.term = some es) (work : Stack c.work xs)
    (room : xs.length + 1 + es.length ≤ Usize.max) :
    ∃ w, Copies.visit c g n = .ok ({c with work := w},g) ∧
      Stack w
        ((es.map fun a => materialization.copy.Task.Visit a.1).reverse ++ .Leave n :: xs) := by
  obtain ⟨s,put,start⟩ := work.push (.Leave n) (by omega)
  have get : graph.Graph.expr g n = .ok e := by simp [graph.Graph.expr,fetch,read]
  have finish {loop} (rounds : Rounds g e.term loop) :=
    returns rounds children c start (by rw [List.length_cons];omega)
  delta Copies.visit
  rw [miss,bind_ok,put,bind_ok,get,bind_ok]
  obtain ⟨term,_,_⟩ := e
  cases term with
  | Block i => exact (ordinary i rfl).elim
  | Number a => exact finish (Copies.visit_loop0.eq_1 · · g a)
  | Text a b => exact finish (Copies.visit_loop1.eq_1 · · g a b)
  | Boolean a => exact finish (Copies.visit_loop2.eq_1 · · g a)
  | Empty => exact finish (Copies.visit_loop3.eq_1 · · g)
  | Read a => exact finish (Copies.visit_loop4.eq_1 · · g a)
  | Parameter a => exact finish (Copies.visit_loop5.eq_1 · · g a)
  | Hole => exact finish (Copies.visit_loop6.eq_1 · · g)
  | Grace a i j => exact finish (Copies.visit_loop7.eq_1 · · g a i j)
  | Capture r => exact finish (Copies.visit_loop8.eq_1 · · g r)
  | List r => exact finish (Copies.visit_loop9.eq_1 · · g r)
  | Call a r => exact finish (Copies.visit_loop10.eq_1 · · g a r)
  | Dot a m o r b => exact finish (Copies.visit_loop11.eq_1 · · g a m o r b)
  | Select a r => exact finish (Copies.visit_loop12.eq_1 · · g a r)
  | Spread a o => exact finish (Copies.visit_loop13.eq_1 · · g a o)
  | Unary k a => exact finish (Copies.visit_loop14.eq_1 · · g k a)
  | Binary k a b => exact finish (Copies.visit_loop15.eq_1 · · g k a b)
  | Comparison a r => exact finish (Copies.visit_loop16.eq_1 · · g a r)

end RustM4.Clauses
