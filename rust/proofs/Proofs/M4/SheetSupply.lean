import Proofs.M4.SheetLeaf

/-! Projection consumes one source slot per graph entry. A written
spread is recognized at that position, before projecting its child.
A nested nullary invocation is retained without executing it. -/

namespace RustM4.Sheet

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {a : Analysis} {m : graph.Member} {t : Text}

theorem Supply.slot {n w} (aligned : Ownership.Aligned a.scopes.captures)
    (h : Supply t g a m n w) : projection.slot a m n w = .ok (.Ok w) := by
  rcases w with ⟨expr,spread⟩
  cases spread with
  | true =>
    obtain ⟨_,_,_,node,term,child⟩ := h
    simp [projection.slot,Spread.expression node,term,child.project aligned]
  | false =>
    change Expr t g a m true n expr at h
    have read := h.project aligned
    obtain ⟨x,node,_,leaf⟩ := h
    generalize eq : x.term = form at leaf
    generalize written : expr.term = term at leaf
    cases leaf with
    | constant atom => cases atom <;> simp [projection.slot,Spread.expression node,eq,read]
    | nested _ _ => simp [projection.slot,Spread.expression node,eq,read]

private theorem pairwise {α β : Type} {R : α → β → Prop} (w : Vec β)
    (loop : Cursor α → Vec β → Option source.Limit → Result (Vec β × Option source.Limit))
    (stop : ∀ i a, Rest i.iter [] → loop i a none = .ok (a,none))
    (work : ∀ i j x a y b, core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter α) i = .ok (some (i.count,x),j) →
      w.val[i.count.val]? = some y → R x y → alloc.vec.Vec.push a y = .ok b →
      loop i a none = loop j b none)
    {xs ys} (pairs : List.Forall₂ R xs ys) {i : Cursor α} (rest : Rest i.iter xs)
    {a : Vec β} (index : i.count.val = a.val.length) (whole : w.val = a.val ++ ys) :
    loop i a none = .ok (w,none) := by
  induction pairs generalizing i a with
  | nil =>
    have eq : w = a := alloc.vec.Vec.ext w a (by simpa using whole)
    rw [stop _ _ rest,eq]
  | @cons x y xs ys pair tail ih =>
    have size := w.property
    rw [whole,List.length_append,List.length_cons] at size
    have width := tail.length_eq
    obtain ⟨j,get,after,step⟩ := RustM4.advance (it := i) rest (by simp;omega)
    have atY : w.val[i.count.val]? = some y := by
      rw [whole,index,List.getElem?_append_right (by omega)]
      simp
    obtain ⟨b,put,values⟩ := RustM2.push a y (by omega)
    rw [work _ _ _ _ _ _ get atY pair put]
    exact ih after (by simp [values,step,index]) (by simp [whole,values])

theorem parameters {current : graph.Graph} {id : graph.Instance} {proc ps w}
    (stored : current.bodies.val[id.val]? = some proc)
    (read : current.patterns.val[proc.parameters.val]? = some ps)
    (pairs : List.Forall₂ (Binder t g) ps.val (w : Vec syntax.Parameter).val) :
    projection.parameters current id (alloc.vec.Vec.deref w) = .ok (.Ok w) := by
  let loop := fun i v f => projection.parameters_loop i (alloc.vec.Vec.deref w) v f
  let start : Cursor graph.Pattern := ⟨⟨alloc.vec.Vec.deref ps,0⟩,0#usize⟩
  have result : loop start (alloc.vec.Vec.new _) none = .ok (w,none) := by
    refine pairwise w loop ?_ ?_ pairs (by simp [start,Rest]) (by simp [start]) (by simp)
    · intro i v endAt
      unfold loop
      rw [projection.parameters_loop,last endAt,bind_ok]
      rfl
    · intro i j x acc y next get atY pair put
      unfold loop
      rw [projection.parameters_loop,get,bind_ok]
      simp [core.option.Option.is_none,fetch,atY,pair.parameter,put]
  unfold loop start at result
  simp [projection.parameters,Transport.body stored,graph.Graph.items,fetch,read,
    bne_iff_ne,eqval,pairs.length_eq,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,result]

private abbrev arguments (a : Analysis) (m : graph.Member) (w : Vec syntax.Argument)
    (i : Cursor graph.Node) (v : Vec syntax.Argument) (f : Option source.Limit) :=
  projection.supply_loop i a.deferred a.clause a.admission a.document a.program a.root a.region
    a.prelude a.scopes a.facts a.meter a.map a.selection a.provisional a.structural
    a.modules a.withheld a.reports a.rewrites a.exposure m (alloc.vec.Vec.deref w) v f

theorem supply {id : graph.Rows} {nodes} {w : Vec syntax.Argument}
    (aligned : Ownership.Aligned a.scopes.captures)
    (read : a.program.rows.val[id.val]? = some nodes)
    (pairs : List.Forall₂ (Supply t g a m) nodes.val w.val) :
    projection.supply a m id (alloc.vec.Vec.deref w) = .ok (.Ok w) := by
  let start : Cursor graph.Node := ⟨⟨alloc.vec.Vec.deref nodes,0⟩,0#usize⟩
  have result : arguments a m w start (alloc.vec.Vec.new _) none = .ok (w,none) := by
    refine pairwise w (arguments a m w) ?_ ?_ pairs (by simp [start,Rest]) (by simp [start]) (by simp)
    · intro i v endAt
      unfold arguments
      rw [projection.supply_loop,last endAt,bind_ok]
      rfl
    · intro i j x acc y next get atY pair put
      unfold arguments
      rw [projection.supply_loop,get,bind_ok]
      simp [core.option.Option.is_none,fetch,atY,pair.slot aligned,put]
  unfold arguments start at result
  simp [projection.supply,graph.Graph.bundle_items,fetch,read,
    bne_iff_ne,eqval,pairs.length_eq,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,result]

end RustM4.Sheet
