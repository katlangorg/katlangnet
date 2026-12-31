import Proofs.M4.Index
import Proofs.Frames

/-! After it has copied the bodies of the used modules, `renew` sends every
stored handle to its copy. A handle without a copy stays, so both lookups
return for any two aligned indexes. Handles may share a copy and entries
may repeat. Each pass replaces the entry under its cursor and leaves the
others alone. The code that follows reads the vector that the returned
closure rebuilds, and the maps below describe that vector. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 modules.source materialization.copy

/-- What a pass does to one entry determines the vector it rebuilds, from
any cursor and behind any finished prefix. An entry under the cursor keeps
the cursor below the slice bound, so the saturating step is exact. -/
private theorem mapped {α : Type} {f : α → α}
    {loop : Vec α → Usize → Result (Slice α × (Slice α → Vec α))}
    (stop : ∀ v i, v.val[i.val]? = none → loop v i = .ok (v.slice.set_opt i none,fun s => ⟨s⟩))
    (step : ∀ v i x, v.val[i.val]? = some x →
      loop v i = loop (RustM3.write v i (f x)) (RustM3.Layout.inc i))
    {v : Vec α} {i : Usize} {before rest : List α}
    (shape : v.val = before ++ rest) (pos : i.val = before.length) :
    ∃ s back, loop v i = .ok (s,back) ∧ (back s).val = before ++ rest.map f := by
  induction rest generalizing before v i with
  | nil =>
    refine ⟨_,_,stop v i (by simp [shape,pos]),?_⟩
    rw [RustM3.Slots.untouched,shape,List.map_nil]
  | cons x rest ih =>
    have read : v.val[i.val]? = some x := by simp [shape,pos]
    have room := (List.getElem?_eq_some_iff.mp read).choose.trans_le v.property
    have changed : (RustM3.write v i (f x)).val = (before ++ [f x]) ++ rest := by
      rw [RustM3.write_val,shape,pos,List.set_append_right _ _ le_rfl]
      simp
    obtain ⟨s,back,run,eq⟩ := ih changed ((RustM3.Layout.inc_val i room).trans (by simp [pos]))
    exact ⟨s,back,(step v i x read).trans run,by simpa using eq⟩

/-- A pass reads the entry under its cursor and writes back in place. -/
private theorem access {α β : Type} (v : Vec α) (i : Usize)
    (next : Option α → (Option α → Slice α) → (Slice α → Vec α) → Result β) :
    (do
      let (s,back) ← lift (alloc.vec.Vec.deref_mut v)
      let (o,save) ← core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α) s i
      next o save back) = next v.val[i.val]? (v.slice.set_opt i) (fun s => ⟨s⟩) := by
  rw [lift,bind_ok]
  change Aeneas.Std.bind (core.slice.Slice.get_mut _ (alloc.vec.Vec.deref_mut v).1 i) _ = _
  rw [RustM3.update,bind_ok]
  rfl

private theorem roots {c : Copies} {body : graph.Instance → graph.Instance}
    (copy : ∀ i, Copies.body c i = .ok (body i)) (v : Vec Source) :
    ∃ s back, materialization.renew_loop1 v c.bodies c.nodes c.pairs c.work 0#usize =
        .ok (s,back) ∧
      (back s).val = v.val.map (fun x => {x with root := x.root.map body}) := by
  refine mapped (loop := (materialization.renew_loop1 · c.bodies c.nodes c.pairs c.work ·))
    (before := []) ?_ ?_ rfl rfl
  · intro v i last
    rw [materialization.renew_loop1,access,last]
  · intro v i x read
    rw [materialization.renew_loop1,access,read]
    cases root : x.root <;> simp only [root,copy,lift,bind_ok] <;> rfl

private theorem clauses {c : Copies} {body : graph.Instance → graph.Instance}
    {node : graph.Node → graph.Node} (copy : ∀ i, Copies.body c i = .ok (body i))
    (again : ∀ j, Copies.node c j = .ok (node j)) (v : Vec PendingBody) :
    ∃ s back, materialization.renew_loop2 v c.bodies c.nodes c.pairs c.work 0#usize =
        .ok (s,back) ∧
      (back s).val = v.val.map (fun x =>
        {x with body := body x.body, directive := node x.directive}) := by
  refine mapped (loop := (materialization.renew_loop2 · c.bodies c.nodes c.pairs c.work ·))
    (before := []) ?_ ?_ rfl rfl
  · intro v i last
    rw [materialization.renew_loop2,access,last]
  · intro v i x read
    rw [materialization.renew_loop2,access,read]
    simp only [copy,again,lift,bind_ok]
    rfl

/-- The last two passes of `renew` return for all modules and pending
clauses. They change only the root of a module and the body and directive
of a clause. A refusal recorded earlier stays with its clause. -/
theorem source_clause_remap {c : Copies} (bodies : Ownership.Aligned c.bodies)
    (nodes : Ownership.Aligned c.nodes) (sources : Vec Source) (pending : Vec PendingBody) :
    ∃ (body : graph.Instance → graph.Instance) (node : graph.Node → graph.Node)
      (s : Slice Source) (back : Slice Source → Vec Source)
      (t : Slice PendingBody) (save : Slice PendingBody → Vec PendingBody),
      (∀ i, Copies.body c i = .ok (body i)) ∧ (∀ j, Copies.node c j = .ok (node j)) ∧
      materialization.renew_loop1 sources c.bodies c.nodes c.pairs c.work 0#usize =
        .ok (s,back) ∧
      (back s).val = sources.val.map (fun x => {x with root := x.root.map body}) ∧
      materialization.renew_loop2 pending c.bodies c.nodes c.pairs c.work 0#usize =
        .ok (t,save) ∧
      (save t).val = pending.val.map (fun x =>
        {x with body := body x.body, directive := node x.directive}) := by
  choose b found _ using fun i => Ownership.indexed bodies i 0#usize
  choose n seen _ using fun j => Ownership.indexed nodes j 0#usize
  have copy (i) : Copies.body c i = .ok ((b i).getD i) := by
    change Aeneas.Std.bind (scope.Index.get c.bodies i 0#usize) _ = _
    rw [found,bind_ok]
    cases b i <;> rfl
  have again (j) : Copies.node c j = .ok ((n j).getD j) := by
    change Aeneas.Std.bind (scope.Index.get c.nodes j 0#usize) _ = _
    rw [seen,bind_ok]
    cases n j <;> rfl
  obtain ⟨s,back,first,left⟩ := roots copy sources
  obtain ⟨t,save,second,right⟩ := clauses copy again pending
  exact ⟨_,_,s,back,t,save,copy,again,first,left,second,right⟩

end RustM4.Clauses
