import Proofs.M4.SourcePublishPrice

/-! A published body can itself appear as a later holder. Keep both
row addresses and the node addresses stored in every newly appended
row usable by the next publication. -/

namespace RustM4.Configured.SourceGraphRoom

open Aeneas.Std katlang_kernel RustM2 AliasTrace

variable {m : overlay.Map} {g h : graph.Graph} {id : graph.Instance}
  {xs ys : List graph.Node} {r q : graph.Rows}

structure RowIndex (m : overlay.Map) (g : graph.Graph) : Prop where
  aligned : m.places.val.length = g.nodes.val.length
  targets : ∀ p ∈ m.places.val, p.rewritten.val < g.nodes.val.length
  rows : ∀ v ∈ g.rows.val, ∀ n ∈ v.val, n.val < g.nodes.val.length
  addresses : ∀ (i : graph.Instance) {a}, g.bodies.val[i.val]? = some a →
    a.opens.val < g.rows.val.length ∧ a.output.val < g.rows.val.length

private theorem indices (idx : RowIndex m g) (images : List.Forall₂ (Out m) xs ys) :
    ∀ n ∈ ys, n.val < g.nodes.val.length := by
  induction images with
  | nil => simp
  | @cons _ _ xs ys out _ ih =>
    obtain ⟨p,read,rfl⟩ := out
    intro n hit
    rcases List.mem_cons.mp hit with rfl | tail
    · exact idx.targets _ (List.mem_of_getElem? read)
    exact ih n tail

private theorem after_bundle (idx : RowIndex m g)
    (read : r.val < g.rows.val.length) (images : List.Forall₂ (Out m) xs ys)
    (b : Bundle g h r q xs ys) : RowIndex m h ∧ q.val < h.rows.val.length := by
  have increase : g.rows.val.length ≤ h.rows.val.length := by rw [b.length]; omega
  constructor
  · refine ⟨by rw [b.nodes,idx.aligned],by rw [b.nodes]; exact idx.targets,?_,?_⟩
    · intro v hit n mem
      rw [b.nodes]
      rcases b.entries v hit with old | added
      · exact idx.rows v old n mem
      rw [added] at mem
      exact indices idx images n mem
    intro i a found
    rw [b.bodies] at found
    obtain ⟨o,p⟩ := idx.addresses i found
    exact ⟨lt_of_lt_of_le o increase,lt_of_lt_of_le p increase⟩
  by_cases same : ys = xs
  · rw [(b.reuse same).1]
    exact lt_of_lt_of_le read increase
  rw [b.fresh same,b.length]
  simp [rowPrice,same]

private theorem after_edit (idx : RowIndex m g) {a : graph.Algorithm}
    (here : g.bodies.val[id.val]? = some a)
    (left : r.val < g.rows.val.length) (right : q.val < g.rows.val.length) :
    RowIndex m (Lowering.put g id {a with opens := r, output := q}) := by
  refine ⟨idx.aligned,idx.targets,idx.rows,?_⟩
  intro i body get
  by_cases eq : i = id
  · subst i
    rw [Lowering.put_self here] at get
    cases Option.some.inj get
    exact ⟨left,right⟩
  rw [Lowering.put_other _ eq] at get
  exact idx.addresses i get

/-- One successful publication preserves every premise needed by a
later publication. Even an earlier holder may be visited again. -/
theorem source_publish_index (idx : RowIndex m g) {cost : Nat} (price : Price m g id cost)
    (room : g.rows.val.length + cost ≤ Usize.max)
    (run : overlay.Map.publish m g id = .ok h) : RowIndex m h := by
  obtain ⟨a,v,w,os,rs,owner,opens,output,first,second,rfl⟩ := price
  obtain ⟨left,right⟩ := idx.addresses id owner
  obtain ⟨i,u,one,b⟩ := source_bundle_price opens first (by omega)
  obtain ⟨mid,fresh⟩ := after_bundle idx left first b
  have length := b.length
  have saved : u.rows.val[a.output.val]? = some w := by
    obtain ⟨more,add⟩ := b.rows
    rw [← add,List.getElem?_append_left right,output]
  obtain ⟨j,t,two,c⟩ := source_bundle_price saved second (by omega)
  obtain ⟨last,address⟩ := after_bundle mid (by omega) second c
  have here : t.bodies.val[id.val]? = some a := by rw [c.bodies,b.bodies,owner]
  unfold overlay.Map.publish at run
  rw [Transport.body owner,bind_ok,one,bind_ok] at run
  simp only [uncurry_apply_pair] at run
  rw [two,bind_ok] at run
  simp only [uncurry_apply_pair] at run
  rw [Lowering.edit here,bind_ok,uncurry_apply_pair] at run
  cases Result.ok_injective run
  exact after_edit last here (by rw [c.length]; omega) address

theorem source_publish_next (idx : RowIndex m g)
    (valid : id.val < g.bodies.val.length) (room : g.rows.val.length + 2 ≤ Usize.max) :
    ∃ h cost, overlay.Map.publish m g id = .ok h ∧ RowIndex m h ∧
      Publication g h cost ∧ cost ≤ 2 := by
  have here := List.getElem?_eq_getElem valid
  obtain ⟨left,right⟩ := idx.addresses id here
  obtain ⟨cost,price⟩ := source_publish_inputs here left right idx.rows idx.aligned
  have small := price.bound
  obtain ⟨h,run,pub⟩ := source_publish_price price (by omega)
  exact ⟨h,cost,run,source_publish_index idx price (by omega) run,pub,small⟩

end RustM4.Configured.SourceGraphRoom
