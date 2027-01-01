import Proofs.M4.SourceBundlePrice
import Proofs.M4.SourceGraphBounds

/-! Address space for publications outside the paid occurrence pass.
The open targets and the output are mapped in that order. Each bundle
can reuse its old row independently. The edit never allocates a node. -/

namespace RustM4.Configured.SourceGraphRoom

open Aeneas.Std katlang_kernel RustM2 AliasTrace

variable {m : overlay.Map} {g h k : graph.Graph} {id : graph.Instance}
  {cost : Nat} {xs ys : List graph.Node}

/-- The two prices are calculated on the same initial graph. Each
input address is required to name an existing row. -/
def Price (m : overlay.Map) (g : graph.Graph) (id : graph.Instance) (cost : Nat) : Prop :=
  ∃ a v w os rs, g.bodies.val[id.val]? = some a ∧
    g.rows.val[a.opens.val]? = some v ∧ g.rows.val[a.output.val]? = some w ∧
    List.Forall₂ (Out m) v.val os ∧ List.Forall₂ (Out m) w.val rs ∧
    cost = rowPrice v.val os + rowPrice w.val rs

private theorem images_of
    (valid : ∀ n ∈ xs, n.val < m.places.val.length) :
    ∃ ys, List.Forall₂ (Out m) xs ys := by
  induction xs with
  | nil => exact ⟨[],.nil⟩
  | cons n xs ih =>
    obtain ⟨ys,rest⟩ := ih (fun i hit => valid i (List.mem_cons_of_mem _ hit))
    have atN := List.getElem?_eq_getElem (valid n List.mem_cons_self)
    exact ⟨_::ys,.cons ⟨_,atN,rfl⟩ rest⟩

theorem source_publish_inputs {a : graph.Algorithm}
    (body : g.bodies.val[id.val]? = some a)
    (opens : a.opens.val < g.rows.val.length) (output : a.output.val < g.rows.val.length)
    (valid : ∀ v ∈ g.rows.val, ∀ n ∈ v.val, n.val < g.nodes.val.length)
    (aligned : m.places.val.length = g.nodes.val.length) : ∃ cost, Price m g id cost := by
  have left := List.getElem?_eq_getElem opens
  have right := List.getElem?_eq_getElem output
  have ok : ∀ v ∈ g.rows.val, ∀ n ∈ v.val, n.val < m.places.val.length := by
    rw [aligned]
    exact valid
  obtain ⟨os,first⟩ := images_of (ok _ (List.mem_of_getElem? left))
  obtain ⟨rs,second⟩ := images_of (ok _ (List.mem_of_getElem? right))
  exact ⟨_,a,_,_,os,rs,body,left,right,first,second,rfl⟩

theorem Price.bound (q : Price m g id cost) : cost ≤ 2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := q
  unfold rowPrice
  split <;> split <;> decide

private theorem restore {a : graph.Algorithm} (read : g.bodies.val[id.val]? = some a) :
    Lowering.put g id a = g := by
  have same : RustM3.write g.bodies id a = g.bodies := by
    apply alloc.vec.Vec.ext
    obtain ⟨_,eq⟩ := List.getElem?_eq_some_iff.mp read
    rw [RustM3.write_val,← eq,List.set_getElem_self]
  rw [Lowering.put,same]

private theorem held {i : Nat} {xs ys : List α} {x : α}
    (prior : xs <+: ys) (found : xs[i]? = some x) : ys[i]? = some x := by
  obtain ⟨_,rfl⟩ := prior
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).choose]

structure Publication (g h : graph.Graph) (cost : Nat) : Prop where
  rows : g.rows.val <+: h.rows.val
  length : h.rows.val.length = g.rows.val.length + cost
  nodes : h.nodes = g.nodes
  members : h.members = g.members
  bodies : h.bodies.val.length = g.bodies.val.length
  reuse : cost = 0 → h = g

private theorem free (zero : rowPrice xs ys = 0) : ys = xs := by
  unfold rowPrice at zero
  split at zero
  · assumption
  contradiction

/-- Sufficient space for exactly the requested growth ensures both
publications return, including the case of two shared input rows. -/
theorem source_publish_price (q : Price m g id cost)
    (room : g.rows.val.length + cost ≤ Usize.max) :
    ∃ h, overlay.Map.publish m g id = .ok h ∧ Publication g h cost := by
  obtain ⟨a,v,w,os,rs,owner,opens,output,first,second,rfl⟩ := q
  obtain ⟨i,u,one,b⟩ := source_bundle_price opens first (by omega)
  have length := b.length
  obtain ⟨j,t,two,c⟩ :=
    source_bundle_price (held b.rows output) second (by omega)
  have here : t.bodies.val[id.val]? = some a := by rw [c.bodies,b.bodies,owner]
  unfold overlay.Map.publish
  rw [Transport.body owner,bind_ok,one,bind_ok]
  simp only [uncurry_apply_pair]
  rw [two,bind_ok]
  simp only [uncurry_apply_pair]
  rw [Lowering.edit here,bind_ok,uncurry_apply_pair]
  refine ⟨_,rfl,⟨b.rows.trans c.rows,?_,c.nodes.trans b.nodes,c.members.trans b.members,?_,?_⟩⟩
  · exact c.length.trans (by rw [length,Nat.add_assoc])
  · simp [Lowering.put,RustM3.write_val,c.bodies,b.bodies]
  · intro zero
    obtain ⟨x,y⟩ := Nat.add_eq_zero_iff.mp zero
    obtain ⟨oi,ug⟩ := b.reuse (free x)
    obtain ⟨rj,tu⟩ := c.reuse (free y)
    rw [oi,rj,tu,ug]
    exact restore owner

/-- The conservative allowance of two rows per publication is enough.
It creates no charge for a reused row. -/
theorem source_two_rows (q : Price m g id cost)
    (room : g.rows.val.length + 2 ≤ Usize.max) :
    ∃ h, overlay.Map.publish m g id = .ok h ∧ Publication g h cost ∧
      h.nodes.val.length + h.rows.val.length ≤ g.nodes.val.length + g.rows.val.length + 2 := by
  have bound := q.bound
  obtain ⟨t,run,ok⟩ := source_publish_price q (by omega)
  exact ⟨t,run,ok,by rw [ok.length,ok.nodes]; omega⟩

end RustM4.Configured.SourceGraphRoom
