import Proofs.M4.SourceAliasPublish

/-! A bundle needs one fresh row exactly when its mapped sequence is
different. This is measured in graph entries. An unchanged sequence
can be published even at the maximum row table length. -/

namespace RustM4.Configured.SourceGraphRoom

open Aeneas.Std katlang_kernel RustM2 AliasTrace

variable {m : overlay.Map} {g h : graph.Graph} {xs ys : List graph.Node}
  {n z : graph.Node} {r : graph.Rows}

def rowPrice (xs ys : List graph.Node) : Nat := if ys = xs then 0 else 1

private theorem placed (image : Out m n z) : overlay.Map.output m n = .ok z := by
  obtain ⟨p,h,rfl⟩ := image
  simp only [overlay.Map.output,overlay.Map.at,fetch,deref_val,bind_ok,h]

/-- Every temporary push has space, even before it is known whether the
mapped sequence will be reused. All elements of the sequence count. -/
private theorem mapRows (all : List.Forall₂ (Out m) xs ys)
    {it : core.slice.iter.Iter graph.Node} (pending : Rest it xs)
    (changed : Bool) (list : alloc.vec.Vec graph.Node)
    (space : list.val.length + xs.length ≤ Usize.max) :
    ∃ flag result, overlay.Map.bundle_loop it m changed list = .ok (flag,result) ∧
      result.val = list.val ++ ys ∧ (flag = false ↔ changed = false ∧ ys = xs) := by
  induction all generalizing it changed list with
  | nil =>
    rw [overlay.Map.bundle_loop.eq_def,exhausted pending,bind_ok]
    exact ⟨changed,list,rfl,by simp,by simp⟩
  | @cons n z xs ys image _ ih =>
    obtain ⟨next,get,later⟩ := RustM2.more pending
    rw [overlay.Map.bundle_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair,placed image,bind_ok]
    rw [List.length_cons] at space
    obtain ⟨w,push,eq⟩ := RustM2.push list z (by omega)
    have room : w.val.length + xs.length ≤ Usize.max := by simp [eq]; omega
    split
    next different =>
      obtain ⟨flag,result,run,form,off⟩ := ih later true w room
      have ne : z ≠ n := by simpa using different
      rw [bind_ok,push,bind_ok]
      exact ⟨flag,result,run,by simp [form,eq],by simp [off,ne]⟩
    next same =>
      obtain ⟨flag,result,run,form,off⟩ := ih later changed w room
      have equal : z = n := UScalar.eq_of_val_eq (by simpa using same)
      rw [bind_ok,push,bind_ok]
      exact ⟨flag,result,run,by simp [form,eq],by simpa only [List.cons.injEq,equal,true_and] using off⟩

/-- Only the row table grows. The optional new entry is appended after
all of the old rows. -/
structure Bundle (g h : graph.Graph) (r q : graph.Rows) (xs ys : List graph.Node) : Prop where
  rows : g.rows.val <+: h.rows.val
  length : h.rows.val.length = g.rows.val.length + rowPrice xs ys
  nodes : h.nodes = g.nodes
  members : h.members = g.members
  bodies : h.bodies = g.bodies
  reuse : ys = xs → q = r ∧ h = g
  fresh : ys ≠ xs → q.val = g.rows.val.length
  entries : ∀ v ∈ h.rows.val, v ∈ g.rows.val ∨ v.val = ys

theorem source_bundle_price {v : alloc.vec.Vec graph.Node}
    (read : g.rows.val[r.val]? = some v) (images : List.Forall₂ (Out m) v.val ys)
    (room : g.rows.val.length + rowPrice v.val ys ≤ Usize.max) :
    ∃ q h, overlay.Map.bundle m g r = .ok (q,h) ∧ Bundle g h r q v.val ys := by
  unfold overlay.Map.bundle graph.Graph.bundle_items
  simp only [fetch,deref_val,read,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  have pending : Rest ⟨v.deref,0⟩ v.val := by simpa only [deref_val] using rest_start v.deref
  obtain ⟨flag,list,run,contents,off⟩ :=
    mapRows images pending false (alloc.vec.Vec.new _) (by simp)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  cases flag with
  | false =>
    have same := (off.mp rfl).2
    exact ⟨r,g,rfl,⟨List.prefix_refl _,by simp [rowPrice,same],rfl,rfl,rfl,
      fun _ => ⟨rfl,rfl⟩,fun ne => (ne same).elim,fun _ hit => .inl hit⟩⟩
  | true =>
    have ne : ys ≠ v.val := fun same => Bool.noConfusion (off.mpr ⟨rfl,same⟩)
    have price : rowPrice v.val ys = 1 := by simp [rowPrice,ne]
    rw [price] at room
    obtain ⟨rs,push,add⟩ := RustM2.push g.rows list room
    simp only [↓reduceIte,graph.Graph.bundle,push,bind_ok]
    refine ⟨_,_,rfl,⟨⟨[list],add.symm⟩,?_,rfl,rfl,rfl,fun eq => (ne eq).elim,fun _ => ?_,?_⟩⟩
    · simp [add,price]
    · simp
    · intro w hit
      change w ∈ rs.val at hit
      rw [add,List.mem_append,List.mem_singleton] at hit
      rcases hit with old | rfl
      · exact .inl old
      exact .inr (by simpa using contents)

end RustM4.Configured.SourceGraphRoom
