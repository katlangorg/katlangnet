import Proofs.M4.UnstartedWalk

/-! Initial room and the literal empty tree used to report rejection
before parsing. Appending it leaves even the two reserved lists intact. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel RustM2 Lowering SourceImage

theorem prepared (n : Nat) (room : n + 1 ≤ Usize.max) :
    ∃ g, graph.Graph.empty = .ok g ∧ Prepared g n ∧ Reserved g := by
  obtain ⟨g,first,index,count,bodies,members,zero,rows,patterns⟩ := Lowering.start
  have r : g.rows.val.length = 1 := by simpa using congrArg List.length rows
  have p : g.patterns.val.length = 1 := by simpa using congrArg List.length patterns
  refine ⟨g,first,⟨index,count,?_⟩,Reserved.empty first⟩
  have also := first
  simp only [graph.Graph.empty,graph.Names.new,catalog.Catalog.new,bind_ok] at also
  obtain ⟨_,_,also⟩ := returned also
  obtain ⟨_,_,also⟩ := returned also
  cases Result.ok_injective also
  constructor <;> simp_all <;> omega

theorem append_empty {tree : raw.Tree} (e : raw.Tree.new = .ok tree)
    (t : Slice U16) (g : graph.Graph) (ts ns root ds first height) :
    lower.append 0#usize t ⟨ts,ns,tree,root,ds,first,height⟩ g = .ok (baseOf 0#usize g,g) := by
  rw [raw.Tree.new] at e
  cases Result.ok_injective e
  simp only [lower.append,core.slice.Slice.iter,bind_ok]
  rw [lower.append_loop0,exhausted (rest_start _)]
  simp only [bind_ok,uncurry_apply_pair]
  rw [lower.append_loop1,exhausted (rest_start _)]
  simp only [bind_ok,uncurry_apply_pair]
  rw [lower.append_loop2,exhausted (rest_start _)]
  simp only [bind_ok,uncurry_apply_pair]
  rw [lower.append_loop3,exhausted (rest_start _)]
  simp only [bind_ok,uncurry_apply_pair]
  rw [lower.append_loop4,exhausted (rest_start _)]
  simp only [bind_ok,uncurry_apply_pair,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  rw [lower.append_loop5,last (it := ⟨⟨alloc.vec.Vec.deref (alloc.vec.Vec.new raw.Scope),0⟩,0#usize⟩)
    (rest_start _)]
  simp only [bind_ok,uncurry_apply_pair]
  rfl

end RustM4.Configured
