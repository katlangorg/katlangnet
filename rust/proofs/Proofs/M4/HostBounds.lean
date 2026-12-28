import Proofs.M4.HostBodies
import Proofs.M4.HostPolicies
import Proofs.M4.HostPatterns
import Proofs.M4.HostExpressions

namespace RustM4.Host.Bounds

open Aeneas.Std katlang_kernel RustM2

theorem declarations (g : graph.Graph) (a : Slice host.Access) (count : Usize) :
    ∃ b, host.bounds.declarations g a count = .ok b ∧ (b = true ↔ Declarations g a count.val) := by
  obtain ⟨x,one,hx⟩ := bodies g count (rest_start (alloc.vec.Vec.deref g.bodies)) true
  obtain ⟨y,two,hy⟩ := members g.names count (rest_start (alloc.vec.Vec.deref g.members)) x
  obtain ⟨z,three,hz⟩ := policies g.names (rest_start a) y
  unfold declaration at one
  exact ⟨z,by simp [host.bounds.declarations,core.slice.Slice.iter,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,one,two,three],
    by simp [hz,hy,hx,Declarations,and_assoc]⟩

def ready (g : graph.Graph) (count : Usize) : host.Entry → Bool
  | .Algorithm i => decide (i < count)
  | .Expression i => decide (i < alloc.vec.Vec.len g.nodes)

theorem ready_iff (g : graph.Graph) (count : Usize) (entry : host.Entry) :
    ready g count entry = true ↔ Starts g count.val entry := by
  cases entry <;> simp [Starts,ready,UScalar.lt_equiv]

theorem valid (g : graph.Graph) (a : Slice host.Access) (count : Usize) (entry : host.Entry) :
    ∃ b, host.bounds.valid g a count entry = .ok b ∧ (b = true ↔ Valid g a count.val entry) := by
  obtain ⟨x,one,hx⟩ := expressions g count (rest_start (alloc.vec.Vec.deref g.nodes))
    (ready g count entry)
  obtain ⟨y,two,hy⟩ := rows (v := g.nodes) (rest_start (alloc.vec.Vec.deref g.rows)) x
  obtain ⟨z,three,hz⟩ := chains (v := g.nodes) (rest_start (alloc.vec.Vec.deref g.links)) y
  obtain ⟨p,four,hp⟩ := patterns g
  obtain ⟨d,five,hd⟩ := declarations g a count
  refine ⟨z && p && d,?_,by simp [hz,hy,hx,hp,hd,ready_iff,Valid,and_assoc]⟩
  cases entry <;> cases z <;> cases p <;>
    simp [host.bounds.valid,host.bounds.fits,ready,core.slice.Slice.iter] at one ⊢ <;>
    simp [one,two,three,four,five]

end RustM4.Host.Bounds
