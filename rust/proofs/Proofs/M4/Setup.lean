import Proofs.M4.OtherSlots
import Proofs.M4.Parents
import Proofs.M4.Network

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM2 Ownership

structure Unused (f : Flow) : Prop where
  rows : f.row_slots.val = []
  known : Aligned f.distinct
  codes : f.distinct.entries.val = []
  seen : Aligned f.accepted
  tests : f.accepted.entries.val = []
  fresh : Aligned f.bundles
  initialized : f.bundles.entries.val = []
  joins : Aligned f.joined
  unjoined : f.joined.entries.val = []
  empty : Stack f.work []

theorem setup_slots {g : graph.Graph} {s : scope.Scopes}
    (layout : Layout g s) (m : budget.Meter)
    (room : 4 * g.bodies.val.length ≤ Usize.max) :
    ∃ f, exposure.Flow.new g s m = .ok f ∧ f.clock = m ∧
      f.levels.links.val = physical g s ∧ f.levels.links.val.length = g.bodies.val.length ∧
      Planned g.bodies.val.length f ∧ Unused f := by
  obtain ⟨l,created,physicalLinks,size⟩ := construct layout
  obtain ⟨b,new₁,valid₁,empty₁,_⟩ := Ownership.empty exposure.Slot
  obtain ⟨d,new₂,valid₂,empty₂,_⟩ := Ownership.empty Usize
  obtain ⟨t,new₃,valid₃,empty₃,_⟩ := Ownership.empty Unit
  obtain ⟨work,fresh,stack⟩ := Stack.fresh Job
  let f : Flow := ⟨l,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,
    b,t,d,t,work,m⟩
  let it : Cursor graph.Algorithm := ⟨⟨alloc.vec.Vec.deref g.bodies,0⟩,0#usize⟩
  have rest : Rest it.iter g.bodies.val := by simp [Rest,it]
  have bound : it.count.val + g.bodies.val.length ≤ Usize.max := by simp [it]
  obtain ⟨v,left,ps,app,first⟩ := first_slots (f := f) rest bound (by simp [f])
  have all : v.val = ps := by simpa [f] using app
  obtain ⟨z,w,right,qs,ws,bs,ts,second⟩ := next_slots
    (f := {f with sets := v}) rest bound (by simp only [all,first.1];omega) (by simp [f])
  refine ⟨{f with sets := z, places := w},?_,rfl,physicalLinks,size,
    ⟨ps,qs,by simp [bs,all],first,?_⟩,⟨rfl,valid₂,empty₂,valid₃,empty₃,valid₁,empty₁,valid₃,empty₃,stack⟩⟩
  · have same := Result.ok_injective (new₁.symm.trans new₂)
    subst d
    unfold f it at left right
    unfold f
    simp [exposure.Flow.new,created,new₁,new₃,fresh,core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default,left,right]
  simpa [ts,all,first.1,f,it] using second

theorem setup {g : graph.Graph} {s : scope.Scopes} {height}
    (layout : Layout g s) (rank : Ranked (physical g s) height) (m : budget.Meter)
    (room : 4 * g.bodies.val.length ≤ Usize.max) :
    ∃ f xs, exposure.Flow.new g s m = .ok f ∧ f.clock = m ∧
      f.levels.links.val = physical g s ∧ f.levels.links.val.length = g.bodies.val.length ∧
      Tree f.levels xs ∧ Planned g.bodies.val.length f ∧ Unused f := by
  obtain ⟨f,created,clock,physicalLinks,size,planned,unused⟩ := setup_slots layout m room
  rw [←physicalLinks] at rank
  obtain ⟨xs,ancestry⟩ := paths (l := f.levels) rank
  exact ⟨f,xs,created,clock,physicalLinks,size,ancestry,planned,unused⟩

end RustM4.Access
