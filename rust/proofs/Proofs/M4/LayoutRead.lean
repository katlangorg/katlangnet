import Proofs.M4.Physical
import Proofs.M4.RootNew

/-! The two tables read by the exposure builder must be complete.
This implication uses the actual call on the rewritten graph. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes}

theorem layout_read {l : exposure.levels.Levels}
    (made : exposure.levels.Levels.new g s = .ok l) : Layout g s := by
  let it : Cursor graph.Algorithm := ⟨⟨alloc.vec.Vec.deref g.bodies,0⟩,0#usize⟩
  have tail : Rest it.iter g.bodies.val := by simp [Rest,it]
  let jt : Iter graph.Property := ⟨alloc.vec.Vec.deref g.members,0⟩
  have rest : Rest jt g.members.val := by simp [Rest,jt]
  simp only [exposure.levels.Levels.new,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at made
  obtain ⟨v,read,tailCall⟩ := returned made
  obtain ⟨k,links,_⟩ := returned tailCall
  have length : g.bodies.val.length ≤ s.levels.val.length :=
    placements_complete (g := g) (s := s) (ls := alloc.vec.Vec.new _)
      tail (by simp [it]) (by simp [it]) (by simp [it]) (by simp [it]) read
  obtain ⟨ls,call,eq⟩ := placements (g := g) (s := s) (ls := alloc.vec.Vec.new _)
    tail (by simp [it]) (by simp [it]) (by simp [it]) length (by simp [it])
  have same : ls = v := Result.ok_injective (call.symm.trans read)
  have size : v.val.length = g.bodies.val.length := by
    simp [←same,eq,Nat.min_eq_left length]
  exact ⟨length,holders_complete rest size (v := k) links⟩

theorem layout_created {m : budget.Meter} {f : exposure.Flow}
    (made : exposure.Flow.new g s m = .ok f) : Layout g s := by
  unfold exposure.Flow.new at made
  obtain ⟨_,levels,_⟩ := returned made
  exact layout_read levels

end RustM4.Access
