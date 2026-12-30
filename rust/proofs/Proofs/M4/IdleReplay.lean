import Proofs.M4.IdleUses
import Proofs.M4.IdlePartition
import Proofs.M4.IdleSettlement

/-! Replay consults the reserved empty head before it looks for
lifted signatures. Sealing the empty plan still requires the
complete occurrence traversal. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f v : «structure».Facts}
  {l : «structure».solve.Layers} {m : budget.Meter}

variable {a : signature.Selection}

theorem reserved (head : SourceImage.Reserved g) :
    ∃ r, signature.shapes.answer g 0#usize = .ok r ∧ r.requires = false := by
  obtain ⟨xs,get,full⟩ := head.signature
  have empty : xs.val = [] := by
    generalize xs.val = ys at full ⊢
    cases full
    rfl
  change g.patterns.val[0]? = some xs at get
  have len : Slice.len (alloc.vec.Vec.deref xs) = 0#usize :=
    UScalar.eq_of_val_eq (by simp [empty])
  simp [signature.shapes.answer,signature.shapes.requires,graph.Graph.items,
    fetch,get,len,empty,core.slice.Slice.is_empty]

theorem replay (head : SourceImage.Reserved g) (nil : a.answers = alloc.vec.Vec.new _)
    (s : scope.Scopes) (map : overlay.Map) (m : budget.Meter) :
    signature.replay.resolve g s map a m = .ok (false,g,a,m) := by
  obtain ⟨_,answer,_⟩ := reserved head
  simp only [signature.replay.resolve,answer,bind_ok,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,nil]
  rw [signature.replay.resolve_loop0,end_index (Option signature.Answer)]
  simp [←nil]

theorem close (empty : a.system.order = alloc.vec.Vec.new _) (g : graph.Graph) (s : scope.Scopes)
    (f : «structure».Facts) (map : overlay.Map) (m : budget.Meter) :
    signature.equations.Selection.close a g s f map m = .ok (a,m) := by
  have miss : a.system.order.val[0]? = none := by rw [empty];rfl
  rw [signature.equations.Selection.close,signature.equations.Selection.close_loop]
  simp [fetch,miss]

theorem sealed_pass (quiet : Unused a) (nil : a.answers = alloc.vec.Vec.new _)
    (g : graph.Graph) (s : scope.Scopes) (m : budget.Meter) :
    signature.seal.Selection.seal a g s m = .ok (a,m) := by
  have miss (i : Usize) : (alloc.vec.Vec.deref a.answers).val[i.val]? = none := by simp [nil]
  rw [signature.seal.Selection.seal]
  split
  · rfl
  dsimp only
  rw [signature.seal.Selection.seal_loop]
  simp only [fetch,miss,bind_ok]
  rw [seal_uses quiet,bind_ok]

theorem prepare_rewrite (head : SourceImage.Reserved g) (nil : a.answers = alloc.vec.Vec.new _)
    (quiet : Unused a) (empty : a.system.order = alloc.vec.Vec.new _) (order : s.order.val = [])
    (plain : f.spreads = false) (map : overlay.Map) (m : budget.Meter) :
    signature.prepare_rewrite g s f map a m = .ok (g,a,m) := by
  simp [signature.prepare_rewrite,replay head nil,close empty,sealed_pass quiet nil,
    signature.roles.markers.Selection.marked,no_fresh order,plain]

end RustM4.Configured.Idle
