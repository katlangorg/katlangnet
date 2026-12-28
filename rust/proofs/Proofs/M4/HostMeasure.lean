import Relations.M4.HostCost
import Proofs.M4.Weights

/-! The default meter counts registered objects and edges with saturating
machine arithmetic. Each vector contributes its length exactly once. -/

namespace RustM4.HostRules.Cost

open Aeneas.Std katlang_kernel RustM2 Structural

private theorem total {α : Type} (f : Iter (alloc.vec.Vec α) → Usize → Result Usize)
    (nil : ∀ it a, Rest it [] → f it a = .ok a)
    (step : ∀ it j v a, core.slice.iter.IteratorSliceIter.next it = .ok (some v,j) →
      f it a = f j (core.num.Usize.saturating_add a (alloc.vec.Vec.len v)))
    (xs : alloc.vec.Vec (alloc.vec.Vec α)) (a : Usize) :
    ∃ b, f ⟨alloc.vec.Vec.deref xs,0⟩ a = .ok b ∧
      b.val = min Usize.max (a.val + (xs.val.map fun v => v.val.length).sum) := by
  have loop {ys : List (alloc.vec.Vec α)} {it : Iter (alloc.vec.Vec α)} (rest : Rest it ys)
      (n : Usize) : ∃ b, f it n = .ok b ∧
        b.val = min Usize.max (n.val + (ys.map fun v => v.val.length).sum) := by
    induction ys generalizing it n with
    | nil =>
      have bound : n.val ≤ Usize.max := by
        simp only [Usize.max,Usize.numBits]
        exact Nat.le_sub_one_of_lt n.hBounds
      exact ⟨n,nil it n rest,by simp [Nat.min_eq_right bound]⟩
    | cons v vs ih =>
      obtain ⟨j,get,tail⟩ := RustM2.more rest
      rw [step _ _ _ _ get]
      obtain ⟨b,run,eq⟩ := ih tail (core.num.Usize.saturating_add n (alloc.vec.Vec.len v))
      refine ⟨b,run,?_⟩
      simp only [eq,saturated,List.map_cons,List.sum_cons]
      simp only [alloc.vec.Vec.len_val,alloc.vec.Vec.length]
      omega
  exact loop (by simp [Rest]) a

theorem measure (g : graph.Graph) :
    ∃ s, budget.Size.of g = .ok s ∧ s.nodes.val = min Usize.max (nodeUnits g) ∧
      s.edges.val = min Usize.max (linkUnits g) := by
  let a := core.num.Usize.saturating_add (alloc.vec.Vec.len g.members) (alloc.vec.Vec.len g.nodes)
  obtain ⟨b,run0,eq0⟩ := total budget.Size.of_loop0
    (by intro it n rest;rw [budget.Size.of_loop0,exhausted rest,bind_ok];rfl)
    (by intro it j v n next;rw [budget.Size.of_loop0,next,bind_ok];simp only [uncurry_apply_pair,lift,bind_ok]) g.rows a
  obtain ⟨c,run1,eq1⟩ := total budget.Size.of_loop1
    (by intro it n rest;rw [budget.Size.of_loop1,exhausted rest,bind_ok];rfl)
    (by intro it j v n next;rw [budget.Size.of_loop1,next,bind_ok];simp only [uncurry_apply_pair,lift,bind_ok]) g.patterns b
  obtain ⟨d,run2,eq2⟩ := total budget.Size.of_loop2
    (by intro it n rest;rw [budget.Size.of_loop2,exhausted rest,bind_ok];rfl)
    (by intro it j v n next;rw [budget.Size.of_loop2,next,bind_ok];simp only [uncurry_apply_pair,lift,bind_ok]) g.links c
  rw [budget.Size.of]
  simp only [lift,bind_ok,core.slice.Slice.iter]
  rw [run0,bind_ok,run1,bind_ok,run2,bind_ok]
  refine ⟨_,rfl,?_,?_⟩
  · simp [saturated,nodeUnits]
    omega
  · simp [a,saturated] at eq0
    change d.val = min Usize.max (linkUnits g)
    unfold linkUnits
    omega

theorem scaled (x y : Usize) :
    ∃ a, budget.scale x y = .ok a ∧ a.val = min Usize.max (x.val * y.val) := by
  have range := Usize.checked_mul_bv_spec x y
  cases h : Usize.checked_mul x y with
  | none =>
    rw [h] at range
    refine ⟨core.num.Usize.MAX,by simp [budget.scale,lift,h],?_⟩
    rw [Nat.min_eq_left (Nat.le_of_lt range)]
    simp [core.num.Usize.MAX]
  | some z =>
    rw [h] at range
    exact ⟨z,by simp [budget.scale,lift,h],by rw [Nat.min_eq_right range.1,range.2.1]⟩

end RustM4.HostRules.Cost
