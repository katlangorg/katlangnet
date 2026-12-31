import Proofs.M4.SourceScheduledChecksBodies

/-! The whole collection. It visits the bodies in the order of the levels
and then the held values of their assignments. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {paths : Access.Site} {F T : Access.Flow} {c n k : Nat}

private theorem Mapped.held_loop (h : Mapped p g s f map) (thin : Narrow g k)
    (space : (k + 2) * c + 1 ≤ Usize.max) {i j : graph.Instance}
    (site : i.val < p.bodies.val.length) (low : j.val < p.bodies.val.length)
    (xs : List graph.Node) :
    ∀ {it : core.slice.iter.Iter graph.Node} {F : Access.Flow} {n : Nat}, Rest it xs →
      (∀ x ∈ xs, Stored g x) → Grows g s paths c F n → n < Usize.max →
        exposure.collect.Flow.collect_loop0_loop0_loop0 it F g s.levels s.order s.earlier s.start
          s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed
          s.module_reads f map i j ⦃ t => After g s paths c F n t ⦄ := by
  induction xs with
  | nil =>
    intro it F n tail _ v _
    rw [exposure.collect.Flow.collect_loop0_loop0_loop0.eq_def,exhausted tail,bind_ok]
    exact returns rfl v.still
  | cons x xs ih =>
    intro it F n tail all v room
    obtain ⟨jt,get,rest⟩ := more tail
    rw [exposure.collect.Flow.collect_loop0_loop0_loop0.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    go h.expression_runs thin v room space site
      ((h.count ▸ low : j.val < g.bodies.val.length).trans_le v.slots)
      (all x List.mem_cons_self) as t good
    obtain ⟨z,run,last⟩ := finishes (ih rest (fun y hit => all y (List.mem_cons_of_mem x hit))
      good.flow room)
    exact returns run (good.then last)

private theorem Mapped.members_loop (h : Mapped p g s f map) (thin : Narrow g k)
    (space : (k + 2) * c + 1 ≤ Usize.max) {i : graph.Instance}
    (site : i.val < p.bodies.val.length) (xs : List graph.Member) :
    ∀ {it : core.slice.iter.Iter graph.Member} {F : Access.Flow} {n : Nat}, Rest it xs →
      (∀ x ∈ xs, x.val < p.members.val.length) → Grows g s paths c F n → n < Usize.max →
        exposure.collect.Flow.collect_loop0_loop0 it F g s.levels s.order s.earlier s.start
          s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed
          s.module_reads f map i ⦃ t => After g s paths c F n t ⦄ := by
  induction xs with
  | nil =>
    intro it F n tail _ v _
    rw [exposure.collect.Flow.collect_loop0_loop0.eq_def,exhausted tail,bind_ok]
    exact returns rfl v.still
  | cons x xs ih =>
    intro it F n tail all v room
    obtain ⟨jt,get,rest⟩ := more tail
    have again {T : Access.Flow} (a : After g s paths c F n T) :
        exposure.collect.Flow.collect_loop0_loop0 jt T g s.levels s.order s.earlier s.start
          s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed
          s.module_reads f map i ⦃ t => After g s paths c F n t ⦄ := by
      obtain ⟨z,run,last⟩ := finishes (ih rest
        (fun y hit => all y (List.mem_cons_of_mem x hit)) a.flow room)
      exact returns run (a.then last)
    rw [exposure.collect.Flow.collect_loop0_loop0.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    go h.property (all x List.mem_cons_self) as q ⟨body,_⟩
    go h.body body as a ⟨_,low⟩
    refine via (fun y : core.slice.iter.Iter graph.Member × Bool => y.1 = jt) ?_ ?_
    · cases a.assignment with
      | none => exact returns rfl rfl
      | some d =>
        refine via (fun _ => True) (by quick) fun b _ => ?_
        exact returns rfl rfl
    · rintro ⟨y,b⟩ same
      dsimp only at same
      subst same
      simp only [uncurry_apply_pair]
      split
      · obtain ⟨ys,row,_,stored⟩ := h.toView.row_read thin low.2.1
        go SourceScheduledChecks.bundle_runs low.2.1 as zs ⟨r,row',eq⟩
        cases Option.some.inj (row.symm.trans row')
        simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
        go h.held_loop thin space site body ys.val (it := ⟨zs,0⟩) (by simp [Rest,eq]) stored v room
          as t good
        exact again good
      · exact again v.still

private theorem Mapped.order_loop (h : Mapped p g s f map) (thin : Narrow g k)
    (space : (k + 2) * c + 1 ≤ Usize.max) (root : Option graph.Instance)
    (xs : List graph.Instance) :
    ∀ {it : core.slice.iter.Iter graph.Instance} {F : Access.Flow} {n : Nat}, Rest it xs →
      (∀ i ∈ xs, i.val < p.bodies.val.length) →
      (∀ i ∈ xs, ∀ a ys, g.bodies.val[i.val]? = some a → g.rows.val[a.opens.val]? = some ys →
        ∀ x ∈ ys.val, Aim p g map x) →
        Grows g s paths c F n → n + (7 * k + 5) * xs.length < Usize.max →
          exposure.collect.Flow.collect_loop0 it F g s.levels s.order s.earlier s.start
            s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed
            s.module_reads f map root
              ⦃ t => After g s paths c F (n + (7 * k + 5) * xs.length) t ⦄ := by
  induction xs with
  | nil =>
    intro it F n tail _ _ v _
    rw [exposure.collect.Flow.collect_loop0.eq_def,exhausted tail,bind_ok]
    exact returns rfl v.still
  | cons i xs ih =>
    intro it F n tail all aims v room
    obtain ⟨jt,get,rest⟩ := more tail
    have size : (7 * k + 5) * (i :: xs).length = (7 * k + 5) * xs.length + (7 * k + 5) := by
      rw [List.length_cons,Nat.mul_succ]
    rw [size] at room ⊢
    have site := all i List.mem_cons_self
    rw [exposure.collect.Flow.collect_loop0.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    go v.spend_runs as ⟨b,u⟩ ⟨plain,_⟩
    simp only [uncurry_apply_pair]
    cases b with
    | false => exact returns rfl (plain.weaken (Nat.le_add_right _ _))
    | true =>
      simp only [↓reduceIte]
      go h.body_runs thin space plain.flow (by omega) site (aims i List.mem_cons_self) root
        as t good
      go h.body site as a ⟨read,_⟩
      simp only [core.slice.Slice.iter,bind_ok]
      go h.members_loop thin space site a.properties.val
        (it := ⟨alloc.vec.Vec.deref a.properties,0⟩) (by simp [Rest])
        (h.declared a (List.mem_of_getElem? read)) good.flow (by omega) as y more
      have both := (plain.then good).then more
      obtain ⟨z,run,last⟩ := finishes (ih rest (fun y hit => all y (List.mem_cons_of_mem i hit))
        (fun y hit => aims y (List.mem_cons_of_mem i hit)) both.flow (by omega))
      exact returns run ((both.then last).weaken (by omega))

/-- The collection returns when its unpaid entries fit. -/
theorem Mapped.collect_runs (h : Mapped p g s f map) (thin : Narrow g k)
    (space : (k + 2) * c + 1 ≤ Usize.max) (v : Grows g s paths c F n)
    (room : n + (7 * k + 5) * s.order.val.length < Usize.max)
    (aims : ∀ i ∈ s.order.val, ∀ a ys, g.bodies.val[i.val]? = some a →
      g.rows.val[a.opens.val]? = some ys → ∀ x ∈ ys.val, Aim p g map x)
    (root : Option graph.Instance) :
    exposure.collect.Flow.collect F g s f map root
      ⦃ t => After g s paths c F (n + (7 * k + 5) * s.order.val.length) t ⦄ := by
  unfold exposure.collect.Flow.collect
  simp only [core.slice.Slice.iter,bind_ok]
  exact h.order_loop thin space root s.order.val (it := ⟨alloc.vec.Vec.deref s.order,0⟩)
    (by simp [Rest]) h.ground.listed aims v room

end RustM4.Configured.SourceScheduledChecks
