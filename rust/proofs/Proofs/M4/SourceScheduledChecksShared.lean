import Proofs.M4.SourceScheduledChecksTrail

/-! Bundles and expressions. A traversal keeps its tasks on a stack. Each
paid task adds its written parts, which are no more than the longest list
and two operands. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {paths : Access.Site} {F T : Access.Flow} {c n k : Nat} {Q : graph.Node → Prop}

/-- A task of a traversal: an expression and the slot that reads it. -/
def Queued (Q : graph.Node → Prop) (F : Access.Flow) (x : graph.Node × exposure.Slot) : Prop :=
  Q x.1 ∧ x.2.val < F.sets.val.length

theorem moved {α : Type} {P R : α → Prop} {m : Nat} {x : walk.Pending α}
    (h : SourceScheduledSettlement.Stack P m x) (imp : ∀ y, P y → R y) :
    SourceScheduledSettlement.Stack R m x := ⟨h.fits,h.size,fun y hit => imp y (h.all y hit)⟩

theorem carried {m : Nat} {x : walk.Pending (graph.Node × exposure.Slot)}
    (h : SourceScheduledSettlement.Stack (Queued Q F) m x)
    (le : F.sets.val.length ≤ T.sets.val.length) :
    SourceScheduledSettlement.Stack (Queued Q T) m x :=
  moved h fun _ ok => ⟨ok.1,ok.2.trans_le le⟩

private def blankSlot (o : exposure.Filter) : exposure.Set :=
  ⟨o,alloc.vec.Vec.new exposure.Need,alloc.vec.Vec.new exposure.Slot⟩

/-- A new slot is empty and has no reader. -/
theorem Grows.slot_runs (h : Grows g s paths c F n) (room : n < Usize.max) {o : exposure.Filter}
    (ok : Access.ValidFilter F.levels o) :
    exposure.Flow.slot F o ⦃ i t => After g s paths c F (n+1) t ∧ i.val = F.sets.val.length ∧
      t.sets.val.length = F.sets.val.length + 1 ⦄ := by
  obtain ⟨k,small,fits⟩ := h.low
  obtain ⟨w,push,eq⟩ := RustM2.push F.sets (blankSlot o) (by have := small.sets; omega)
  have length : w.val.length = F.sets.val.length + 1 := by simp [eq]
  have more : F.sets.val.length ≤ w.val.length := by omega
  have parts : ∀ q ∈ w.val, q ∈ F.sets.val ∨ q = blankSlot o := by
    intro q hit
    rw [eq] at hit
    simpa using hit
  have base : Flowing g s paths {F with sets := w} := by
    constructor
    · exact h.tree
    · exact h.links
    · exact h.places
    · exact h.slots.trans more
    · exact fun q hit => ⟨(h.located q hit).1.trans_le more,(h.located q hit).2.1.trans_le more,
        (h.located q hit).2.2.trans_le more⟩
    · intro q hit
      rcases parts q hit with old | rfl
      · exact h.filters q old
      · exact ok
    · intro q hit
      rcases parts q hit with old | rfl
      · exact fun j mem => (h.readers q old j mem).trans_le more
      · simp [blankSlot]
    · exact fun j hit => (h.rows j hit).trans_le more
    · exact h.keys
    · exact h.index
    · intro i q hit
      dsimp only at hit ⊢
      rw [eq] at hit
      by_cases old : i.val < F.sets.val.length
      · rw [List.getElem?_append_left old] at hit
        exact h.needs i q hit
      · rcases List.mem_append.mp (List.mem_of_getElem? hit) with one | one
        · rw [List.getElem?_append_right (by omega)] at hit
          have last := List.mem_of_getElem? hit
          cases List.mem_singleton.mp last
          simp [blankSlot]
        · cases List.mem_singleton.mp one
          simp [blankSlot]
    · exact h.numbered
    · exact h.ticket
    · exact h.count
    · exact h.small
    · exact h.charged
    · exact moved h.work fun _ low => low.trans_le more
  refine returns (x := (alloc.vec.Vec.len F.sets,{F with sets := w}))
    (by unfold blankSlot at push; simp [exposure.Flow.slot,push])
    ⟨⟨{base with
      shared := h.shared
      known := fun i j v hit => (h.known i j v hit).trans_le more
      joint := h.joint
      low := ⟨k+1,⟨by dsimp only; have := small.sets; omega,?_,
        small.slots.trans (Nat.le_succ k),small.bundles.trans (Nat.le_succ k),
        small.joined.trans (Nat.le_succ k),small.accepted.trans (Nat.le_succ k)⟩,by dsimp only; omega⟩
      cap := h.cap},more,le_rfl,le_rfl⟩,by simp,length⟩
  intro q hit
  rcases parts q hit with old | rfl
  · exact (small.readers q old).trans (Nat.le_succ k)
  · simp [blankSlot]

private theorem Grows.bundled (h : Grows g s paths c F n) (room : n < Usize.max) (i j : Usize)
    {x : exposure.Slot} (low : x.val < F.sets.val.length) :
    scope.Index.insert F.bundles i j x ⦃ _ u => After g s paths c F (n+1)
      {F with bundles := u} ⦄ := by
  obtain ⟨k,small,fits⟩ := h.low
  obtain ⟨fresh,u,run,ok,_,rest⟩ := Ownership.insert h.shared i j x
    (by have := small.bundles; omega)
  refine returns run ⟨{h with
    shared := ok
    known := ?_
    low := ⟨k+1,⟨small.sets.trans (Nat.le_succ k),
      fun q hit => (small.readers q hit).trans (Nat.le_succ k),small.slots.trans (Nat.le_succ k),?_,
      small.joined.trans (Nat.le_succ k),small.accepted.trans (Nat.le_succ k)⟩,
      by dsimp only; omega⟩},le_rfl,le_rfl,le_rfl⟩
  · intro a b v hit
    cases fresh with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte] at rest
      subst rest
      exact h.known a b v hit
    | true =>
      simp only [↓reduceIte] at rest
      rcases (rest.2 ..).mp hit with old | ⟨_,_,rfl⟩
      · exact h.known a b v old
      · exact low
  · dsimp only
    have := small.bundles
    cases fresh with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte] at rest
      subst rest
      omega
    | true =>
      simp only [↓reduceIte] at rest
      rw [rest.1,List.length_append,List.length_singleton]
      omega

private theorem Grows.join (h : Grows g s paths c F n) (room : n < Usize.max) (i j : Usize) :
    scope.Index.insert F.joined i j () ⦃ _ u => After g s paths c F (n+1)
      {F with joined := u} ⦄ := by
  obtain ⟨k,small,fits⟩ := h.low
  obtain ⟨fresh,u,run,ok,_,rest⟩ := Ownership.insert h.joint i j ()
    (by have := small.joined; omega)
  refine returns run ⟨{h with
    joint := ok
    low := ⟨k+1,⟨small.sets.trans (Nat.le_succ k),
      fun q hit => (small.readers q hit).trans (Nat.le_succ k),small.slots.trans (Nat.le_succ k),
      small.bundles.trans (Nat.le_succ k),?_,small.accepted.trans (Nat.le_succ k)⟩,
      by dsimp only; omega⟩},le_rfl,le_rfl,le_rfl⟩
  dsimp only
  have := small.joined
  cases fresh with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at rest
    subst rest
    omega
  | true =>
    simp only [↓reduceIte] at rest
    rw [rest.1,List.length_append,List.length_singleton]
    omega

private theorem items_pushed {P : graph.Node × exposure.Slot → Prop} (j : exposure.Slot)
    (xs : List graph.Node) : ∀ {it : core.slice.iter.Iter graph.Node}
      {w : walk.Pending (graph.Node × exposure.Slot)} {m : Nat}, Rest it xs →
      SourceScheduledSettlement.Stack P m w → m + xs.length ≤ Usize.max → (∀ x ∈ xs, P (x,j)) →
        exposure.collect.Flow.bundle_loop it w j ⦃ z =>
          SourceScheduledSettlement.Stack P (m+xs.length) z ⦄ := by
  induction xs with
  | nil =>
    intro it w m tail stack _ _
    rw [exposure.collect.Flow.bundle_loop.eq_def,exhausted tail,bind_ok]
    exact returns rfl stack
  | cons x xs ih =>
    intro it w m tail stack room all
    obtain ⟨jt,get,rest⟩ := more tail
    simp only [List.length_cons] at room ⊢
    rw [exposure.collect.Flow.bundle_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    go push_runs stack (by omega) (all x List.mem_cons_self) as z next
    obtain ⟨y,run,last⟩ := finishes (ih rest next (by omega)
      fun y hit => all y (List.mem_cons_of_mem x hit))
    exact returns run (last.weaken (by omega))

/-- A bundle is expanded once per site. Later readers join its slot. -/
theorem Mapped.bundle_runs (h : Mapped p g s f map) (v : Grows g s paths c F n)
    (room : n + 3 < Usize.max) {i : graph.Instance} (site : i.val < p.bodies.val.length)
    {j : exposure.Slot} (inside : j.val < F.sets.val.length) {r : graph.Rows}
    {xs : alloc.vec.Vec graph.Node} (read : g.rows.val[r.val]? = some xs)
    (items : ∀ x ∈ xs.val, Q x) {w : walk.Pending (graph.Node × exposure.Slot)} {m : Nat}
    (stack : SourceScheduledSettlement.Stack (Queued Q F) m w) (long : xs.val.length ≤ k)
    (space : m + k ≤ Usize.max) :
    exposure.collect.Flow.bundle F g i j r w ⦃ t z => After g s paths c F (n+3) t ∧
      SourceScheduledSettlement.Stack (Queued Q t) (m+k) z ⦄ := by
  have wide := h.wide
  have take : graph.Graph.bundle_items g r = .ok (alloc.vec.Vec.deref xs) := by
    simp [graph.Graph.bundle_items,fetch,deref_val,read]
  unfold exposure.collect.Flow.bundle
  simp only [take,bind_ok,core.slice.Slice.is_empty]
  split
  · exact returns rfl ⟨(v.weaken (Nat.le_add_right n 3)).still,stack.weaken (Nat.le_add_right m k)⟩
  go index_runs v.shared i r as o hit
  cases o with
  | some known =>
    dsimp only
    go v.join (by omega) known j as ⟨b,u⟩ good
    simp only [uncurry_apply_pair]
    split
    · go good.flow.edge_runs (by omega) (i := known) (j := j) (v.known _ _ _ (hit known rfl)) inside
        as t ⟨next,_⟩
      exact returns rfl ⟨(good.then next).weaken (by omega),
        (carried stack next.size).weaken (Nat.le_add_right m k)⟩
    · exact returns rfl ⟨good.weaken (by omega),stack.weaken (Nat.le_add_right m k)⟩
  | none =>
    dsimp only
    go v.slot_runs (by omega) (o := .At i) (by
      change i.val < F.levels.links.val.length
      rw [v.links,wide,h.count]
      exact site) as ⟨x,t⟩ ⟨one,at_,size⟩
    simp only [uncurry_apply_pair]
    have here : x.val < t.sets.val.length := by omega
    go one.flow.bundled (by omega) i r (x := x) here as ⟨b,u⟩ two
    simp only [uncurry_apply_pair]
    go two.flow.edge_runs (by omega) (i := x) (j := j) here (inside.trans_le one.size)
      as z ⟨three,same,_⟩
    have all := (one.then two).then three
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
      bind_ok]
    go items_pushed (P := Queued Q z) x xs.val (it := ⟨alloc.vec.Vec.deref xs,0⟩)
      (by simp [Rest]) (carried stack all.size) (by omega)
      (fun y hit => ⟨items y hit,by rw [same]; exact here⟩) as y last
    exact returns rfl ⟨all.weaken (by omega),last.weaken (by omega)⟩

end RustM4.Configured.SourceScheduledChecks
