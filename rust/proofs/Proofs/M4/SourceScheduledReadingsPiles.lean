import Proofs.M4.SourceScheduledReadingsKeys

/-! Stacks with a fixed capacity, and the receiver chain of one
expression. A chain that ends meets every expression at most once. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks

variable {α : Type} {P Q : α → Prop} {m c k l : Nat} {x : walk.Pending α} {g : graph.Graph}
  {n : graph.Node}

/-- Exactly `c` values wait, and no more than `m` ever did. -/
structure Pile (P : α → Prop) (m c : Nat) (x : walk.Pending α) : Prop where
  here : x.cursor.val = c
  fits : c ≤ x.slots.val.length
  size : x.slots.val.length ≤ m
  all : ∀ y ∈ x.slots.val, P y

theorem Pile.map (h : Pile P m c x) (imp : ∀ y, P y → Q y) : Pile Q m c x :=
  ⟨h.here,h.fits,h.size,fun y hit => imp y (h.all y hit)⟩

theorem Pile.low (h : Pile P m c x) : c ≤ m := h.fits.trans h.size

theorem Pile.wide (h : Pile P m c x) (le : m ≤ k) : Pile P k c x :=
  ⟨h.here,h.fits,h.size.trans le,h.all⟩

theorem pile_new (P : α → Prop) (m : Nat) : walk.Pending.new α ⦃ x => Pile P m 0 x ⦄ :=
  returns rfl ⟨rfl,by simp,by simp,by simp⟩

theorem Pile.push_runs (h : Pile P m c x) {y : α} (ok : P y) (fit : c < m) (room : m ≤ Usize.max) :
    walk.Pending.push x y ⦃ z => Pile P m (c+1) z ⦄ := by
  obtain ⟨here,fits,size,all⟩ := h
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α)
      x.slots.slice x.cursor = .ok (x.slots.val[x.cursor.val]?,x.slots.slice.set_opt x.cursor) :=
    RustM3.update _ _
  have next : (core.num.Usize.saturating_add x.cursor 1#usize).val = c + 1 := by
    rw [RustM3.add_val _ _ (by have : (1#usize : Usize).val = 1 := rfl; omega),here]
    rfl
  rcases Nat.lt_or_ge x.cursor.val x.slots.val.length with low | high
  · refine returns
      (x := ⟨RustM3.write x.slots x.cursor y,core.num.Usize.saturating_add x.cursor 1#usize⟩)
      ?_ ⟨next,?_,?_,?_⟩
    · simp [walk.Pending.push,lift,alloc.vec.Vec.deref_mut,write,List.getElem?_eq_getElem low]
      rfl
    · simp only [RustM3.write_val,List.length_set]
      omega
    · simp only [RustM3.write_val,List.length_set]
      omega
    · intro z hit
      simp only [RustM3.write_val] at hit
      rcases List.mem_or_eq_of_mem_set hit with old | rfl
      · exact all z old
      · exact ok
  · obtain ⟨v,push,eq⟩ := RustM2.push x.slots y (by omega)
    have same := RustM3.Slots.untouched x.slots x.cursor
    refine returns (x := ⟨v,core.num.Usize.saturating_add x.cursor 1#usize⟩) ?_ ⟨next,?_,?_,?_⟩
    · simp [walk.Pending.push,lift,alloc.vec.Vec.deref_mut,write,List.getElem?_eq_none high]
      rw [same,push,bind_ok]
    · simp only [eq,List.length_append,List.length_singleton]
      omega
    · simp only [eq,List.length_append,List.length_singleton]
      omega
    · intro z hit
      simp only [eq,List.mem_append,List.mem_singleton] at hit
      rcases hit with old | rfl
      · exact all z old
      · exact ok

theorem Pile.pop_runs (h : Pile P m c x) :
    walk.Pending.pop x ⦃ o z => (o = none → c = 0) ∧
      ∀ y, o = some y → P y ∧ ∃ d, c = d + 1 ∧ Pile P m d z ⦄ := by
  obtain ⟨here,fits,size,all⟩ := h
  unfold walk.Pending.pop
  split
  · next zero => exact returns rfl ⟨fun _ => by rw [← here,zero]; rfl,by simp⟩
  · next more =>
    simp only [lift,bind_ok,fetch,deref_val]
    have positive : x.cursor.val ≠ 0 := fun zero => more (by scalar_tac)
    have less : (core.num.Usize.saturating_sub x.cursor 1#usize).val = x.cursor.val - 1 := by
      rw [RustM3.sub_val]
      rfl
    refine returns rfl ⟨fun none => ?_,fun y hit =>
      ⟨all y (List.mem_of_getElem? hit),c-1,by omega,?_,?_,size,all⟩⟩
    · have := List.getElem?_eq_none_iff.mp none
      omega
    · exact less.trans (by rw [here])
    · change c - 1 ≤ x.slots.val.length
      omega

/-- The exact number of plain receivers below an expression. -/
inductive Drop (g : graph.Graph) : Nat → graph.Node → Prop
  | stop {n : graph.Node} {e : graph.Expression} (read : g.nodes.val[n.val]? = some e)
      (last : ∀ m q z f, e.term ≠ .Dot m q z none f) : Drop g 0 n
  | step {k : Nat} {n m : graph.Node} {e : graph.Expression} {q z f}
      (read : g.nodes.val[n.val]? = some e) (dot : e.term = .Dot m q z none f)
      (rest : Drop g k m) : Drop g (k+1) n

theorem Drop.low (h : Drop g k n) : n.val < g.nodes.val.length := by
  cases h with
  | stop read _ => exact (List.getElem?_eq_some_iff.mp read).choose
  | step read _ _ => exact (List.getElem?_eq_some_iff.mp read).choose

private theorem Drop.same (h : Drop g k n) : ∀ {l}, Drop g l n → k = l := by
  induction h with
  | stop read last =>
    intro l other
    cases other with
    | stop _ _ => rfl
    | step again dot _ =>
      cases Option.some.inj (read.symm.trans again)
      exact (last _ _ _ _ dot).elim
  | step read dot _ ih =>
    intro l other
    cases other with
    | stop again last =>
      cases Option.some.inj (read.symm.trans again)
      exact (last _ _ _ _ dot).elim
    | step again dot' rest =>
      cases Option.some.inj (read.symm.trans again)
      cases dot.symm.trans dot'
      rw [ih rest]

private theorem Drop.under (h : Drop g k n) : ∀ l ≤ k, ∃ m, Drop g l m := by
  induction h with
  | stop read last =>
    intro l le
    cases Nat.le_zero.mp le
    exact ⟨_,.stop read last⟩
  | @step k _ _ _ _ _ _ read dot rest ih =>
    intro l le
    rcases Nat.lt_or_ge k l with high | low
    · cases Nat.le_antisymm le high
      exact ⟨_,.step read dot rest⟩
    · exact ih l low

theorem Drop.short (h : Drop g k n) : k < g.nodes.val.length := by
  classical
  let at_ : Nat → Nat := fun l => if ok : ∃ m, Drop g l m then (Classical.choose ok).val else 0
  have known : ∀ l ≤ k, ∃ m, Drop g l m ∧ at_ l = m.val := by
    intro l le
    have ok := h.under l le
    exact ⟨Classical.choose ok,Classical.choose_spec ok,dite_eq_left ok⟩
  have all : ∀ l ∈ Finset.range (k+1), at_ l ∈ Finset.range g.nodes.val.length := by
    intro l hit
    obtain ⟨m,ok,eq⟩ := known l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hit))
    rw [eq]
    exact Finset.mem_range.mpr ok.low
  have apart : Set.InjOn at_ (Finset.range (k+1) : Set Nat) := by
    intro i hi j hj same
    obtain ⟨m,ok,eq⟩ := known i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    obtain ⟨n,ok',eq'⟩ := known j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have one : m = n := UScalar.eq_of_val_eq (eq.symm.trans (same.trans eq'))
    exact ok.same (one ▸ ok')
  have count := Finset.card_le_card_of_injOn _ all apart
  rw [Finset.card_range,Finset.card_range] at count
  exact count

theorem drops (h : Finite g n) : ∃ k, Drop g k n := by
  induction h with
  | @intro n e read next ih =>
    by_cases dot : ∃ m q z f, e.term = .Dot m q z none f
    · obtain ⟨m,q,z,f,eq⟩ := dot
      obtain ⟨k,ok⟩ := ih m q z f eq
      exact ⟨k+1,.step read eq ok⟩
    · exact ⟨0,.stop read fun m q z f eq => dot ⟨m,q,z,f,eq⟩⟩

end RustM4.Configured.SourceScheduledReadings
