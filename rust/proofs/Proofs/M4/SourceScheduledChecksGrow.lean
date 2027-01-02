import Proofs.M4.SourceScheduledChecksAllowance

/-! Reader edges of the exposure flow. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access
open SourceScheduledSettlement (returns finishes via push_runs pop_runs)

variable {g : graph.Graph} {s : scope.Scopes} {paths : Site} {f t u : Access.Flow} {c n k : Nat}

private theorem Grows.short (h : Grows g s paths c f n) (room : n < Usize.max) :
    ∃ k, Low f k ∧ k + due f.clock ≤ n ∧ k < Usize.max := by
  obtain ⟨k,low,fits⟩ := h.low
  exact ⟨k,low,fits,by omega⟩

/-- An edge adds one reader to one slot. -/
theorem Grows.edge_runs (h : Grows g s paths c f n) (room : n < Usize.max) {i j : Slot}
    (at_ : i.val < f.sets.val.length) (inside : j.val < f.sets.val.length) :
    exposure.Flow.edge f i j ⦃ t => After g s paths c f (n+1) t ∧
      t.sets.val.length = f.sets.val.length ∧ t.clock = f.clock ⦄ := by
  obtain ⟨k,low,fits,top⟩ := h.short room
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Port)
      f.sets.slice i = .ok (f.sets.val[i.val]?,f.sets.slice.set_opt i) := RustM3.update _ _
  unfold exposure.Flow.edge
  simp only [lift,bind_ok,alloc.vec.Vec.deref_mut,write,uncurry_apply_pair]
  obtain ⟨p,read⟩ : ∃ p, f.sets.val[i.val]? = some p := ⟨_,List.getElem?_eq_getElem at_⟩
  rw [read]
  have mem := List.mem_of_getElem? read
  obtain ⟨w,push,eq⟩ := RustM2.push p.readers j ((low.readers p mem).trans_lt top)
  simp only [push,bind_ok]
  have sets : (RustM3.write f.sets i {p with readers := w}).val =
      f.sets.val.set i.val {p with readers := w} := RustM3.write_val ..
  have length : (RustM3.write f.sets i {p with readers := w}).val.length =
      f.sets.val.length := by rw [sets,List.length_set]
  have stored : ∀ q ∈ (RustM3.write f.sets i {p with readers := w}).val,
      q ∈ f.sets.val ∨ q = {p with readers := w} := by
    intro q hit
    rw [sets] at hit
    exact List.mem_or_eq_of_mem_set hit
  have base : Flowing g s paths {f with sets := RustM3.write f.sets i {p with readers := w}} := by
    constructor
    · exact h.tree
    · exact h.links
    · exact h.places
    · dsimp only; rw [length]; exact h.slots
    · dsimp only; rw [length]; exact h.located
    · intro q hit
      rcases stored q hit with old | rfl
      · exact h.filters q old
      · exact h.filters p mem
    · intro q hit
      dsimp only
      rw [length]
      rcases stored q hit with old | rfl
      · exact h.readers q old
      · dsimp only
        rw [eq]
        intro x mem'
        rcases List.mem_append.mp mem' with old | last
        · exact h.readers p mem x old
        · cases List.mem_singleton.mp last
          exact inside
    · dsimp only; rw [length]; exact h.rows
    · exact h.keys
    · exact h.index
    · intro x q hit
      dsimp only at hit ⊢
      rw [sets] at hit
      by_cases here : i.val = x.val
      · cases (show i = x by scalar_tac)
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose] at hit
        cases Option.some.inj hit
        exact h.needs i p read
      · rw [List.getElem?_set_ne here] at hit
        exact h.needs x q hit
    · exact h.numbered
    · exact h.ticket
    · exact h.count
    · exact h.small
    · exact h.charged
    · dsimp only; rw [length]; exact h.work
  refine returns (x := {f with sets := RustM3.write f.sets i {p with readers := w}}) rfl
    ⟨⟨{base with
      shared := h.shared
      known := by dsimp only; rw [length]; exact h.known
      joint := h.joint
      low := ⟨k+1,⟨by dsimp only; rw [length]; exact low.sets.trans (Nat.le_succ k),?_,
        low.slots.trans (Nat.le_succ k),low.bundles.trans (Nat.le_succ k),
        low.joined.trans (Nat.le_succ k),low.accepted.trans (Nat.le_succ k)⟩,by dsimp only; omega⟩
      cap := h.cap},by dsimp only; rw [length],le_rfl,le_rfl⟩,length,rfl⟩
  intro q hit
  rcases stored q hit with old | rfl
  · exact (low.readers q old).trans (Nat.le_succ k)
  · dsimp only
    rw [eq,List.length_append,List.length_singleton]
    exact Nat.succ_le_succ (low.readers p mem)

end RustM4.Configured.SourceScheduledChecks
