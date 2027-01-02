import Proofs.M4.SourceScheduledChecksAllowance
import Proofs.M4.SourceExposureCharges

/-! Reader edges of the exposure flow. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access
open SourceScheduledSettlement (returns finishes via push_runs pop_runs)

variable {g : graph.Graph} {s : scope.Scopes} {paths : Site} {f t u : Access.Flow} {c n k : Nat}

private theorem Grows.short (h : Grows g s paths c f n) (room : n < Usize.max) :
    ∃ k, Low f k ∧ k + due f.clock ≤ n ∧ k < Usize.max := by
  obtain ⟨k,low,fits⟩ := h.low
  exact ⟨k,low,fits,by omega⟩

/-- A refused edge leaves every field except the clock untouched. A paid
edge appends exactly this reader to the original slot. -/
def EdgeResult (f : Access.Flow) (i j : Slot) (t : Access.Flow) : Prop :=
  ∃ paid, WorkCharge f.clock 1#usize paid t.clock ∧
    (paid = false → t = {f with clock := t.clock}) ∧
    (paid = true → ∃ (p : Port) (w : alloc.vec.Vec Slot), f.sets.val[i.val]? = some p ∧
      w.val = p.readers.val ++ [j] ∧
      t = {f with clock := t.clock, sets := RustM3.write f.sets i {p with readers := w}})

theorem EdgeResult.same {i j : Slot} (h : EdgeResult f i j t) (eq : t.clock = f.clock) :
    t = f := by
  obtain ⟨paid,charge,no,_⟩ := h
  have off : paid = false := by
    cases paid with
    | false => rfl
    | true =>
      obtain ⟨⟨_,_⟩,run,_,_,less,_⟩ := finishes (SourceScheduledChecks.spend_runs f.clock)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans charge.run))
      have drop := less rfl
      rw [eq] at drop
      exact (lt_irrefl _ drop).elim
  exact (no off).trans (by rw [eq])

/-- Every attempted edge pays one work unit or records a refusal. -/
theorem Grows.edge_runs (h : Grows g s paths c f n) (room : n < Usize.max) {i j : Slot}
    (at_ : i.val < f.sets.val.length) (inside : j.val < f.sets.val.length) :
    exposure.Flow.edge f i j ⦃ t => After g s paths c f (n+1) t ∧
      t.sets.val.length = f.sets.val.length ∧ EdgeResult f i j t ⦄ := by
  unfold exposure.Flow.edge
  obtain ⟨⟨paid,m⟩,run,bill⟩ := finishes (work_charge f.clock 1#usize)
  have step := h.later bill.later
  rw [run,bind_ok]
  cases paid
  · exact returns rfl ⟨step.weaken (Nat.le_succ n),rfl,false,bill,fun _ => rfl,by simp⟩
  have active : Grows g s paths c {f with clock := m} n := step.flow
  obtain ⟨k,low,fits,top⟩ := active.short room
  change k + due m ≤ n at fits
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Port)
      f.sets.slice i = .ok (f.sets.val[i.val]?,f.sets.slice.set_opt i) := RustM3.update _ _
  simp only [↓reduceIte,lift,bind_ok,alloc.vec.Vec.deref_mut,write,uncurry_apply_pair]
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
  have base : Flowing g s paths {f with clock := m, sets := RustM3.write f.sets i {p with readers := w}} := by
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
    · exact active.charged
    · dsimp only; rw [length]; exact h.work
  refine returns (x := {f with clock := m, sets := RustM3.write f.sets i {p with readers := w}}) rfl ?_
  refine ⟨⟨{base with
      shared := h.shared
      known := by dsimp only; rw [length]; exact h.known
      joint := h.joint
      low := ⟨k+1,⟨by dsimp only; rw [length]; exact low.sets.trans (Nat.le_succ k),?_,
        low.slots.trans (Nat.le_succ k),low.bundles.trans (Nat.le_succ k),
        low.joined.trans (Nat.le_succ k),low.accepted.trans (Nat.le_succ k)⟩,by dsimp only; omega⟩
      cap := active.cap},by dsimp only; rw [length],step.spent,step.seen⟩,length,
      true,bill,by simp,fun _ => ⟨p,w,read,eq,rfl⟩⟩
  intro q hit
  rcases stored q hit with old | rfl
  · exact (low.readers q old).trans (Nat.le_succ k)
  · dsimp only
    rw [eq,List.length_append,List.length_singleton]
    exact Nat.succ_le_succ (low.readers p mem)

end RustM4.Configured.SourceScheduledChecks
