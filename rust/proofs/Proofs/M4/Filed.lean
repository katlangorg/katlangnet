import Proofs.M4.Originate

/-! Initial queue recorded during collection. Bookkeeping refers to
the stored need lists and keys, independently of the evolving reader
edges. Only the final graph has to give those edges a valid route. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel Ownership

structure Shape (f : Flow) (paths : Site) : Prop where
  ancestry : Tree f.levels paths
  captured : ∀ i ∈ f.row_slots.val, i.val < f.sets.val.length
  filters : ∀ i : Slot, ∀ p, f.sets.val[i.val]? = some p → ValidFilter f.levels p.filter
  readers : ∀ i j, Reads (graphAt f paths) i j → j.val < f.sets.val.length

structure Filed (f : Flow) (xs : List Job) : Prop where
  keys : Aligned f.distinct
  index : Aligned f.accepted
  counts : ∀ i : Slot, ∀ p, f.sets.val[i.val]? = some p →
    p.needs.val.Nodup ∧ p.needs.val.length ≤ f.accepted.entries.val.length
  stored : ∀ i n k, Known f.distinct n k →
    (Entry f.accepted i k () ↔ Holds f.sets.val i n)
  known : ∀ i n, Holds f.sets.val i n → ∃ k, Known f.distinct n k
  distinct : ∀ a b k, Known f.distinct a k → Known f.distinct b k → a = b
  fit : 2 * f.accepted.entries.val.length ≤ f.clock.storage.val
  storage : 2 * f.accepted.entries.val.length ≤ f.clock.max_storage.val
  stack : Stack f.work xs
  length : 2 * xs.length ≤ f.clock.storage.val
  queued : ∀ i n, (i,n) ∈ xs ↔ Holds f.sets.val i n
  numbered : ∀ n k, Known f.distinct n k → k.val < f.distinct.entries.val.length
  ticket : ∀ i k, Entry f.accepted i k () → k.val < f.distinct.entries.val.length
  count : f.distinct.entries.val.length ≤ f.accepted.entries.val.length

variable {f g : Flow} {xs : List Job} {paths : Site}

theorem Collecting.filed (h : Collecting f paths xs) : Filed f xs :=
  ⟨h.progress.keys,h.progress.index,h.progress.counts,h.progress.stored,
    h.route.keysOf,h.route.distinct,h.progress.fit,h.progress.storage,
    h.progress.stack,h.progress.length,fun i n => ⟨h.progress.tasks i n,h.waiting i n⟩,
    h.numbered,h.ticket,h.count⟩

theorem Filed.collecting (h : Filed f xs) (valid : Shape f paths) : Collecting f paths xs :=
  ⟨⟨⟨valid.ancestry,valid.captured,valid.filters,valid.readers,h.known,h.distinct⟩,
    ⟨⟨rfl,rfl,rfl,h.keys,h.index,fun _ q r => ⟨q,r,rfl,rfl⟩,h.counts,h.stored,
      fun _ _ held => .seed held,h.fit,h.storage⟩,
      h.stack,h.length,fun i n => (h.queued i n).mp⟩,fun i n => (h.queued i n).mpr,
    h.numbered,h.ticket⟩,h.count⟩

theorem Filed.frontier (h : Filed f xs) (valid : Shape f paths) :
    Routed (graphAt f paths) ∧ Frontier (graphAt f paths) f xs :=
  ⟨(h.collecting valid).route,(h.collecting valid).toNumbered.frontier⟩

/-- A new port is empty. Existing ports can acquire more readers.
Neither operation adds a ticket. -/
theorem Filed.change (h : Filed f xs)
    (codes : g.distinct = f.distinct) (seen : g.accepted = f.accepted)
    (queue : g.work = f.work) (used : g.clock.storage = f.clock.storage)
    (limit : g.clock.max_storage = f.clock.max_storage)
    (atPort : ∀ i : Slot, ∀ p, g.sets.val[i.val]? = some p →
      p.needs.val = [] ∨ ∃ q, f.sets.val[i.val]? = some q ∧ q.needs = p.needs)
    (previous : ∀ i : Slot, ∀ q, f.sets.val[i.val]? = some q →
      ∃ p, g.sets.val[i.val]? = some p ∧ p.needs = q.needs) :
    Filed g xs := by
  have held (i : Slot) (n : Need) : Holds g.sets.val i n ↔ Holds f.sets.val i n := by
    constructor
    · rintro ⟨p,get,mem⟩
      rcases atPort i p get with empty|⟨q,read,e⟩
      · simp [empty] at mem
      exact ⟨q,read,by rw [e];exact mem⟩
    · rintro ⟨q,read,mem⟩
      obtain ⟨p,get,e⟩ := previous i q read
      exact ⟨p,get,by rw [e];exact mem⟩
  refine ⟨codes.symm ▸ h.keys,seen.symm ▸ h.index,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i p get
    rw [seen]
    rcases atPort i p get with empty|⟨q,read,e⟩
    · simp [empty]
    rw [← e]
    exact h.counts i q read
  · simp only [codes,seen,held]; exact h.stored
  · simp only [codes,held]; exact h.known
  · rw [codes]; exact h.distinct
  · rw [seen,used]; exact h.fit
  · rw [seen,limit]; exact h.storage
  · rw [queue]; exact h.stack
  · rw [used]; exact h.length
  · simp only [held]; exact h.queued
  · rw [codes]; exact h.numbered
  · rw [codes,seen]; exact h.ticket
  · rw [codes,seen]; exact h.count

end RustM4.Access
