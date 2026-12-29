import Proofs.M4.NoticeRecord
import Proofs.M4.Index

/-! The shared-range index and the row's seen set represent different
sets. A repeated local name never decrements the count twice. -/

namespace RustM4.Reporting.Forward

open Aeneas.Std katlang_kernel

abbrev Names := List graph.Name
abbrev Registry := scope.Index Unit

structure Tracks (t : Registry) (p : graph.Name → Prop) : Prop where
  ok : Ownership.Aligned t
  keys : ∀ k, Ownership.Entry t k 0#usize () ↔ p k

variable {t u : Registry} {p q : graph.Name → Prop} {k : graph.Name} {fresh : Bool}

theorem Tracks.change (h : Tracks t p) (iff : ∀ k, p k ↔ q k) : Tracks t q :=
  ⟨h.ok,fun n => (h.keys n).trans (iff n)⟩

theorem Tracks.empty (call : scope.Index.new Unit = .ok t) : Tracks t (fun _ => False) ∧
    t.entries.val.length = 0 := by
  obtain ⟨_,start,ok,nothing,look⟩ := Ownership.empty Unit
  cases Result.ok_injective (start.symm.trans call)
  exact ⟨⟨ok,fun n => (look n 0#usize ()).symm.trans (by simp)⟩,by simp [nothing]⟩

theorem Tracks.get (h : Tracks t p) (k) [Decidable (p k)] :
    scope.Index.get t k 0#usize = .ok (if p k then some () else none) := by
  obtain ⟨r,call,eq⟩ := Ownership.indexed h.ok k 0#usize
  rw [call]
  have iff := (eq ()).trans (h.keys k)
  split
  next present => rw [iff.mpr present]
  next absent => cases r <;> simp_all

theorem Tracks.store (h : Tracks t p) (room : t.entries.val.length < Usize.max)
    (call : scope.Index.insert t k 0#usize () = .ok (fresh,u)) :
    Tracks u (fun n => p n ∨ n = k) ∧ (fresh = true ↔ ¬ p k) ∧
      u.entries.val.length ≤ t.entries.val.length + 1 := by
  obtain ⟨flag,_,write,ok,iff,grow⟩ := Ownership.insert h.ok k 0#usize () room
  cases Result.ok_injective (write.symm.trans call)
  have inserted : fresh = true ↔ ¬ p k := by simpa [h.keys] using iff
  refine ⟨⟨ok,?_⟩,inserted,?_⟩
  · intro n
    split at grow
    · simp [grow.2,h.keys]
    next same =>
      have present : p k := by by_contra no; exact same (inserted.mpr no)
      rw [grow,h.keys]
      exact ⟨Or.inl,fun a => a.elim id (fun e => e.symm ▸ present)⟩
  split at grow
  · simp [grow.1]
  simp [grow]

def pending (seen : Names) (k : graph.Name) : Bool := decide (k ∉ seen)

theorem one_less {keys seen : Names} (unique : keys.Nodup) (member : k ∈ keys)
    (first : k ∉ seen) :
    keys.countP (pending (k::seen)) + 1 = keys.countP (pending seen) := by
  induction keys with
  | nil => contradiction
  | cons n xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp unique
    by_cases same : n = k
    · subst n
      have drop : xs.countP (pending (k::seen)) = xs.countP (pending seen) := by
        apply List.countP_congr
        intro a h
        have ne : a ≠ k := fun e => absent (e ▸ h)
        simp [pending,ne]
      simp only [List.countP_cons,drop]
      simp [pending,first]
    have rest := ih tail ((List.mem_cons.mp member).resolve_left (Ne.symm same))
    have equal : pending (k::seen) n = pending seen n := by simp [pending,same]
    simp only [List.countP_cons,equal]
    omega

end RustM4.Reporting.Forward
