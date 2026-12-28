import Relations.M4.HostBounds
import Proofs.M4.Iteration

namespace RustM4.Host.Bounds

open Aeneas.Std katlang_kernel RustM2

/-- A false cumulative verdict survives all subsequent entries. The
threaded value can include a returned borrow of an immutable table. -/
theorem each {α β : Type} (P : α → Prop) (pack : Bool → β)
    (test : Iter α → Bool → Result β)
    (stop : ∀ {it} b, Rest it [] → test it b = .ok (pack b))
    (step : ∀ {it j x} b, core.slice.iter.IteratorSliceIter.next it = .ok (some x,j) →
      ∃ c, test it b = test j c ∧ (c = true ↔ b = true ∧ P x))
    {it xs} (tail : Rest it xs) (b : Bool) :
    ∃ c, test it b = .ok (pack c) ∧ (c = true ↔ b = true ∧ ∀ x ∈ xs, P x) := by
  induction xs generalizing it b with
  | nil => exact ⟨b,stop _ tail,by simp⟩
  | cons x xs ih =>
    obtain ⟨j,get,rest⟩ := more tail
    obtain ⟨u,move,legal⟩ := step b get
    obtain ⟨c,run,ok⟩ := ih rest u
    exact ⟨c,move.trans run,by simp [legal,ok,and_assoc]⟩

theorem located (s : Option graph.Site) :
    ∃ b, host.bounds.location s = .ok b ∧ (b = true ↔ Located s) := by
  cases s <;> simp [host.bounds.location,Located,UScalar.le_equiv]

end RustM4.Host.Bounds
