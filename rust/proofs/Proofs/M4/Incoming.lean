import Relations.M4.Host
import Proofs.M4.Iteration

/-! No caller-supplied activation is discarded before reading every reached
parent's incoming token flags. Untagged levels are immaterial here. -/

namespace RustM4.Host

open Aeneas.Std katlang_kernel RustM2

private theorem encountered {g : graph.Graph} {it xs}
    (tail : Rest it xs) (bound : ∀ p : graph.Parent, p ∈ xs → p.val < g.levels.val.length)
    (previous : Bool) :
    ∃ b, admission.provenance.incoming_loop it g previous = .ok b ∧
      (b = true ↔ previous = true ∨ ∃ p ∈ xs, Misplaced g p) := by
  induction xs generalizing it previous with
  | nil =>
    rw [admission.provenance.incoming_loop,exhausted tail,bind_ok]
    exact ⟨previous,rfl,by simp⟩
  | cons p xs ih =>
    obtain ⟨j,get,rest⟩ := more tail
    have read := List.getElem?_eq_getElem (bound p (.head _))
    let l := g.levels.val[p.val]'(bound p (.head _))
    have fetchLevel : graph.Graph.level g p = .ok l := by
      simp only [graph.Graph.level,fetch,deref_val,read,bind_ok]
      rfl
    have check : Misplaced g p ↔ l.token.isSome = true ∧ l.activation.isSome = true := by
      simp [Misplaced,read,l]
    have start := ih rest (fun x mem => bound x (.tail _ mem))
    rw [admission.provenance.incoming_loop,get,bind_ok]
    simp [fetchLevel,core.option.Option.is_some,check]
    cases first : l.token <;> cases second : l.activation
    all_goals first
      | simpa [first,second] using start previous
      | simpa [first,second] using start true

theorem incoming {g : graph.Graph} (parents : Slice graph.Parent)
    (bound : ∀ p ∈ parents.val, p.val < g.levels.val.length) :
    ∃ b, admission.provenance.incoming g parents = .ok b ∧
      (b = true ↔ ∃ p ∈ parents.val, Misplaced g p) := by
  obtain ⟨b,check,iff⟩ := encountered (rest_start _) bound false
  exact ⟨b,by simpa [admission.provenance.incoming,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using check,
    by simpa using iff⟩

theorem incoming_iff {g : graph.Graph} (parents : Slice graph.Parent)
    (bound : ∀ p ∈ parents.val, p.val < g.levels.val.length) :
    admission.provenance.incoming g parents = .ok true ↔
      ∃ p ∈ parents.val, Misplaced g p := by
  obtain ⟨_,check,iff⟩ := incoming parents bound
  simpa [check] using iff

/-- Preflight success fixes the parent list. An incoming violation returns
that unmodified graph. There is no identification or continuation call. -/
theorem before_identification {g : graph.Graph} {entry part depth parents}
    (start : admission.part entry = .ok part)
    (walk : preflight.check g part preflight.MAX_DEPTH .Evaluation = .ok (.Ok depth))
    (seen : admission.order.parents g part = .ok parents)
    (bound : ∀ p ∈ parents.val, p.val < g.levels.val.length)
    (bad : ∃ p ∈ parents.val, Misplaced g p) (access : Slice host.Access) :
    admission.check_program g access entry = .ok (.Incoming .HostMisplaced,g) := by
  have stop := (incoming_iff (g := g) (alloc.vec.Vec.deref parents)
    (by simpa using bound)).mpr (by simpa using bad)
  simp [admission.check_program,start,walk,seen,stop]

end RustM4.Host
