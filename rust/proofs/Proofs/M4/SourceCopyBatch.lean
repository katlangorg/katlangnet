import Proofs.M4.SourceCopyEdit
import Proofs.M4.SourceJoinLimit
import Proofs.M4.SourcePostCapacity

/-! Transport the two unmetered slot counts and the pointwise key
bounds through a host submission. The initial validation limits the
remaining address spaces even after repeated edits to a single name. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2

variable {a : Analysis} {host : admission.joining.Submitted} {changes : Slice admission.joining.CopyBlock}

private theorem edits {it : Iter admission.joining.CopyBlock} {xs d o v doc g root r p s f m
    overlay sel provisional reject modules held reports rewrites exposure} {u h flag result}
    (tail : Rest it xs)
    (call : admission.joining.start_loop it d o v doc g root r p s f m overlay sel provisional
      reject modules held reports rewrites exposure u root flag = .ok (h,result)) :
    CopyPayload u h := by
  induction xs generalizing it u flag with
  | nil =>
    rw [admission.joining.start_loop,exhausted tail,bind_ok] at call
    cases Result.ok_injective call
    exact ⟨rfl,rfl,rfl,rfl,fun x hit => ⟨x,hit,rfl,rfl⟩⟩
  | cons x xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [admission.joining.start_loop,get,bind_ok] at call
    simp only [uncurry_apply_pair] at call
    split at call
    · obtain ⟨⟨_,_⟩,add,call⟩ := returned call
      exact (CopyPayload.install add).trans (ih rest call)
    exact ih rest call

theorem submit_payload (admitted : a.admission = some .Admitted)
    (submit : admission.joining.submit a changes = .ok host)
    (accepted : host.result = .Admitted) : CopyPayload a.program host.program := by
  obtain ⟨g,fork,submit⟩ := returned submit
  obtain ⟨_,_,submit⟩ := returned submit
  obtain ⟨⟨v,h,c⟩,run,submit⟩ := returned submit
  cases Result.ok_injective submit
  change v = .Admitted at accepted
  subst v
  apply (CopyPayload.fork fork).trans
  rw [admission.joining.start,admitted] at run
  cases src : a.root with
  | none => simp [src] at run
  | some root =>
    simp only [src,bind_ok,uncurry_apply_pair,↓reduceIte,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at run
    obtain ⟨⟨x,yes⟩,loop,run⟩ := returned run
    have same := edits (rest_start _) loop
    cases yes
    · simp at run
    simp only [uncurry_apply_pair,↓reduceIte] at run
    obtain ⟨⟨result,y⟩,checked,run⟩ := returned run
    cases result <;> simp only [uncurry_apply_pair,bind_ok,↓reduceIte,Bool.false_eq_true] at run <;>
      try cases (Prod.mk.inj (Result.ok_injective run)).1
    obtain ⟨_,_,run⟩ := returned run
    simp only [lift,bind_ok] at run
    obtain ⟨⟨conflict,compared⟩,_,run⟩ := returned run
    cases conflict with
    | some => simp [uncurry_apply_pair,core.option.Option.is_some] at run
    | none =>
      obtain ⟨rfl,rfl⟩ : y = h ∧ compared = c := by
        simpa [uncurry_apply_pair,core.option.Option.is_some] using run
      exact same.trans (CopyPayload.wrapper checked)

open Host.Storage HostRules

/-- Use either the physical address range or the number of fields
that can introduce an address. The latter is metered even when the
table holds many empty row slots. -/
theorem comparison_slots (prior : InitialCopy a host) :
    4 * min (cells host.program) (3 * nodeUnits host.program) ≤ Usize.max := by
  have count := prior.size.1
  have max : 402653184 ≤ Usize.max := by
    rcases Usize.bounds_eq with h|h <;> rw [h] <;> simp [U32.max,U64.max,U32.numBits,U64.numBits]
  omega

end RustM4.Clauses
