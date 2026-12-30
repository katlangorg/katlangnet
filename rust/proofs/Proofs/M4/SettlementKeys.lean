import Proofs.M4.SettlementActions
import Proofs.M4.CaptureIndex

/-! A promoted name may replace an earlier value without growing the
index. Reuse the insertion proof on the fresh branch and on the
interned keys of the replacement branch. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

private theorem slot_length {α : Type} (v : alloc.vec.Vec α) (i : Usize) (x : Option α) :
    (v.slice.set_opt i x).val.length = v.val.length := by
  change (v.slice.set_opt i x).val.length = v.slice.val.length
  rw [Slice.set_opt_val_eq]
  generalize v.slice.val = xs, i.val = n
  cases x <;> induction xs generalizing n with
  | nil => simp
  | cons h xs ih => cases n <;> simp [List.set_opt,ih]

theorem Aligned.replaced {α : Type} {s t : scope.Index α} {i j value}
    (prior : Aligned s) (call : scope.Index.replace s i j value = .ok t) : Aligned t := by
  rw [scope.Index.replace] at call
  obtain ⟨_,key,call⟩ := returned call
  obtain ⟨⟨⟨id,fresh⟩,keys⟩,insert,call⟩ := returned call
  cases fresh with
  | true =>
    obtain ⟨_,write,call⟩ := returned call
    cases Result.ok_injective call
    apply prior.inserted (i := i) (j := j) (x := value) (fresh := true)
    simp only [scope.Index.insert,key,insert,bind_ok,uncurry_apply_pair,↓reduceIte,write]
  | false =>
    have aligned : Aligned {s with keys := keys} := prior.inserted
      (show scope.Index.insert s i j value = .ok (false,{s with keys := keys}) by
        simp [scope.Index.insert,key,insert])
    have get : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α)
        s.entries.slice id = .ok (s.entries.val[id.val]?,s.entries.slice.set_opt id) :=
      RustM3.update _ _
    simp only [Bool.false_eq_true,↓reduceIte,lift,alloc.vec.Vec.deref_mut,bind_ok,
      uncurry_apply_pair,get] at call
    cases read : s.entries.val[id.val]? with
    | none =>
      rw [read] at call
      cases Result.ok_injective call
      exact ⟨aligned.keys,aligned.size.trans (slot_length s.entries id none).symm⟩
    | some x =>
      rw [read] at call
      cases Result.ok_injective call
      exact ⟨aligned.keys,aligned.size.trans (slot_length s.entries id (some value)).symm⟩

theorem Settlement.Updates.indexes {s t} (trace : Settlement.Updates t s) :
    (Aligned s.inferred → Aligned t.inferred) ∧ (Aligned s.excluded → Aligned t.excluded) := by
  induction trace with
  | refl => exact ⟨id,id⟩
  | promoted _ step ih => exact ⟨fun h => (ih.1 h).replaced step,ih.2⟩
  | excluded _ step ih => exact ⟨ih.1,fun h => (ih.2 h).inserted step⟩
  | flag _ _ ih => exact ih

end RustM4.Ownership
