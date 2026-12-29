import Proofs.M4.NoticeKeys
import Relations.M4.Patterns

/-! A successful step removes a key exactly once. The name index used
for this decision is the one retained by the extracted cache. -/

namespace RustM4.Reporting.Forward

open Aeneas.Std katlang_kernel

def Seen (t : Registry) (keys seen : Names) : Prop :=
  Tracks t (fun n => n ∈ keys ∧ n ∈ seen)

def decremented (total : Usize) (hit : Bool) :=
  if hit then core.num.Usize.saturating_sub total 1#usize else total

variable {keys seen : Names} {t u : Registry} {r : rewrite.forward.Ordinary}
  {p : graph.Pattern} {total : Usize} {yes : Bool}

private theorem same {k : graph.Name} (prior : Seen t keys seen)
    (skip : k ∉ keys ∨ k ∈ seen) :
    Seen t keys (k::seen) ∧ keys.countP (pending (k::seen)) = keys.countP (pending seen) := by
  have all (n) (h : n ∈ keys) : n ∈ k::seen ↔ n ∈ seen := by
    refine ⟨fun mem => ?_,List.mem_cons_of_mem k⟩
    rcases List.mem_cons.mp mem with rfl | old
    · exact skip.resolve_left (by exact fun no => no h)
    exact old
  refine ⟨Tracks.change prior ?_,List.countP_congr ?_⟩
  · intro n
    by_cases h : n ∈ keys
    · exact and_congr_right (fun x => (all n x).symm)
    simp [h]
  intro n h
  simp only [pending,decide_eq_true_eq,not_congr (all n h)]

theorem supplied (unique : keys.Nodup) (loaded : Tracks r.names (· ∈ keys))
    (prior : Seen t keys seen) (room : t.entries.val.length < Usize.max)
    (size : total.val = keys.countP (pending seen))
    (call : rewrite.forward.Ordinary.supplied r t p = .ok (yes,u)) :
    Seen u keys ((Patterns.capture p).toList ++ seen) ∧
      (decremented total yes).val = keys.countP (pending ((Patterns.capture p).toList ++ seen)) ∧
      u.entries.val.length ≤ t.entries.val.length + 1 := by
  cases kind : p.kind <;> simp only [rewrite.forward.Ordinary.supplied,kind] at call
  all_goals try
    cases Result.ok_injective call
    exact ⟨by simpa [Patterns.capture,kind] using prior,
      by simpa [Patterns.capture,kind,decremented] using size,
      Nat.le_succ _⟩
  rename_i binder
  simp only [Patterns.capture,kind,Option.toList_some,List.singleton_append]
  rw [loaded.get,bind_ok] at call
  by_cases has : binder.name ∈ keys
  · simp only [has,↓reduceIte,core.option.Option.is_some,Option.isSome_some] at call
    obtain ⟨keysAfter,flag,limit⟩ := Tracks.store prior room call
    refine ⟨keysAfter.change (fun n => ?_),?_,limit⟩
    · by_cases equal : n = binder.name
      · simp [equal,has]
      simp [equal]
    by_cases old : binder.name ∈ seen
    · have off : yes ≠ true := fun arrived => flag.mp arrived ⟨has,old⟩
      rw [decremented,ite_eq_right off,size,(same prior (.inr old)).2]
    have on := flag.mpr (fun supplied => old supplied.2)
    have one := one_less unique has old
    rw [decremented,ite_eq_left on,RustM3.sub_val,size]
    simp [← one]
  simp only [has,↓reduceIte,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true] at call
  cases Result.ok_injective call
  obtain ⟨saved,eq⟩ := same prior (.inl has)
  exact ⟨saved,size.trans eq.symm,Nat.le_succ _⟩

end RustM4.Reporting.Forward
