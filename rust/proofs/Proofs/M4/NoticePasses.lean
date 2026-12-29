import Proofs.M4.NoticeResolution
import Proofs.M4.NoticeEnding

/-! Track which sink reaches the caller. Missing modules restore the
original sink and withhold the provisional diagnostics. In that case
even the forwarding census is unnecessary for the visible history. -/

namespace RustM4.Reporting.Pass

open Aeneas.Std katlang_kernel

def CountedAt (l : Loaded) : Prop :=
  ∀ base root r, katlang_kernel.begin l = .ok (base,none,root) →
    resolve base root = .ok r → Counted r

private theorem initial {l base old root}
    (init : katlang_kernel.begin l = .ok (base,old,root)) :
    old.getD base.reports = l.initial := by
  rw [katlang_kernel.begin] at init
  obtain ⟨⟨d,r,o⟩,read,init⟩ := returned init
  obtain ⟨_,_,init⟩ := returned init
  obtain ⟨_,_,init⟩ := returned init
  obtain ⟨_,_,init⟩ := returned init
  obtain ⟨⟨_,_⟩,_,init⟩ := returned init
  obtain ⟨_,_,init⟩ := returned init
  obtain ⟨_,_,init⟩ := returned init
  obtain ⟨_,_,init⟩ := returned init
  obtain ⟨_,_,init⟩ := returned init
  obtain ⟨_,_,init⟩ := returned init
  obtain ⟨_,_,init⟩ := returned init
  cases Result.ok_injective init
  split at read
  · obtain ⟨_,_,read⟩ := returned read
    cases Result.ok_injective read
    rfl
  cases Result.ok_injective read
  rfl

set_option maxHeartbeats 1200000 in
theorem visible {l a} (run : passes l = .ok a) (valid : CountedAt l) :
    ∃ ns, Writes l.initial a.reports (ns ++ ending a) := by
  rw [passes] at run
  obtain ⟨⟨base,old,root⟩,init,run⟩ := returned run
  have original := initial init
  obtain ⟨solved,res,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨r,selected⟩,pick,run⟩ := returned run
  have same : solved.reports = r := by
    split at pick <;> exact congrArg Prod.fst (Result.ok_injective pick)
  obtain ⟨⟨_,r1⟩,checked,run⟩ := returned run
  have issued : Adds solved.reports r1 := by
    rw [same]
    split at checked
    · dsimp only at checked
      split at checked
      · obtain ⟨_,_,checked⟩ := returned checked
        obtain ⟨u,add,checked⟩ := returned checked
        have writes : Adds r u := validate _ _ _ _ _ _ add
        cases Result.ok_injective checked
        exact writes
      cases Result.ok_injective checked
      exact .refl _
    cases Result.ok_injective checked
    exact .refl _
  obtain ⟨a2,cl,run⟩ := returned run
  have access : Adds r1 a2.reports := classified _ _ _ cl
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,sink⟩,restore,run⟩ := returned run
  have prefixWrites : Adds l.initial sink := by
    cases old with
    | none =>
      rw [← original]
      cases Result.ok_injective restore
      exact ((resolution res (valid _ _ _ init res)).trans issued).trans access
    | some =>
      cases Result.ok_injective restore
      rw [← original]
      exact .refl _
  obtain ⟨ns,prior⟩ := prefixWrites
  obtain ⟨_,lim,run⟩ := returned run
  exact ⟨ns,prior.thenDo (closing lim run)⟩

end RustM4.Reporting.Pass
