import Proofs.M4.SourceRegionRecord

/-! Inspect a successful validation call before its first Enter task.
If the initial graph charge or the region scan stopped the meter then
the first spend preserves that stop. This does not require the global
nonpending invariant of a host table. -/

namespace RustM4.SourceAdmission.SourceMeter

open Aeneas.Std katlang_kernel RustM2 Structural ParentGraph HostRules

variable {g : graph.Graph} {s : admission.order.Order} {root : Part} {v : admission.Verdict}

theorem start (reads : ∀ q ∈ s.after.val, ∃ es, Children g true q es ∧ es.length ≤ Usize.max)
    (check : admission.validation.check g s root = .ok v) :
    ∃ clock R m, InitialMeter g clock ∧
      admission.regions.Regions.new g s clock = .ok (R,m) ∧ Advances clock m ∧
      ∀ reason, m.failure = some reason →
        v = .Limit reason ∧ Exhausted g v ∧ Measured g s root v := by
  obtain ⟨policy,clock,standard,init,initial⟩ := Cost.standard g
  rw [admission.validation.check,standard,bind_ok,init,bind_ok] at check
  obtain ⟨c,make,check⟩ := returned check
  obtain ⟨⟨R,m⟩,built,check⟩ := returned check
  have adv := regions reads built
  have paid : Account g m := adv.charge (.start initial)
  refine ⟨clock,R,m,initial,built,adv,?_⟩
  intro reason failed
  obtain ⟨ch,chains,check⟩ := returned check
  obtain ⟨h,heads,check⟩ := returned check
  obtain ⟨a,empty,check⟩ := returned check
  obtain ⟨b,push,check⟩ := returned check
  obtain ⟨⟨t,out⟩,loop,check⟩ := returned check
  obtain ⟨flag,w,spend,step,_,clean⟩ := charged m 1#usize
  have kept := (step.sticky (by simp [failed])).trans failed
  have no : flag = false := Bool.eq_false_iff.mpr fun yes => by
    have := clean.mp yes
    simp [kept] at this
  have go : admission.validation.check_loop g s ⟨c,R,ch,h,m,none,b⟩ = .ok (w,none) := by
    rw [admission.validation.check_loop]
    simp [core.option.Option.is_none,spend,no]
  cases Result.ok_injective (go.symm.trans loop)
  simp only [uncurry_apply_pair,kept] at check
  cases Result.ok_injective check
  exact ⟨rfl,⟨_,_,step.charge paid,kept,rfl⟩,policy,clock,c,R,m,ch,h,a,b,t,none,
    standard,init,make,built,chains,heads,empty,push,go,initial,paid,step.charge paid,
    by simp [answer,kept],fun _ => by simp [kept]⟩

end RustM4.SourceAdmission.SourceMeter
