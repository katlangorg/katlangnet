import Relations.M4.ChargeLimits
import Relations.M4.HostRules

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {m : Meter} {v : admission.Verdict}

private structure Bounds (g : graph.Graph) (m : Meter) : Prop where
  work : m.max_work.val = min Usize.max ((nodeUnits g + linkUnits g) * 1024 + 16384)
  storage : m.max_storage.val = 16777216
  source : Oversized g → m.failure = some .Source
  reason : ∀ stop, m.failure = some stop → ChargeLimit g stop

private theorem bounds (h : Account g m) : Bounds g m := by
  induction h with
  | start start =>
    refine ⟨start.work,start.storage,?_,?_⟩
    · intro large
      exact start.source.trans (ite_eq_left large)
    intro stop failed
    rw [start.source] at failed
    split at failed
    next large => cases failed; exact .source large
    contradiction
  | spend _ _ _ _ ih | store _ _ _ _ ih =>
    exact ⟨ih.work,ih.storage,ih.source,ih.reason⟩
  | workStop _ _ clear _ ih =>
    have small : ¬ Oversized g := fun h => by have := ih.source h; rw [clear] at this; contradiction
    refine ⟨ih.work,ih.storage,fun h => (small h).elim,?_⟩
    intro stop failed
    cases failed
    exact .work small ih.work
  | storageStop _ _ clear _ ih =>
    have small : ¬ Oversized g := fun h => by have := ih.source h; rw [clear] at this; contradiction
    refine ⟨ih.work,ih.storage,fun h => (small h).elim,?_⟩
    intro stop failed
    cases failed
    exact .storage small ih.storage

theorem Account.within (paid : Account g m) (ok : m.failure = none) : ¬ Oversized g := by
  intro large
  have stop := (bounds paid).source large
  rw [ok] at stop
  contradiction

theorem Exhausted.limits (h : Exhausted g v) : Limits g v := by
  obtain ⟨m,stop,paid,failed,rfl⟩ := h
  have profile := bounds paid
  have rule := profile.reason stop failed
  constructor
  · constructor
    · intro source
      cases source
      cases rule with
      | source large => exact large
    intro large
    cases Option.some.inj (failed.symm.trans (profile.source large))
    rfl
  intro reason eq
  cases eq
  exact rule

theorem AfterStructure.source {stop} (h : AfterStructure g (.Limit stop)) :
    ChargeLimit g stop := by
  cases h with
  | checked rate => exact rate.reason _ rfl

theorem AfterStructure.admitted (h : AfterStructure g .Admitted) : ¬ Oversized g := by
  cases h with
  | checked rate => intro large; cases rate.size.mpr large

end RustM4.HostRules
