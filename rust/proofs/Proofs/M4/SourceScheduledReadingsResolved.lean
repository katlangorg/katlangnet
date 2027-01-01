import Proofs.M4.SourceScheduledReadingsLimitRewriting
import Proofs.M4.SourceScheduledReadingsLimitSelection
import Proofs.M4.SourceScheduledReadingsLimitSettlement
import Proofs.M4.SourceScheduledReadingsLimitExposure
import Proofs.M4.SourceScheduledChecks
import Proofs.M4.SourceScheduledRewriting

/-! The calls behind a resolved program with a complete rewrite. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas.Std katlang_kernel SourceAdmission.SourceBranches
open Access.Root
open SourceScheduledChecks (Stood Exposed)

/-- The analysis that a complete rewrite leaves behind comes from nine calls in turn. -/
theorem rewrote {l : Loaded} {a b : Analysis} (h : Stood l a b)
    (full : b.rewrites.complete = true) :
    ∃ k m g t p n, Schedule.Rewrote l a b.scopes b.facts k m g t p b.selection n
      b.rewrites b.program b.map b.meter := by
  have run := h.run
  unfold resolve at run
  obtain ⟨⟨s,f,k,m⟩,settle,run⟩ := returned run
  obtain ⟨d,_,run⟩ := returned run
  obtain ⟨x,extend,run⟩ := returned run
  obtain ⟨⟨g,t⟩,detect,run⟩ := returned run
  obtain ⟨⟨p,n,c⟩,choose,run⟩ := returned run
  obtain ⟨⟨r,q,u,z⟩,rewritten,run⟩ := returned run
  obtain ⟨⟨q',z',u',e,r'⟩,told,tail⟩ := returned run
  clear run
  have same : q' = q ∧ z' = z ∧ u' = u ∧ r' = r := by
    clear tail
    revert told
    split
    · intro told
      obtain ⟨w,_,told⟩ := returned told
      obtain ⟨⟨v,o⟩,inner,told⟩ := returned told
      have keep : o = r := by
        clear told
        revert inner
        split
        · intro inner
          obtain ⟨_,_,inner⟩ := returned inner
          cases Result.ok_injective inner
          rfl
        · intro inner
          cases Result.ok_injective inner
          rfl
      cases Result.ok_injective told
      exact ⟨rfl,rfl,rfl,keep⟩
    · intro told
      cases Result.ok_injective told
      exact ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := same
  obtain ⟨o,_,run⟩ := returned tail
  clear tail
  have settled : Schedule.Settled l a s f k m := ⟨h.input,h.start,settle⟩
  have mapped : Schedule.Mapped l a s f k m g t := by
    refine ⟨settled,x,extend,fun clean => ?_,fun stop => ?_⟩
    · rw [clean,ite_eq_left (by rfl)] at detect
      obtain ⟨⟨_,_⟩,call,detect⟩ := returned detect
      cases Result.ok_injective detect
      exact call
    · rw [ite_eq_right (by simpa using stop)] at detect
      cases Result.ok_injective detect
      exact ⟨rfl,rfl⟩
  have chosen : Schedule.Chosen l a s f k m g t p c n := by
    refine ⟨mapped,fun clean => ?_,fun stop => ?_⟩
    · rw [clean,ite_eq_left (by rfl)] at choose
      obtain ⟨⟨_,_,_⟩,call,choose⟩ := returned choose
      cases Result.ok_injective choose
      exact call
    · rw [ite_eq_right (by simpa using stop)] at choose
      cases Result.ok_injective choose
      exact ⟨rfl,rfl,rfl⟩
  have state : Schedule.Rewrote l a s f k m g t p c n r' q' u' z' := ⟨chosen,rewritten⟩
  by_cases whole : r'.complete = true
  · rw [ite_eq_left whole] at run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨k,m,g,t,p,n,state⟩
  · exfalso
    rw [ite_eq_right whole] at run
    revert run
    dsimp only
    split
    · intro run
      obtain ⟨v,_,run⟩ := returned run
      revert run
      split
      · intro run
        obtain ⟨_,_,run⟩ := returned run
        cases Result.ok_injective run
        exact whole full
      · split
        · intro run
          obtain ⟨_,_,run⟩ := returned run
          cases Result.ok_injective run
          exact absurd full (by simp)
        · intro run
          cases Result.ok_injective run
          exact whole full
    · split
      · intro run
        obtain ⟨_,_,run⟩ := returned run
        cases Result.ok_injective run
        exact absurd full (by simp)
      · intro run
        cases Result.ok_injective run
        exact whole full
/-- The meters of these calls, each a later state of the one before. -/
theorem clocks {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m n z : budget.Meter} {g p q : graph.Graph} {t u : overlay.Map}
    {c : signature.Selection} {r : rewrite.Rewrites}
    (state : Schedule.Rewrote l a s f k m g t p c n r q u z) :
    Aged a.meter m ∧ Aged m n ∧ Aged n z := by
  refine ⟨(Limit.structure_settle ..).run _ state.run,?_,(Limit.rewrite_apply ..).run _ state.rewrote⟩
  by_cases free : a.structural = none
  · exact (Limit.signature_complete ..).run _ (state.chosen.1 free)
  · rw [(state.chosen.2 free).2.2]
    exact .refl _

/-- The work that is left after a resolution is the work of an opening. -/
theorem resolved_work {l : Loaded} {a b : Analysis} (h : Stood l a b)
    (full : b.rewrites.complete = true) : b.meter.max_work.val ≤ 171798708224 := by
  obtain ⟨k,m,g,t,p,n,state⟩ := rewrote h full
  obtain ⟨one,two,three⟩ := clocks state
  obtain ⟨old,start⟩ := h.start
  have clean := one.clean (two.clean (three.clean h.clear))
  rw [three.work,two.work,one.work]
  exact SourceReachedSettlement.opened_work start clean

/-- The derivation works with the same limit. -/
theorem derived_work {l : Loaded} {a b : Analysis} {d g s r e m i}
    (h : Exposed l a b d g s r e m i) : m.max_work.val ≤ 171798708224 := by
  have same : Aged b.meter m := (Limit.exposure_derive ..).run _ h.derived
  rw [same.work]
  exact resolved_work h.toStood h.complete

/-- The bodies stay in the order of the opening, each one once. -/
theorem resolved_order (wide : Usize.max ≠ 4294967295) {l : Loaded} {a b : Analysis}
    (h : Stood l a b) (full : b.rewrites.complete = true) : b.scopes.order.val.Nodup := by
  obtain ⟨k,m,g,t,p,n,state⟩ := rewrote h full
  obtain ⟨one,two,three⟩ := clocks state
  have clean := two.clean (three.clean h.clear)
  have done := SourceScheduledRewriting.ready (SourceScheduledResolution.narrow_room wide)
    (SourceScheduledResolution.fallback_room wide) state.toSettled clean
  exact done.ended.order ▸ done.housed.once

end RustM4.Configured.SourceScheduledReadings
