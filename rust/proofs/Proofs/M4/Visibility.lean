import Proofs.M4.ClassificationTrace

/-! Exposure is derived before checks of individual reads. The guard
uses the uncapped error count after validation and the completion bit
of the selected table. An unresolved eager load has a separate sink. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel

private theorem resolves {a b root} (call : resolve a root = .ok b) :
    b.root = a.root ∧ b.withheld = a.withheld := by
  obtain ⟨_,_,_,_,_,_,same⟩ := Route.resolution_frame call
  exact same

private theorem checked {a b} (call : check_limits a = .ok b) :
    ∃ r, b = {a with reports := r} ∧ (a.meter.failure = none → r = a.reports) := by
  cases h : a.meter.failure with
  | none => exact ⟨a.reports,Applied.limits_clean call (by
      simp [check_limits,h,core.option.Option.is_some] at call
      rwa [←call]),fun _ => rfl⟩
  | some reason =>
    rw [check_limits] at call
    cases reason <;> simp only [h,core.option.Option.is_some,bind_ok,uncurry_apply_pair] at call
    all_goals
      first
      | cases Result.ok_injective call
      | obtain ⟨_,_,call⟩ := returned call; cases Result.ok_injective call
      rw [←h]
      refine ⟨_,rfl,?_⟩
      intro impossible
      cases impossible.symm.trans h

def Visible (l : Loaded) (a : Analysis) : Prop :=
  ∃ (before : Analysis), ∃ flag exit out last,
    before.program = a.program ∧ before.scopes = a.scopes ∧ before.map = a.map ∧
    before.facts = a.facts ∧ before.selection = a.selection ∧ before.root = l.root ∧
    (flag = true → a.rewrites.complete = true) ∧
    exposure.derive a.program a.scopes a.facts a.map l.root
      (if flag then core.option.Option.is_none a.structural else false)
      before.meter = .ok (a.exposure,exit) ∧
    Applied.ReadGate before a.exposure exit out last ∧
    (a.exposure.complete = true →
      a.rewrites.complete = true ∧ a.structural = none ∧
      Derives a.program a.scopes a.facts a.map l.root before.meter a.exposure exit) ∧
    (last.failure = none → a.structural = none →
      if l.modules.missing then a.reports = l.initial ∧ a.withheld = some out
      else a.reports = out ∧ a.withheld = none)

set_option maxHeartbeats 3200000 in
theorem inspected {l a} (run : passes l = .ok a) :
    Visible l a ∧ ∃ first old root staged,
      katlang_kernel.begin l = .ok (first,old,root) ∧ resolve first root = .ok staged ∧
      scope.build l.program l.prelude root = .ok first.scopes ∧
      signature.Selection.empty = .ok first.selection ∧ first.program = l.program ∧
      a.selection = staged.selection ∧ a.rewrites = staged.rewrites ∧
      a.facts = staged.facts ∧ a.map = staged.map ∧
      (first.structural = none → first.meter.failure = none → root = l.root) := by
  rw [passes] at run
  obtain ⟨⟨base,old,root₀⟩,opening,run⟩ := returned run
  have entry := opening
  rw [katlang_kernel.begin] at opening
  obtain ⟨⟨_,_,o⟩,rawReports,opening⟩ := returned opening
  obtain ⟨_,_,opening⟩ := returned opening
  obtain ⟨_,_,opening⟩ := returned opening
  obtain ⟨pre,_,opening⟩ := returned opening
  obtain ⟨⟨meter,start⟩,startup,opening⟩ := returned opening
  have fullRoot : pre = none → meter.failure = none → start = l.root := by
    intro normal clear
    simp only [normal,core.option.Option.is_some] at startup
    obtain ⟨_,init,startup⟩ := returned startup
    cases Result.ok_injective startup
    simp only [clear] at init
    exact (Result.ok_injective init).symm
  obtain ⟨_,built,opening⟩ := returned opening
  obtain ⟨_,_,opening⟩ := returned opening
  obtain ⟨_,_,opening⟩ := returned opening
  obtain ⟨_,empty,opening⟩ := returned opening
  obtain ⟨_,_,opening⟩ := returned opening
  obtain ⟨_,_,opening⟩ := returned opening
  cases Result.ok_injective opening
  obtain ⟨result,res,run⟩ := returned run
  obtain ⟨⟨deferred,g⟩,_,run⟩ := returned run
  obtain ⟨structural,_,run⟩ := returned run
  obtain ⟨⟨_,flag⟩,choice,run⟩ := returned run
  obtain ⟨⟨scopes,prior⟩,_,run⟩ := returned run
  obtain ⟨_,step,run⟩ := returned run
  obtain ⟨⟨_,m⟩,recover,run⟩ := returned run
  obtain ⟨⟨hidden,shown⟩,display,run⟩ := returned run
  obtain ⟨z,limit,run⟩ := returned run
  have original : old = if l.modules.missing then some l.initial else none := by
    split at rawReports
    · rename_i h
      obtain ⟨_,_,rawReports⟩ := returned rawReports
      cases Result.ok_injective rawReports
      simp [h]
    rename_i h
    cases Result.ok_injective rawReports
    simp [h]
  have selected : flag = true → result.rewrites.complete = true := by
    split at choice
    · exact fun _ => by assumption
    cases Result.ok_injective choice
    simp
  obtain ⟨root,sink⟩ := resolves res
  change result.root = l.root at root
  change result.withheld = none at sink
  let before := {result with
    deferred := deferred, program := g, scopes := scopes, structural := structural, reports := prior}
  obtain ⟨e,exit,out,last,derive,rfl,guard⟩ := Applied.classified (a := before) step
  have stayed : m = last := by
    split at recover
    · exact (congrArg Prod.snd (Result.ok_injective recover)).symm
    obtain ⟨_,_,recover⟩ := returned recover
    exact (congrArg Prod.snd (Result.ok_injective recover)).symm
  subst m
  obtain ⟨reports,rfl,same⟩ := checked limit
  change exposure.derive g scopes result.facts result.map result.root
    (if flag then core.option.Option.is_none structural else false) result.meter = .ok (e,exit) at derive
  rw [root] at derive
  have active : e.complete = true → result.rewrites.complete = true ∧ structural = none ∧
      Derives g scopes result.facts result.map l.root result.meter e exit := by
    intro full
    obtain ⟨yes,proof⟩ := derived derive full
    cases flag <;> cases structural <;> simp [core.option.Option.is_none] at yes
    exact ⟨selected rfl,rfl,proof⟩
  simp only [before] at run display
  cases problem : structural with
  | some bad =>
    rw [problem] at run derive active
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨?_,_,_,_,result,entry,res,built,empty,rfl,rfl,rfl,rfl,rfl,fullRoot⟩
    exact ⟨before,flag,exit,out,last,rfl,rfl,rfl,rfl,rfl,root,selected,derive,guard,active,by simp⟩
  | none =>
    rw [problem] at run derive active
    cases Result.ok_injective run
    refine ⟨?_,_,_,_,result,entry,res,built,empty,rfl,rfl,rfl,rfl,rfl,fullRoot⟩
    refine ⟨before,flag,exit,out,last,rfl,rfl,rfl,rfl,rfl,root,selected,derive,guard,active,?_⟩
    intro clean _
    rw [original] at display
    have eq : reports = shown := same clean
    cases h : l.modules.missing <;> simp [h,sink,eq] at display ⊢ <;>
      exact ⟨display.2.symm,display.1.symm⟩

theorem visible {l a} (run : passes l = .ok a) : Visible l a :=
  (inspected run).1

end RustM4.Access
