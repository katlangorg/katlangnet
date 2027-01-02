import Proofs.M4.ResolutionTrace
import Proofs.M4.ClassificationTrace

/-! On eligible source the two preflights bracket settlement, selection,
rewrite and identification. Exposure consumes the identified graph and
the completed scopes. The initial selection comes from the empty table. -/

namespace RustM4.Applied

open Aeneas.Std katlang_kernel RustM3.Projection

structure Join (l : Loaded) (a : Analysis) : Prop where
  root : a.root = l.root
  route : ∃ meter initial facts map sel, ∃ before result : Analysis, ∃ ids access notices exit,
    preflight.source l.program l.root l.modules.enabled = .ok none ∧
    scope.build l.program l.prelude l.root = .ok initial ∧
    «structure».Facts.empty l.prelude = .ok facts ∧
    overlay.Map.empty = .ok map ∧ signature.Selection.empty = .ok sel ∧
    before.program = l.program ∧ before.prelude = l.prelude ∧ before.root = l.root ∧
    before.deferred = l.deferred ∧ before.meter = meter ∧ before.scopes = initial ∧
    before.facts = facts ∧ before.map = map ∧ before.selection = sel ∧
    resolve before l.root = .ok result ∧ Resolution before result ∧
    result.selection = a.selection ∧ result.rewrites = a.rewrites ∧
    result.facts = a.facts ∧ result.map = a.map ∧
    lift (Array.to_slice (Aeneas.Std.Array.empty host.Access)) = .ok access ∧
    materialization.Deferred.identify result.deferred result.program result.scopes access =
      .ok (ids,a.program) ∧
    preflight.source a.program l.root false = .ok none ∧
    scope.Scopes.complete result.scopes a.program = .ok a.scopes ∧
    reports.validation.Reports.validate result.reports a.program a.scopes a.facts true = .ok notices ∧
    exposure.derive a.program a.scopes a.facts a.map l.root true result.meter = .ok (a.exposure,exit) ∧
    Access.Derives a.program a.scopes a.facts a.map l.root result.meter a.exposure exit

theorem initial_selection {s} (beginAt : signature.Selection.empty = .ok s) :
    s.finished = false := by
  rw [signature.Selection.empty] at beginAt
  obtain ⟨_,_,beginAt⟩ := returned beginAt
  obtain ⟨_,_,beginAt⟩ := returned beginAt
  obtain ⟨_,_,beginAt⟩ := returned beginAt
  obtain ⟨_,_,beginAt⟩ := returned beginAt
  cases Result.ok_injective beginAt
  rfl

set_option maxHeartbeats 3200000 in
theorem join {l a} (run : passes l = .ok a) (eligible : Eligible a) : Join l a := by
  rw [passes] at run
  obtain ⟨⟨base,old,root₀⟩,opening,run⟩ := returned run
  have frame := Route.begin_frame opening

  obtain ⟨result,res,run⟩ := returned run
  obtain ⟨⟨ids,g⟩,installed,run⟩ := returned run
  obtain ⟨err,check,run⟩ := returned run
  obtain ⟨⟨more,flag⟩,reported,run⟩ := returned run
  obtain ⟨⟨updated,notices⟩,validate,run⟩ := returned run
  obtain ⟨mid,classifyStep,run⟩ := returned run
  obtain ⟨⟨root,m⟩,recover,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨checked,limits,run⟩ := returned run
  have clear : checked.structural = none := by
    cases bad : checked.structural with
    | none => rfl
    | some =>
      rw [bad] at run
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      cases eligible.2.2.2.1
  rw [clear] at run
  cases Result.ok_injective run
  have safe : a.meter.failure = none := eligible.2.2.2.2.1
  have same := limits_clean limits safe
  subst a
  change mid.structural = none at clear
  change m.failure = none at safe
  simp [clear,core.option.Option.is_some] at recover
  obtain ⟨_,recoverRoot,recover⟩ := returned recover
  cases Result.ok_injective recover
  simp [safe] at recoverRoot
  subst root
  obtain ⟨e,exit,_,_,derive,rfl,_⟩ := classified classifyStep
  change err = none at clear
  subst err
  have done : result.rewrites.complete = true := eligible.2.2.2.2.2.1
  have full : e.complete = true := eligible.2.2.2.2.2.2
  obtain ⟨selected,derived⟩ := Access.derived derive full
  have used : flag = true := by
    cases flag
    · cases selected
    rfl
  subst flag
  simp only [done,↓reduceIte] at reported
  have earlier : more = result.reports := (congrArg Prod.fst (Result.ok_injective reported)).symm
  subst more
  obtain ⟨stages,accepted⟩ := starting res (initial_selection frame.selection) done derived.clean
  have original := stages.root.trans frame.stored
  have structural := stages.structural.trans accepted
  have input := frame.tested
  rw [accepted] at input
  have admitted := frame.admitted
  simp [accepted,stages.clean] at admitted
  subst root₀

  simp only [stages.clear,structural,core.option.Option.is_none] at installed check validate
  obtain ⟨access,empty,identified⟩ := returned installed
  obtain ⟨_,complete,validate⟩ := returned validate
  obtain ⟨_,review,validate⟩ := returned validate
  cases Result.ok_injective validate
  rw [original] at check
  simp only [↓reduceIte,core.option.Option.is_none,original] at derive derived
  exact ⟨original,_,_,_,_,_,_,_,_,_,_,_,input,frame.scopes,frame.facts,frame.map,frame.selection,
    frame.program,frame.prelude,frame.stored,frame.deferred,rfl,rfl,rfl,rfl,rfl,
    res,stages,rfl,rfl,rfl,rfl,empty,identified,
    check,complete,review,derive,derived⟩

end RustM4.Applied
