import Proofs.M4.SourceEnteringFirst
import Proofs.M4.SourceTextRoute
import Proofs.M4.SourceRestartNames

/-! The name of the directive, from the first load to a selection. The analysis keeps
the settings of its loader, and the passes write other fields of the same record. So the
name that a later load looks for still spells `load` in the accepted program. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel Clauses
open SourceAdmission SourceAdmission.SourceBranches
open SourceImage SourceImage.Imported SourceImage.Discovery modules.acquire

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports} {o : Origin}
  {units ids : List graph.Unit} {todo tasks : List Step} {x : Step}

private theorem effect_word (step : Effect o l g n units todo x k h out ids tasks) :
    k.directive = l.directive := by
  cases step with
  | refused => rfl
  | deferred tag run =>
    obtain ⟨_,rfl⟩ := Loading.pending tag run
    rfl
  | fresh _ _ step => exact (fetch_fields step).2.2.2.1
  | @cached c _ _ _ _ _ _ _ _ _ _ _ _ _ _ step =>
    cases step with
    | over => rfl
    | paid _ _ charge _ edge =>
      obtain ⟨_,rfl,_⟩ := charge
      change Direct _ _ c.owner _ at edge
      generalize c.owner = owner at edge
      cases edge <;> rfl
  | @closed r _ _ _ _ _ _ _ _ charge _ save =>
    obtain ⟨_,rfl,_⟩ := charge
    cases save with
    | failed => rfl
    | saved _ _ edge =>
      generalize r.context.owner = owner at edge
      cases edge <;> rfl

private theorem journey_word (path : Journey 380 o l g n units tasks) :
    ∃ a, graph.Graph.property o.graph o.prelude.directive = .ok a ∧ l.directive = a.name := by
  induction path with
  | beginAt first =>
    cases first with
    | start _ _ _ _ _ _ _ found _ make _ _ _ _ _ => exact ⟨_,found,(loader_fields make).1⟩
  | advance _ _ _ _ _ _ _ step _ _ ih =>
    obtain ⟨a,found,same⟩ := ih
    exact ⟨a,found,(effect_word step).trans same⟩

private theorem acquired_word {t d profile ops policy inputs l g h p v}
    (stage : SourceImage.Initial t d ops g h p v)
    (call : katlang_kernel.acquire t d profile ops policy inputs = .ok l) :
    ∃ a, graph.Graph.property v p.directive = .ok a ∧
      l.deferred.settings.directive = a.name := by
  simp only [katlang_kernel.acquire,stage.first,stage.appended,stage.root,stage.install,
    diagnostics.Notices.blocked,bind_ok,uncurry_apply_pair] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨a,lookup,call⟩ := returned call
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,made,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨a,lookup,?_⟩
  rw [materialization.Deferred.new] at made
  obtain ⟨_,_,made⟩ := returned made
  obtain ⟨_,_,made⟩ := returned made
  obtain ⟨_,_,made⟩ := returned made
  cases Result.ok_injective made
  rfl

private theorem opened_settings {l : Loaded} {a old root}
    (call : katlang_kernel.begin l = .ok (a,old,root)) : a.deferred = l.deferred := by
  rw [katlang_kernel.begin] at call
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  iterate 6 obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  iterate 6 obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  rfl

private theorem retained_settings {d u : materialization.Deferred} {g s p}
    (call : materialization.Deferred.retain d g s p = .ok u) : u.settings = d.settings := by
  rw [materialization.Deferred.retain] at call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  rfl

private theorem passed_settings {l : Loaded} {b first staged : Analysis} {old root}
    (call : passes l = .ok b) (enter : katlang_kernel.begin l = .ok (first,old,root))
    (solve : resolve first root = .ok staged) :
    b.deferred.settings = staged.deferred.settings := by
  rw [passes] at call
  obtain ⟨⟨_,_,_⟩,start,call⟩ := returned call
  cases Result.ok_injective (enter.symm.trans start)
  obtain ⟨_,again,call⟩ := returned call
  cases Result.ok_injective (solve.symm.trans again)
  obtain ⟨⟨d,_⟩,choice,call⟩ := returned call
  have keep : d.settings = staged.deferred.settings := by
    split at choice
    · obtain ⟨_,_,named⟩ := returned choice
      obtain ⟨⟨_,_⟩,_,named⟩ := returned named
      obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective named)
      rfl
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective choice)
    rfl
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,classified,call⟩ := returned call
  obtain ⟨_,_,_,_,_,rfl,_⟩ := Applied.classified classified
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  change Configured.conclude _ = _ at call
  obtain ⟨_,ended,_⟩ := Configured.concluded _
  cases Result.ok_injective (call.symm.trans ended)
  exact keep

private theorem published_settings {a b : Analysis} (call : katlang_kernel.publish a = .ok b) :
    b.deferred.settings = a.deferred.settings := by
  rw [katlang_kernel.publish] at call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · cases root : a.root <;> rw [root] at call
    · cases Result.ok_injective call
      rfl
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · obtain ⟨_,record,call⟩ := returned call
      cases Result.ok_injective call
      rw [materialization.record_admission] at record
      obtain ⟨_,_,record⟩ := returned record
      cases Result.ok_injective record
      rfl
    cases Result.ok_injective call
    rfl
  cases Result.ok_injective call
  rfl

/-- The saved key still spells `load` in an accepted program. -/
theorem published_word {t cap profile ops policy table} {a : Analysis} {v}
    (fit : CallerTables.Fits ops (some table)) (legal : ¬Loading.Over t (some table))
    (call : with_modules t cap profile ops policy (some table) = .ok a)
    (verdict : a.admission = some v) :
    Words.Spells a.program.names a.deferred.settings.directive
      (.text (RustM2.Encoding.units "load")) := by
  obtain ⟨_,_,l,b,_,_,_,load,pass,ready,pub,root,_,_,_,check⟩ := Access.source_entry call verdict
  obtain ⟨_,_,_,_,same,_⟩ := Route.on_root pub ready root
  have clean : a.document.diagnostics.errors.val = 0 := by rw [same]; exact ready.1
  have read := (Route.entry call legal).1
  have word : Words.Spells l.program.names l.deferred.settings.directive
      (.text (RustM2.Encoding.units "load")) := by
    obtain ⟨single,_,live⟩ := Expansion.ParserJobs.source_documents
    obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
    cases Result.ok_injective (again.symm.trans read)
    obtain ⟨_,_,_,stage⟩ := SourceImage.initial first budget
      (SourceImage.sufficient (allocation_room read) fit)
    obtain ⟨_,_,c,slot,atEnd⟩ := single.single.recovery live fit legal read clean stage load
    dsimp only at atEnd
    obtain ⟨_,_,_,_,_,path,walking,_⟩ := atEnd
    obtain ⟨p,found,key⟩ := journey_word path
    obtain ⟨q,again,kept⟩ := acquired_word stage load
    cases Result.ok_injective (found.symm.trans again)
    have names : l.program.names = c.names := by
      simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at slot
      obtain ⟨_,_,slot⟩ := returned slot
      exact (congrArg (fun p : graph.Instance × graph.Graph => p.2.names)
        (Result.ok_injective slot)).symm
    rw [names,kept,← key]
    exact walking.spelling
  obtain ⟨_,first,_,_,staged,enter,solve,_,empty,_,_,rewrites,_⟩ := Access.inspected pass
  obtain ⟨_,_,_,trace,_⟩ := Applied.reported solve (Applied.initial_selection empty)
    (rewrites ▸ ready.2.2.2.2.2.1)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,keep,_⟩ := trace.stages
  have settings : a.deferred.settings = l.deferred.settings := by
    rw [published_settings pub,passed_settings pass enter solve,retained_settings keep]
    change first.deferred.settings = _
    rw [opened_settings enter]
  rw [(Access.admission_gate check).2.1,(Access.Placement.checked pass ready).names,settings]
  exact word

end RustM4.Configured.SourceEntering
