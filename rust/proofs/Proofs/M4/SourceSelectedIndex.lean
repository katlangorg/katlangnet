import Proofs.M4.SourceCopyNames
import Proofs.M4.SourceRestoredRegistry
import Proofs.M4.SourceRestartNames
import Proofs.M4.SourceImportRoom
import Proofs.M4.SourceRequireQueue

/-! Selection starts from the published sources. The graph copy
keeps the name table, so registration can reuse the previous
spelling identities. Restore the cache with no active file and
retain the import history for the nonzero joining case. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage modules.acquire modules.source

structure SelectedIndex (table : Inputs) (k : Loader) (names : graph.Names) : Prop where
  registry : Registry table k
  targets : Resources.Complete names k.targets table.resources.val
  cycles : CycleRoom k.state
  slots : ∀ c xs, SourceLoadSlots.Aligned table.resources.val.length k (Loading.visits c xs)

variable {table : Inputs} {m : Modules} {g : graph.Graph} {l k : Loader}
    {settings : Settings} {names : graph.Names} {owner : graph.Unit}

private theorem selected_index (built : Resources.Built g settings table l names)
    (room : CycleRoom m) (size : k.cached.val.length = table.resources.val.length)
    (shape : k = {l with
        cached := k.cached
        joining := owner
        state := {m with missing := false, cancelled := false, published := false}})
    (files : Registry table k) : SelectedIndex table k names := by
  have act : k.active = l.active := (congrArg Loader.active shape :)
  have keys : k.targets = l.targets := (congrArg Loader.targets shape :)
  have sources : k.state.sources = m.sources := congrArg (fun x => x.state.sources) shape
  have events : k.state.splices = m.splices := congrArg (fun x => x.state.splices) shape
  refine ⟨files,by rw [keys]; exact built.targets,room.move sources events,?_⟩
  intro c xs
  obtain ⟨active,_,once,used,_⟩ := source_initial_slots built c xs
  refine ⟨by rw [act]; exact active,size,once,by rw [act]; exact used,?_⟩
  intro i mem
  have on := (used i).mp mem
  rw [built.active] at on
  exact False.elim (Bool.false_ne_true
    (List.mem_replicate.mp (List.mem_of_getElem? on)).2.symm)

theorem OneDocument.selected_start (one : OneDocument) (live : LiveDeclarations)
    {t cap profile ops policy a v} {b d : Analysis} {item next : PendingBody}
    (fit : CallerTables.Fits ops (some table))
    (call : with_modules t cap profile ops policy (some table) = .ok a)
    (verdict : a.admission = some v)
    (same : b.program = a.program) (unchanged : b.modules = a.modules)
    (copy : materialization.copied b item = .ok (next,d)) :
    ∃ l n k, Loader.new d.program d.deferred.settings table = .ok (l,{d.program with names := n}) ∧
      Resources.Built d.program d.deferred.settings table l n ∧
      Loader.restore l d.modules next.owner = .ok k ∧
      k = {l with
        cached := k.cached
        joining := next.owner
        state := {d.modules with missing := false, cancelled := false, published := false}} ∧
      SelectedIndex table k n := by
  obtain ⟨names,state,_⟩ := Clauses.source_copy_names copy
  rw [same] at names
  rw [unchanged] at state
  have prior : PriorRegistry table d.modules d.program.names := by
    rw [names,state]
    exact one.published_registry live fit call verdict
  have cycles : CycleRoom d.modules := by
    rw [state]
    exact one.published_imports live fit call verdict
  obtain ⟨valid,room⟩ := one.published_names live fit call verdict
  rw [←names] at valid room
  obtain ⟨l,n,k,start,built,restore,size,shape,files⟩ :=
    prior.restored d.deferred.settings next.owner valid room.le
  exact ⟨l,n,k,start,built,restore,shape,selected_index built cycles size shape files⟩

/-- The selected visit plan starts with the restored cache. Discovery
must still return the actual sites, and the plan must handle both
normal termination and cancellation. -/
theorem OneDocument.selected_required (one : OneDocument) (live : LiveDeclarations)
    {t cap profile ops policy a v} {b d : Analysis} {item next : PendingBody}
    (fit : CallerTables.Fits ops (some table))
    (call : with_modules t cap profile ops policy (some table) = .ok a)
    (verdict : a.admission = some v)
    (same : b.program = a.program) (unchanged : b.modules = a.modules)
    (copy : materialization.copied b item = .ok (next,d))
    {body : graph.Algorithm} {post : Imported.Post}
    (read : d.program.bodies.val[next.body.val]? = some body)
    (plan : ∀ l n k, Loader.new d.program d.deferred.settings table =
        .ok (l,{d.program with names := n}) →
      Resources.Built d.program d.deferred.settings table l n →
      Loader.restore l d.modules next.owner = .ok k →
      k = {l with
        cached := k.cached
        joining := next.owner
        state := {d.modules with missing := false, cancelled := false, published := false}} →
      SelectedIndex table k n →
      ∃ loads P, modules.discover.sites (opened {d.program with names := n} next body)
          k.directive (selected_sites next) = .ok loads ∧
        Imported.Plan table post k (opened {d.program with names := n} next body) d.reports
          (Loading.visits (selected_context next) loads.val) P) :
    ∃ m h out, modules.acquire.require d.program d.deferred.settings table d.modules next
      d.reports = .ok (m,h,out) ∧ post m h := by
  obtain ⟨l,n,k,start,built,restore,shape,compiled⟩ :=
    one.selected_start live fit call verdict same unchanged copy
  obtain ⟨_,_,scan,steps⟩ := plan l n k start built restore shape compiled
  exact queue_required start restore (congrArg Loader.work shape :) read scan steps

end RustM4.SourceAdmission.SourceBranches
