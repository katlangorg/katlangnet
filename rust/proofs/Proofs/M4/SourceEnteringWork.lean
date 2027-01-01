import Proofs.M4.SourceEnteringPaid

/-! What a request for one clause still needs once its modules are loaded: only the
passes over the loaded clause. The copy is paid by the catalog of the whole loaded
program, and the load is a separate statement, so a change of `select` or of
`compile` touches one of them. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel RustM3.Projection Clauses Clauses.CopyWalk
open SourceAdmission SourceAdmission.SourceBranches SourceAdmission.SourceBranches.Expansion

/-- What the passes over the loaded clause still owe. -/
def Compiled : Prop := ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
  ¬Loading.Over t (some table) → ∀ a,
    with_modules t cap profile ops policy (some table) = .ok a →
    a.document.root ≠ none → a.admission = some .Admitted → a.modules.published = true →
    Admissible a → ∀ i r, EnteredArm a i r → r.item.body = i → r.item.refused = none →
      ∀ b, materialization.begin a r = .ok b →
      ∀ item d, materialization.copied b r.item = .ok (item,d) →
      ∀ z, materialization.load d r item table = .ok z →
        z.reports.errors = 0#usize → z.provisional = false → z.meter.failure = none →
          ∃ u, materialization.compile z item r.place = .ok u ∧
            Prepared u a i (checkpoint b.modules r.item.owner) b.facts.spreads r item.body

/-- The second load returns. If it was not cancelled, its graph has a finite layout with the
clause. -/
def Required : Prop := ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
  ¬Loading.Over t (some table) → ∀ a,
    with_modules t cap profile ops policy (some table) = .ok a →
    a.document.root ≠ none → a.admission = some .Admitted → a.modules.published = true →
    Admissible a → ∀ i r, EnteredArm a i r → r.item.body = i → r.item.refused = none →
      ∀ b, materialization.begin a r = .ok b →
      ∀ item d, materialization.copied b r.item = .ok (item,d) →
        ∃ m g notes, modules.acquire.require d.program d.deferred.settings table d.modules item
            d.reports = .ok (m,g,notes) ∧
          (m.cancelled = false → ∃ diagram, Structural.Layout g .Loaded diagram ∧
            .Body item.body ∈ diagram.nodes)

private theorem provisional {d z : Analysis} {r : materialization.Request}
    {item : modules.source.PendingBody} {table : modules.source.Inputs}
    (call : materialization.load d r item table = .ok z) :
    z.provisional = z.modules.missing := by
  unfold materialization.load at call
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none =>
    cases Result.ok_injective call
    rfl
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl

/-- A request that is admitted runs, if its second load returns and its passes do. -/
theorem request_work (room : Roomy) (loads : Required) (compile : Compiled) : RequestWork := by
  intro t cap profile ops policy table fit legal a call root admitted pub ok i r arm body fresh
    b start origin program modules deferred facts summary imports count
  obtain ⟨l,load,saved,v,get,wait⟩ := Headers.entered call admitted arm
  obtain ⟨c,inside,space⟩ := source_request_paid room _ _ _ _ _ _ fit legal _ call root admitted
    pub ok i r arm body fresh l load v get wait
  have read := (Route.entry call legal).1
  obtain ⟨_,_,_,x,_,_,_,again,run,_,pub',root',_⟩ := Access.source_entry call admitted
  cases Result.ok_injective (again.symm.trans load)
  have same : x.document = a.document := by
    obtain ⟨_,_,_,_,eq,_⟩ := Route.on_root pub' ‹_› root'
    rw [eq]
  have prior : ∀ b, passes l = .ok b → Eligible b → Tables l.program b.program := by
    intro b pass yes
    cases Result.ok_injective (run.symm.trans pass)
    exact source_request_tables _ _ _ _ _ _ _ _ fit legal (by rw [same]; exact read)
      (by rw [same]; exact load) pass yes
  obtain ⟨current,tables⟩ := published_tables call admitted load prior
  refine ⟨Catalog.begin_copy (r := r) (c := c.transport current tables) ?_ ?_ program deferred,?_⟩
  · rw [body]
    exact inside
  · rw [Catalog.transport_space]
    exact space
  apply after_required call admitted start program
  intro _ _ _ item d made _ _ _ _ _ _ _ _
  obtain ⟨m,g,notes,run,layout⟩ := loads _ _ _ _ _ _ fit legal _ call root admitted pub ok i r arm
    body fresh b start item d made
  refine ⟨m,g,notes,run,layout,?_⟩
  intro z loaded _ state _ _ _ clean full _ fuel _
  exact compile _ _ _ _ _ _ fit legal _ call root admitted pub ok i r arm body fresh b start item d
    made z loaded clean (by rw [provisional loaded,state]; exact full) fuel

end RustM4.Configured.SourceEntering
