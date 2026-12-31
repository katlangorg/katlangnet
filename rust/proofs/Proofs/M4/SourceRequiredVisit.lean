import Proofs.M4.SourceRequiredGrowth
import Proofs.M4.SourceRequestLevels
import Proofs.M4.SourceCopyFunding

/-! Continuation after an initial request. Acquisition pays for
the preservation of the origin bound even when a load splices
a new expression in place. The caller still owes the load, its
layout when not cancelled and compilation on a clean result. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel modules.source materialization.copy SourceAdmission.SourceBranches
open Structural

def VisitRequest (a b : Analysis) (i : graph.Instance) (r : materialization.Request)
    (table : Inputs) : Prop :=
  ∀ c h, Copies.of b.program (alloc.vec.Vec.deref b.deferred.text)
    (one_root r.item.body) = .ok (c,h) →
  ∀ item d, materialization.copied b r.item = .ok (item,d) → d.program = h →
    Copies.body c r.item.body = .ok item.body →
    Copies.node c r.item.directive = .ok item.directive → Priced d →
    item.body.val = a.program.bodies.val.length →
    ∀ s, d.program.bodies.val[item.body.val]? = some s →
      (∀ names,
        let g := {d.program with names}
        (opened g item s).bodies.val[item.body.val]? = some {s with pending := false} ∧
        ∀ j : graph.Instance, j.val < a.program.bodies.val.length →
          (opened g item s).bodies.val[j.val]? = d.program.bodies.val[j.val]?) →
      ∃ m g notes, modules.acquire.require d.program d.deferred.settings table
          d.modules item d.reports = .ok (m,g,notes) ∧
        (m.cancelled = false → ∃ diagram, Layout g .Loaded diagram ∧
          .Body item.body ∈ diagram.nodes) ∧
        ∀ z, materialization.load d r item table = .ok z → z.program = g →
          z.modules = m → z.deferred = d.deferred → z.scopes = d.scopes → Priced z →
          z.reports.errors = 0#usize → m.missing = false → m.cancelled = false →
          z.meter.failure = none → z.meter = d.meter →
            ∃ u, materialization.compile z item r.place = .ok u ∧
              Prepared u a i (checkpoint b.modules r.item.owner) b.facts.spreads r item.body

theorem after_required {t cap profile ops policy table a b v i r}
    (call : with_modules t cap profile ops policy (some table) = .ok a)
    (verdict : a.admission = some v)
    (beginCall : materialization.begin a r = .ok b) (same : b.program = a.program)
    (visit : VisitRequest a b i r table) : AfterCopy a b i r table := by
  apply after_fresh call verdict beginCall same
  intro c h copy item d made program body node price index s read edit
  obtain ⟨m,g,notes,run,safe,later⟩ :=
    visit c h copy item d made program body node price index s read edit
  exact ⟨m,g,notes,run,safe,source_required_growth run,later⟩

end RustM4.Clauses

namespace RustM4.Configured

open Aeneas.Std katlang_kernel RustM3.Projection Clauses Clauses.CopyWalk SourceAdmission
  SourceAdmission.SourceBranches SourceAdmission.SourceBranches.Expansion

/-- The catalog and its address bound can be established once
per analysis before a caller chooses the arm to enter. -/
theorem requests_of_catalogs
    (ready : ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
      ¬Loading.Over t (some table) → ∀ a,
        with_modules t cap profile ops policy (some table) = .ok a →
        a.document.root ≠ none → a.admission = some .Admitted → a.modules.published = true →
        Admissible a → ∃ c : Catalog a.program (alloc.vec.Vec.deref a.deferred.text),
          Room a.program c.space ∧ ∀ i r, EnteredArm a i r → r.item.body = i →
            r.item.refused = none → i ∈ c.domain)
    (visit : ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
      ¬Loading.Over t (some table) → ∀ a,
        with_modules t cap profile ops policy (some table) = .ok a →
        a.document.root ≠ none → a.admission = some .Admitted → a.modules.published = true →
        Admissible a → ∀ i r, EnteredArm a i r → r.item.body = i → r.item.refused = none →
          ∀ b, materialization.begin a r = .ok b →
            Origin a.document i b → b.program = a.program → b.modules = a.modules →
            b.deferred = a.deferred → b.facts = a.facts →
            Reporting.Summary b.reports [] [] a.document.diagnostics.capacity.val →
            Ownership.Aligned b.reports.imports → b.reports.imports.entries.val.length ≤ 4 →
              VisitRequest a b i r table) :
    RequestWork := by
  intro t cap profile ops policy table fit legal a call root admitted pub ok i r arm body fresh
    b start origin program modules deferred facts summary imports count
  obtain ⟨c,room,inside⟩ := ready _ _ _ _ _ _ fit legal _ call root admitted pub ok
  have mem := inside i r arm body fresh
  refine ⟨Catalog.begin_copy (c := c) (r := r) (by rwa [body]) room program deferred,?_⟩
  exact after_required call admitted start program (visit _ _ _ _ _ _ fit legal _ call root
    admitted pub ok i r arm body fresh b start origin program modules deferred facts summary imports count)

end RustM4.Configured
