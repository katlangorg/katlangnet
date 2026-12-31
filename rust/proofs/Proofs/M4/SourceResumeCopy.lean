import Proofs.M4.SourceCopySpace
import Proofs.M4.SourceInitialOrigins
import Proofs.M4.SourceHearing
import Proofs.M4.SourceClauseSelect

/-! On initial selection the snapshot has the fresh origin tables
of the original analysis. The returned copy then pays for its own
origin records. Only the copying operation and the later passes
need progress arguments for this request. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel modules.source materialization.copy Configured

variable {a b d : Analysis} {i : graph.Instance} {r : materialization.Request}
  {table : Inputs} {item : PendingBody}

theorem fresh_origins {t cap profile ops policy inputs}
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (regular : ¬Loading.Over t inputs) (same : b.deferred = a.deferred) : Priced b := by
  obtain ⟨ok,left,right⟩ := recorded_new (source_initial_origins call regular)
  constructor
  · rw [same]
    exact ok
  · rw [same,left]
    exact Nat.zero_le _
  rw [same,right]
  exact Nat.zero_le _

/-- Only the copy addresses of the request change at this stage.
The loader still sees the same settings, modules and report sink. -/
theorem copy_frame (call : materialization.copied b r.item = .ok (item,d)) :
    item = {r.item with body := item.body, directive := item.directive} ∧
    d = {b with
      deferred := {b.deferred with origins := d.deferred.origins}
      program := d.program} := by
  rw [materialization.copied] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  iterate 3 obtain ⟨_,_,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ⟨rfl,rfl⟩

def AfterCopy (a b : Analysis) (i : graph.Instance) (r : materialization.Request)
    (table : Inputs) :=
  ∀ c g, Copies.of b.program (alloc.vec.Vec.deref b.deferred.text) (one_root r.item.body) =
      .ok (c,g) →
    ∀ item d, materialization.copied b r.item = .ok (item,d) → d.program = g →
      Copies.body c r.item.body = .ok item.body →
      Copies.node c r.item.directive = .ok item.directive →
      item = {r.item with body := item.body, directive := item.directive} →
      d = {b with
        deferred := {b.deferred with origins := d.deferred.origins}
        program := d.program} → Priced d →
    ∃ z, materialization.load d r item table = .ok z ∧
      (z.reports.errors = 0#usize → z.provisional = false → z.meter.failure = none →
        ∃ u, materialization.compile z item r.place = .ok u ∧
          Prepared u a i (checkpoint b.modules r.item.owner) b.facts.spreads r item.body) ∧
      (¬(z.reports.errors = 0#usize ∧ z.provisional = false ∧ z.meter.failure = none) →
        Refundable z (checkpoint b.modules r.item.owner) b.facts.spreads item.body)

theorem resume_of_copy (origin : Origin a.document i b)
    (priced : Priced b) (ready : CopyReturns b (one_root r.item.body))
    (later : AfterCopy a b i r table) : Resume (fun z => Views a z i) r table b := by
  obtain ⟨c,g,run⟩ := ready
  obtain ⟨next,d,copy,eq,body,node,space⟩ := priced.copied (item := r.item) run
  obtain ⟨same,frame⟩ := copy_frame (r := r) copy
  obtain ⟨z,load,compile,early⟩ := later c g run next d copy eq body node same frame space
  exact resume_after_load origin copy load compile early

end RustM4.Clauses

namespace RustM4.Configured

open Aeneas.Std katlang_kernel RustM3.Projection Clauses SourceAdmission
  SourceAdmission.SourceBranches SourceAdmission.SourceBranches.Expansion

def RequestWork : Prop :=
  ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
    ¬Loading.Over t (some table) → ∀ a,
      with_modules t cap profile ops policy (some table) = .ok a →
      a.document.root ≠ none → a.admission = some .Admitted → a.modules.published = true →
      Admissible a → ∀ i r, EnteredArm a i r → r.item.body = i → r.item.refused = none →
        ∀ b, materialization.begin a r = .ok b →
          Origin a.document i b → b.program = a.program → b.modules = a.modules →
          b.deferred = a.deferred → b.facts = a.facts →
          Reporting.Summary b.reports [] [] a.document.diagnostics.capacity.val →
          Ownership.Aligned b.reports.imports → b.reports.imports.entries.val.length ≤ 4 →
            CopyReturns b (one_root r.item.body) ∧ AfterCopy a b i r table

theorem resumptions_of_requests (work : RequestWork) : Resumptions := by
  intro t cap profile ops policy table fit legal a call root admitted pub ok i r arm body fresh
    b beginCall origin program modules deferred facts summary imports count
  obtain ⟨ready,later⟩ := work _ _ _ _ _ _ fit legal _ call root admitted pub ok i r arm body
    fresh b beginCall origin program modules deferred facts summary imports count
  exact resume_of_copy origin (fresh_origins call legal deferred) ready later

end RustM4.Configured
