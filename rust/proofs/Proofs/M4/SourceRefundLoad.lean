import Proofs.M4.SourceClauseLoad
import Proofs.M4.SourceResumeCopy

/-! Selection starts with the existing scopes. Acquisition can
grow the graph, cancel, or report a structural refusal, but it does
not enter a copied body. If that handle is beyond the old levels
then even a refund that changes the module table skips renewal. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel modules.source RustM2 Structural

variable {a b d : Analysis} {r : materialization.Request}
  {table : Inputs} {item : PendingBody} {i : graph.Instance}

theorem begin_scopes (run : materialization.begin a r = .ok b) :
    b.scopes = a.scopes := by
  rw [materialization.begin] at run
  iterate 4 obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
    rfl
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  rfl

private theorem load_scopes (run : materialization.load d r item table = .ok b) :
    b.scopes = d.scopes := by
  rw [materialization.load] at run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    rfl
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; rfl
  | some =>
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    rfl

theorem refund_before_entry (unused : b.scopes.levels.val.length ≤ i.val)
    (mark : Attempt) (spreads : Bool) : Refundable b mark spreads i := by
  intro m _ n _ entered
  change scope.Scopes.entered b.scopes i = .ok true at entered
  rw [scope.Scopes.entered,fetch,deref_val,bind_ok,List.getElem?_eq_none unused] at entered
  cases Result.ok_injective entered

/-- Only a clean load needs compilation. Its new origins are
unchanged and the price bound follows from graph growth. -/
theorem acquired_copy {m : Modules} {g : graph.Graph} {notes : reports.Reports}
    (prior : Priced d) (unused : d.scopes.levels.val.length ≤ item.body.val)
    (call : modules.acquire.require d.program d.deferred.settings table d.modules item
      d.reports = .ok (m,g,notes))
    (safe : m.cancelled = false → ∃ diagram, Layout g .Loaded diagram ∧ .Body item.body ∈ diagram.nodes)
    (size : d.program.nodes.val.length ≤ g.nodes.val.length)
    (later : ∀ z, materialization.load d r item table = .ok z → z.program = g →
      z.modules = m → z.deferred = d.deferred → z.scopes = d.scopes → Priced z →
      z.reports.errors = 0#usize → m.missing = false → m.cancelled = false →
      z.meter.failure = none → z.meter = d.meter →
        ∃ u, materialization.compile z item r.place = .ok u ∧
          Prepared u a i (checkpoint b.modules r.item.owner) b.facts.spreads r item.body) :
    ∃ z, materialization.load d r item table = .ok z ∧
      (z.reports.errors = 0#usize → z.provisional = false → z.meter.failure = none →
        ∃ u, materialization.compile z item r.place = .ok u ∧
          Prepared u a i (checkpoint b.modules r.item.owner) b.facts.spreads r item.body) ∧
      (¬(z.reports.errors = 0#usize ∧ z.provisional = false ∧ z.meter.failure = none) →
        Refundable z (checkpoint b.modules r.item.owner) b.facts.spreads item.body) := by
  obtain ⟨z,run,eq,modules,keep,missing,paid⟩ := clause_loaded call safe r
  have scopes := load_scopes run
  refine ⟨z,run,?_,fun _ => refund_before_entry (by rw [scopes];exact unused) _ _⟩
  intro no complete clean
  obtain ⟨live,meter⟩ := paid clean
  have price : Priced z := prior.later (by rw [keep]) (by rwa [eq])
  exact later z run eq modules keep scopes price no (missing.symm.trans complete) live clean meter

end RustM4.Clauses
