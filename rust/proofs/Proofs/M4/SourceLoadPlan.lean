import Proofs.M4.SourceLoadEntry

/-! The acquisition witness and the later branch check use the same
plan. The walk itself does not read the policy. The recovery step in
finish uses the actual caller policy. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery

variable {price : Nat} (allocation : Rate price) (cost : ScanRate price)
    (limit : ∀ table, Imported.Fits price table) (origin : SeparatedRoot)
    (progress : WalkPlan price)

include allocation cost limit origin progress

theorem supplied_of_plan : Supplied := by
  intro t cap profile ops table fit legal d read clean g h p v stage ok a n found reports m b out call
  obtain ⟨_,_,_,run,_,after⟩ :=
    execute_from_root allocation cost limit origin progress fit legal read clean stage ok
      ⟨budget.MAX_BYTES,none⟩ found reports
  obtain ⟨_,eq⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans call))
  cases (Prod.mk.inj eq).1
  exact after

theorem acquire_of_plan {t cap profile ops table d} (fit : CallerTables.Fits ops (some table))
    (legal : ¬Loading.Over t (some table))
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (policy : budget.Policy) :
    ∃ l, katlang_kernel.acquire t d profile ops policy (some table) = .ok l ∧
      Acquired t d profile ops (some table) l ∧ Guarded l.program := by
  obtain ⟨g,h,p,v,stage,_⟩ := launch read clean legal allocation (limit table) fit
  have ok := initial read stage
  have walk : ∀ a n, graph.Graph.property v p.directive = .ok a →
      reports.Reports.new d.diagnostics = .ok n →
      ∃ m b out, modules.acquire.load v d.root p (settings t d profile a.name) (some table) n =
        .ok (m,b,out) ∧ Done v (Lowering.baseOf 0#usize g) d profile p ops table m b := by
    intro a n found reports
    obtain ⟨m,b,out,run,done,_⟩ :=
      execute_from_root allocation cost limit origin progress fit legal read clean stage ok
        policy found reports
    exact ⟨m,b,out,run,done⟩
  obtain ⟨l,call,acquired⟩ := Imported.finish stage policy walk
  exact ⟨l,call,acquired,on_acquire (supplied_of_plan allocation cost limit origin progress)
    fit legal read clean call⟩

end RustM4.SourceAdmission.SourceBranches
