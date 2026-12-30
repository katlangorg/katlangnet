import Proofs.M4.SourceBranchStart
import Proofs.M4.MeterSource

/-! Recover the exact graph passed to the loader, before allocation
of the recovery body. Without an input table the unavailable-module
scan leaves this graph unchanged. Only the supplied-table path needs
a proof about the loader's queue. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage

def Supplied : Prop :=
  ∀ t cap profile ops table, CallerTables.Fits ops (some table) →
    ¬ Loading.Over t (some table) →
    ∀ d, parser.parse t cap profile = .ok d → d.diagnostics.errors.val = 0 →
    ∀ g h p v, Initial t d ops g h p v → Guarded v →
    ∀ a n, graph.Graph.property v p.directive = .ok a →
      reports.Reports.new d.diagnostics = .ok n →
    ∀ m b out, modules.acquire.load v d.root p
        ⟨Slice.len t,a.name,d.diagnostics.errors != 0#usize,d.diagnostics.capacity,profile⟩
        (some table) n = .ok (m,b,out) →
      Guarded b

theorem on_acquire {t cap profile ops policy inputs d l}
    (supplied : Supplied) (fit : CallerTables.Fits ops inputs)
    (legal : ¬ Loading.Over t inputs)
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (call : katlang_kernel.acquire t d profile ops policy inputs = .ok l) :
    Guarded l.program := by
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage⟩ := SourceImage.initial first budget
    (SourceImage.sufficient (allocation_room read) fit)
  have old := initial read stage
  simp only [katlang_kernel.acquire,stage.first,stage.appended,stage.root,stage.install,
    diagnostics.Notices.blocked,bind_ok,uncurry_apply_pair] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨n,reports,call⟩ := returned call
  obtain ⟨a,lookup,call⟩ := returned call
  obtain ⟨⟨m,b,out⟩,walk,call⟩ := returned call
  obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  apply Guarded.recovery _ slot
  cases inputs with
  | none =>
    simp only [modules.acquire.load,modules.source.Modules.new,bind_ok] at walk
    obtain ⟨⟨_,_⟩,_,walk⟩ := returned walk
    obtain ⟨_,rest⟩ := Prod.mk.inj (Result.ok_injective walk)
    obtain ⟨rfl,_⟩ := Prod.mk.inj rest
    exact old
  | some table =>
    exact supplied t cap profile ops table fit legal d read clean _ _ _ _ stage old
      a n lookup reports m b out walk

end RustM4.SourceAdmission.SourceBranches
