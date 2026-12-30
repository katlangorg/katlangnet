import Proofs.M4.ImportLaunch
import Proofs.M4.ImportLoop
import Proofs.M4.IdleSource

/-! Rejoin acquisition at the real end of the load walk. Use the
original submitted region for import addresses. The final recovery
slot is fresh even after appending the last imported document. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

structure Done (base : graph.Graph) (region : lower.Region) (d : raw.Document)
    (profile : reader.Profile) (p : prelude.Prelude) (ops : Slice prelude.Operation)
    (table : modules.source.Inputs) (m : modules.source.Modules) (g : graph.Graph) : Prop where
  files : ∃ units, Files table.resources.val d.diagnostics.capacity profile base m g units
  imports : Imports m region d
  native : Catalogue g p ops
  ready : Lowering.Prepared g 1

variable {g h v : graph.Graph} {d : raw.Document} {p : prelude.Prelude}
  {t : Slice U16} {ops : Slice prelude.Operation} {table : modules.source.Inputs}
  {profile : reader.Profile}

def settings (t : Slice U16) (d : raw.Document) (profile : reader.Profile)
    (key : graph.Name) : Settings :=
  ⟨Slice.len t,key,d.diagnostics.errors != 0#usize,d.diagnostics.capacity,profile⟩

theorem finish (stage : Initial t d ops g h p v) (policy : budget.Policy)
    (walk : ∀ a n, graph.Graph.property v p.directive = .ok a →
      reports.Reports.new d.diagnostics = .ok n →
      ∃ m b out, modules.acquire.load v d.root p (settings t d profile a.name)
        (some table) n = .ok (m,b,out) ∧
        Done v (Lowering.baseOf 0#usize g) d profile p ops table m b) :
    ∃ l, katlang_kernel.acquire t d profile ops policy (some table) = .ok l ∧
      Acquired t d profile ops (some table) l := by
  obtain ⟨prior,before,_⟩ := HostRules.Cost.measure h
  obtain ⟨size,after,_⟩ := HostRules.Cost.measure v
  obtain ⟨base,around⟩ : ∃ b, budget.Size.without size prior = .ok b := by
    simp only [budget.Size.without,lift,bind_ok]
    exact ⟨_,rfl⟩
  obtain ⟨notices,created⟩ : ∃ n, reports.Reports.new d.diagnostics = .ok n := by
    simp only [reports.Reports.new,lift,scope.Index.new,catalog.Catalog.new,bind_ok]
    exact ⟨_,rfl⟩
  obtain ⟨prop,found⟩ := Configured.directive stage.catalogue
  obtain ⟨m,b,out,load,done⟩ := walk prop notices found created
  have space : b.bodies.val.length < Usize.max := done.ready.space.bodies
  obtain ⟨i,u,push,pos,kept⟩ := Configured.recovery space
  have names : u.names = b.names := by
    obtain ⟨_,run,_⟩ := Lowering.slot b .Inferred space
    cases Result.ok_injective (run.symm.trans push)
    rfl
  obtain ⟨defer,make,addr⟩ :=
    Configured.deferred_address (settings t d profile prop.name) policy i p base
  unfold settings at load make
  simp only [katlang_kernel.acquire,stage.first,stage.appended,stage.root,before,stage.install,
    after,around,created,found,diagnostics.Notices.blocked,load,push,make,bind_ok,uncurry_apply_pair]
  obtain ⟨units,files⟩ := done.files
  refine ⟨_,rfl,g,h,v,b,units,stage.first,stage.appended,rfl,rfl,stage.linked.members,
    stage.install,stage.ready.holds,stage.catalogue,files.history,files.requests,files.parsed,
    done.imports,fun _ _ entry => files.member_iff entry,files.unique,?_,?_,kept,
    done.native.later kept,?_⟩
  · change graph.Graph.slot b .Inferred = .ok (defer.recovery,u)
    rwa [addr]
  · change defer.recovery.val = _
    rwa [addr]
  change Words.Identifies u.names
  rw [names]
  exact done.ready.indexed.identifies

end RustM4.SourceImage.Imported
