import Proofs.M4.SourceLoadEntry
import Proofs.M4.SourceLoadCounts

/-! The invariant needed at return, including an interruption after
the loader has popped one task. The graph reserve keeps a recovery
slot even when no aggregate or request capacity remains. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

structure Origin where
  graph : graph.Graph
  region : lower.Region
  doc : raw.Document
  profile : reader.Profile
  prelude : katlang_kernel.prelude.Prelude
  ops : Slice katlang_kernel.prelude.Operation
  table : modules.source.Inputs

structure LoadedSoFar (price : Nat) (o : Origin) (l : Loader) (g : graph.Graph)
    (units : List graph.Unit) (todo : List Step) : Prop where
  state : Linked price o.table o.graph l g units todo
  booked : Booked price l todo
  journal : Journal o.region o.doc l.state
  native : Catalogue g o.prelude o.ops
  fixed : l.capacity = o.doc.diagnostics.capacity ∧ l.profile = o.profile
  targets : Resources.Complete g.names l.targets o.table.resources.val
  joining : l.joining = 0#usize

def Origin.result (o : Origin) (m : modules.source.Modules) (g : graph.Graph) : Prop :=
  Done o.graph o.region o.doc o.profile o.prelude o.ops o.table m g ∧ Guarded g

variable {price : Nat} {o : Origin} {l : Loader} {g : graph.Graph} {units : List graph.Unit}
    {todo : List Step}

theorem LoadedSoFar.result (a : LoadedSoFar price o l g units todo) : o.result l.state g := by
  refine ⟨⟨⟨units,?_⟩,a.journal.complete a.state.saved,a.native,
    a.state.reserve.graph.graph.restrict ?_⟩,a.state.branches⟩
  · rw [←a.fixed.1,←a.fixed.2]
    exact a.state.files
  unfold spare
  omega

private theorem loader_settings {v h : graph.Graph} {cfg : Settings} {table : modules.source.Inputs}
    (call : Loader.new v cfg table = .ok (l,h)) :
    l.capacity = cfg.capacity ∧ l.profile = cfg.profile ∧ l.joining = 0#usize := by
  rw [Loader.new] at call
  obtain ⟨_,_,call⟩ := returned call
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_,_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  simp only [walk.Pending.new,modules.source.Modules.new,bind_ok] at call
  cases Result.ok_injective call
  exact ⟨rfl,rfl,rfl⟩

theorem LoadedSoFar.start {t : Slice U16} {key : graph.Name} {names : graph.Names}
    (native : Catalogue o.graph o.prelude o.ops)
    (call : Loader.new o.graph (settings t o.doc o.profile key) o.table =
      .ok (l,{o.graph with names}))
    (built : Resources.Built o.graph (settings t o.doc o.profile key) o.table l names)
    (ready : Linked price o.table o.graph l {o.graph with names} [] todo) :
    LoadedSoFar price o l {o.graph with names} [] todo := by
  obtain ⟨cap,profile,zero⟩ := loader_settings call
  have keep : Preserved o.graph {o.graph with names} :=
    ⟨Lowering.Keeps.refl _,Lowering.Keeps.refl _,Lowering.Keeps.refl _,Lowering.Keeps.refl _,
      Lowering.Keeps.refl _,Lowering.Keeps.refl _,built.names,rfl⟩
  exact ⟨ready,Booked.start built ready.reserve,Journal.empty built.sources built.splices,
    native.later keep,⟨cap,profile⟩,built.targets,zero⟩

/-- Neither the final result nor this invariant observes the physical
stack. Next still requires Stack on the actual popped tail. -/
theorem LoadedSoFar.work (a : LoadedSoFar price o l g units todo) (w : walk.Pending Step) :
    LoadedSoFar price o {l with work := w} g units todo :=
  ⟨⟨a.state.files,a.state.saved,⟨a.state.reserve.graph,a.state.reserve.stack⟩,
    a.state.branches,a.state.queued,a.state.aligned⟩,
    ⟨a.booked.count,a.booked.size,a.booked.requests,a.booked.space⟩,a.journal,a.native,
    a.fixed,a.targets,a.joining⟩

end RustM4.SourceAdmission.SourceBranches
