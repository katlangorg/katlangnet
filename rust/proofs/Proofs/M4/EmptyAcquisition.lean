import Proofs.M4.NoSyntax
import Proofs.M4.InitialCharge

/-! Enter acquisition with no syntax and no module table. The caller
may still supply arbitrary native operations within the address bound.
Recovery appends one body after the two namespaces have been built. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel Lowering SourceImage

theorem recovery {g : graph.Graph} (space : g.bodies.val.length < Usize.max) :
    ∃ i h, graph.Graph.slot g .Inferred = .ok (i,h) ∧ i.val = g.bodies.val.length ∧
      Preserved g h := by
  obtain ⟨v,push,eq⟩ := slot g .Inferred space
  exact ⟨_,_,push,by simp,Keeps.refl _,Keeps.refl _,Keeps.append _ eq,Keeps.refl _,
    Keeps.refl _,Keeps.refl _,Words.Embeds.refl _,rfl⟩

theorem deferred_address (settings : modules.acquire.Settings) (policy : budget.Policy)
    (i : graph.Instance) (p : prelude.Prelude) (base : budget.Size) :
    ∃ d, materialization.Deferred.new settings policy i p base = .ok d ∧ d.recovery = i := by
  simp only [materialization.Deferred.new,structure.solve.Layers.new,structure.Facts.empty,
    structure.opens.Offers.new,admission.history.History.new,admission.written.Shapes.new,
    materialization.copy.Origins.new,scope.Index.new,catalog.Catalog.new,bind_ok]
  exact ⟨_,rfl,rfl⟩

theorem inactive {t : Slice U16} {d : raw.Document} {ops : Slice prelude.Operation}
    {g h : graph.Graph} {r : lower.Region}
    (init : graph.Graph.empty = .ok g) (lowered : lower.append 0#usize t d g = .ok (r,h))
    (noRoot : d.root = none) (room : Prepared h (358 + Allocation.cost ops.val + 1))
    (blank : Reserved h) (profile : reader.Profile) (policy : budget.Policy) :
    ∃ l, acquire t d profile ops policy none = .ok l ∧
      l.root = none ∧ l.modules.missing = false ∧ l.modules.cancelled = false ∧
      Catalogue l.program l.prelude ops ∧ Reserved l.program := by
  obtain ⟨prior,before,_⟩ := HostRules.Cost.measure h
  obtain ⟨p,v,install,ready,cat⟩ := Allocation.catalogue ops room blank
  obtain ⟨size,after,_⟩ := HostRules.Cost.measure v
  obtain ⟨base,around⟩ : ∃ b, budget.Size.without size prior = .ok b := by
    simp only [budget.Size.without,lift,bind_ok]
    exact ⟨_,rfl⟩
  obtain ⟨initial,created⟩ : ∃ n, reports.Reports.new d.diagnostics = .ok n := by
    simp only [reports.Reports.new,lift,scope.Index.new,catalog.Catalog.new,bind_ok]
    exact ⟨_,rfl⟩
  obtain ⟨prop,found⟩ := directive cat
  obtain ⟨i,u,slot,_,kept⟩ := recovery (g := v) (by have := ready.room.space.bodies;omega)
  obtain ⟨_,done,_⟩ := deferred_address ⟨Slice.len t,prop.name,d.diagnostics.errors != 0#usize,
    d.diagnostics.capacity,profile⟩ policy i p base
  simp only [acquire,init,lowered,lower.root,noRoot,before,install,after,around,created,found,
    diagnostics.Notices.blocked,modules.acquire.load,modules.source.Modules.new,absent cat initial,
    slot,done,bind_ok,uncurry_apply_pair]
  exact ⟨_,rfl,rfl,rfl,rfl,cat.later kept,kept.reserved (ready.holds.reserved blank)⟩

end RustM4.Configured
