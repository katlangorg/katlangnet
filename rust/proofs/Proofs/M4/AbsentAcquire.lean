import Proofs.M4.AbsentStart
import Proofs.M4.MeterSource

/-! Wire the progress theorem into acquisition with a missing
module table. The graph at the scan is exactly the one returned
by the prelude constructor. Only a recovery body is added later. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 modules

variable {g : graph.Graph} {s u : Walk} {xs ys : List Visit} {x : Visit}
  {i : Usize} {n : graph.Node} {b : graph.Instance} {o : Option graph.Node}

open SourceImage

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {h v : graph.Graph} {p : prelude.Prelude} {profile : reader.Profile} {policy : budget.Policy}

def Acquires (t : RustM3.Units) (d : raw.Document) (ops : Slice prelude.Operation)
    (profile : reader.Profile) (policy : budget.Policy) :=
  ∃ l r, katlang_kernel.acquire t d profile ops policy none = .ok l ∧
    Acquired t d profile ops none l ∧ reports.Reports.new d.diagnostics = .ok r ∧
    notified r false (l.modules.missing,l.initial)

theorem loaded (stage : Initial t d ops g h p v) (safe : Readable v) (limit : Fits v)
    (profile : reader.Profile) (policy : budget.Policy) :
    ∃ l r, katlang_kernel.acquire t d profile ops policy none = .ok l ∧
      Acquired t d profile ops none l ∧ reports.Reports.new d.diagnostics = .ok r ∧
      notified r false (l.modules.missing,l.initial) ∧
      ∃ i, graph.Graph.slot v .Inferred = .ok (i,l.program) := by
  obtain ⟨prior,before,_⟩ := HostRules.Cost.measure h
  obtain ⟨size,after,_⟩ := HostRules.Cost.measure v
  obtain ⟨base,around⟩ : ∃ b, budget.Size.without size prior = .ok b := by
    simp only [budget.Size.without,lift,bind_ok]
    exact ⟨_,rfl⟩
  obtain ⟨initial,created⟩ : ∃ n, reports.Reports.new d.diagnostics = .ok n := by
    simp only [reports.Reports.new,lift,scope.Index.new,catalog.Catalog.new,bind_ok]
    exact ⟨_,rfl⟩
  obtain ⟨prop,found⟩ := Configured.directive stage.catalogue
  obtain ⟨⟨flag,r⟩,walk,trace⟩ := unavailable stage.catalogue d.root initial safe limit
  obtain ⟨i,u,slot,_⟩ := recovery (g := v) (by have := stage.ready.room.space.bodies;omega)
  obtain ⟨_,done,_⟩ := deferred_address ⟨Slice.len t,prop.name,d.diagnostics.errors != 0#usize,
    d.diagnostics.capacity,profile⟩ policy i p base
  have reached : ∃ l, katlang_kernel.acquire t d profile ops policy none = .ok l ∧
      l.modules.missing = flag ∧ l.initial = r ∧ l.program = u := by
    simp only [katlang_kernel.acquire,stage.first,stage.appended,stage.root,before,
      stage.install,after,around,created,found,diagnostics.Notices.blocked,modules.acquire.load,
      modules.source.Modules.new,walk,slot,done,bind_ok,uncurry_apply_pair]
    exact ⟨_,rfl,rfl,rfl,rfl⟩
  obtain ⟨l,call,bit,reports,program⟩ := reached
  exact ⟨l,initial,call,stage.no_table call,created,by rw [bit,reports];exact trace,
    i,by rwa [program]⟩

theorem load (stage : Initial t d ops g h p v) (safe : Readable v) (limit : Fits v)
    (profile : reader.Profile) (policy : budget.Policy) :
    Acquires t d ops profile policy := by
  obtain ⟨l,r,call,data,created,trace,_⟩ := loaded stage safe limit profile policy
  exact ⟨l,r,call,data,created,trace⟩

theorem submission {cap : Usize} (fit : CallerTables.Fits ops none)
    (closed : ∀ g h p v, Initial t d ops g h p v → Readable v ∧ Fits v)
    (parse : parser.parse t cap profile = .ok d) (policy : budget.Policy) :
    Acquires t d ops profile policy := by
  obtain ⟨_,_,read,start,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (read.symm.trans parse)
  obtain ⟨_,_,_,stage⟩ := initial start budget (sufficient (allocation_room read) fit)
  obtain ⟨safe,limit⟩ := closed _ _ _ _ stage
  exact load stage safe limit profile policy

end RustM4.Configured.Absent
