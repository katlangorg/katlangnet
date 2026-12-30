import Proofs.M4.IdleLayout
import Proofs.M4.WiringWalk

/-! A resource table can extend the spelling table without appending
a module or marking a pending body. Compare the resulting graph with
the graph for the same parser output and the same host operations. -/

namespace RustM4.Configured.Unloaded

open Aeneas.Std katlang_kernel SourceImage ParserRoom Absent

def Unchanged (l : Loaded) : Prop :=
  l.modules.sources.val = [] ∧ l.modules.deferred.val = []

theorem without_resources {ops inputs} (fit : CallerTables.Fits ops inputs) :
    CallerTables.Fits ops none := by
  unfold CallerTables.Fits at fit ⊢
  simp only [CallerTables.resources,List.length_nil,List.map_nil,List.sum_nil]
  omega

private theorem names_only {state : modules.source.Modules} {start u units events resources}
    (path : History resources state start u units events)
    (noneRead : state.sources.val = []) (noneHeld : state.deferred.val = []) :
    units = [] ∧ u = {start with names := u.names} ∧ Words.Embeds start.names u.names := by
  induction path with
  | base => exact ⟨rfl,rfl,.refl _⟩
  | words _ step ih =>
    refine ⟨ih.1,?_,ih.2.2.trans step⟩
    rw [ih.2.1]
  | pending _ mem _ _ => simp [noneHeld] at mem
  | source _ _ src _ _ _ _ _ _ => simp [Recorded,noneRead] at src
  | splice _ mem _ _ ih => simp [ih.1] at mem

private theorem recovery {v u p q : graph.Graph} {i j}
    (same : u = {v with names := u.names}) (emb : Words.Embeds v.names u.names)
    (left : graph.Graph.slot v .Inferred = .ok (i,p))
    (right : graph.Graph.slot u .Inferred = .ok (j,q)) :
    q = {p with names := q.names} ∧ Words.Embeds p.names q.names := by
  rw [same] at right
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at left right
  obtain ⟨_,push,last⟩ := returned left
  obtain ⟨_,other,final⟩ := returned right
  cases Result.ok_injective (push.symm.trans other)
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective last)
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective final)
  exact ⟨rfl,emb⟩

theorem compare_inputs {t cap profile ops inputs d l} (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs) (image : Acquired t d profile ops inputs l)
    (policy : budget.Policy) :
    ∃ plain v u units i, katlang_kernel.acquire t d profile ops policy none = .ok plain ∧
      History (CallerTables.resources inputs) l.modules v u units l.modules.splices.val ∧
      graph.Graph.slot v .Inferred = .ok (i,plain.program) ∧
      graph.Graph.slot u .Inferred = .ok (l.deferred.recovery,l.program) := by
  have room := without_resources fit
  obtain ⟨_,_,again,start,budget,_⟩ := Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage⟩ := initial start budget (sufficient (allocation_room read) room)
  obtain ⟨safe,limit⟩ := indexed stage room read (Extent.indices read)
  obtain ⟨plain,_,actual,_,_,_,_,slot⟩ := loaded stage safe limit profile policy
  obtain ⟨_,_,_,_,_,blank,put,_,_,_,build,_,_,path,_,_,_,_,_,store,_⟩ := image
  cases Result.ok_injective (blank.symm.trans start)
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective (stage.appended.symm.trans put))
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective (stage.install.symm.trans build))
  exact ⟨plain,_,_,_,_,actual,path,slot,store⟩

theorem same_graph {t cap profile ops inputs d l} (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs) (image : Acquired t d profile ops inputs l)
    (idle : Unchanged l) (policy : budget.Policy) :
    ∃ plain, katlang_kernel.acquire t d profile ops policy none = .ok plain ∧
      l.program = {plain.program with names := l.program.names} ∧
      Words.Embeds plain.program.names l.program.names := by
  obtain ⟨plain,_,_,_,_,actual,path,slot,store⟩ := compare_inputs read fit image policy
  obtain ⟨_,same,emb⟩ := names_only path idle.1 idle.2
  exact ⟨plain,actual,recovery same emb slot store⟩

end RustM4.Configured.Unloaded
