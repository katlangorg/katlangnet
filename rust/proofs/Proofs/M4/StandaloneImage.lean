import Proofs.M4.InitialImage
import Proofs.M4.EmptyAcquisition

/-! No caller table. The unavailable-module scan may change notices
and the provisional bit. It cannot change the lowered source graph.
This proof covers a nonempty root and a missing module alike. -/

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel Lowering

variable {t : Slice U16} {d : raw.Document} {ops : Slice prelude.Operation}
  {g h v : graph.Graph} {p : prelude.Prelude} {l : Loaded}
  {profile : reader.Profile} {policy : budget.Policy}

private theorem no_sources {state : modules.source.Modules} {r : lower.Region}
    (empty : state.sources.val = []) (events : state.splices.val = []) :
    Imports state r d := by
  refine ⟨fun _ => 0,?_,?_⟩
  · simp [events]
  · simp [Recorded,empty]

theorem Initial.no_table (stage : Initial t d ops g h p v)
    (load : acquire t d profile ops policy none = .ok l) :
    Acquired t d profile ops none l := by
  have room : v.bodies.val.length < Usize.max := by have := stage.ready.room.space.bodies;omega
  obtain ⟨i,u,push,pos,kept⟩ := Configured.recovery room
  have same : u.names = v.names := by
    obtain ⟨_,slot,_⟩ := Lowering.slot v .Inferred room
    cases Result.ok_injective (slot.symm.trans push)
    rfl
  simp only [acquire,stage.first,stage.appended,stage.root,stage.install,
    bind_ok,uncurry_apply_pair] at load
  obtain ⟨_,_,load⟩ := returned load
  obtain ⟨_,_,load⟩ := returned load
  obtain ⟨_,_,load⟩ := returned load
  obtain ⟨_,_,load⟩ := returned load
  obtain ⟨_,_,load⟩ := returned load
  obtain ⟨_,_,load⟩ := returned load
  obtain ⟨⟨m,a,output⟩,walk,load⟩ := returned load
  simp only [modules.acquire.load,modules.source.Modules.new,bind_ok] at walk
  obtain ⟨⟨b,notices⟩,_,walk⟩ := returned walk
  simp only [uncurry_apply_pair] at walk
  obtain ⟨rfl,rest⟩ := Prod.mk.inj (Result.ok_injective walk)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
  simp only [push,bind_ok,uncurry_apply_pair] at load
  obtain ⟨_,make,load⟩ := returned load
  rw [materialization.Deferred.new] at make
  obtain ⟨_,_,make⟩ := returned make
  obtain ⟨_,_,make⟩ := returned make
  obtain ⟨_,_,make⟩ := returned make
  cases Result.ok_injective make
  cases Result.ok_injective load
  refine ⟨g,h,v,v,[],stage.first,stage.appended,rfl,rfl,stage.linked.members,
    stage.install,stage.ready.holds,stage.catalogue,.base,by simp,by simp,
    no_sources rfl rfl,?_,?_,push,pos,kept,stage.catalogue.later kept,?_⟩
  · simp [Recorded]
  · simp [Recorded]
  · change Words.Identifies u.names
    rw [same]
    exact stage.ready.room.indexed.identifies

theorem standalone {cap : Usize} (storage : Completion.ParserStorage)
    (read : parser.parse t cap profile = .ok d) (room : RoomForPrelude d ops)
    (load : acquire t d profile ops policy none = .ok l) : Acquired t d profile ops none l := by
  obtain ⟨_,_,parse,first,budget,_⟩ := storage t cap profile
  cases Result.ok_injective (parse.symm.trans read)
  obtain ⟨_,_,_,stage⟩ := initial first budget room
  exact stage.no_table load

end RustM4.SourceImage
