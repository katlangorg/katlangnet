import Proofs.M4.IdleSource
import Proofs.M4.SourceStops

/-! The no-root route accepts either loader configuration. Charge
the real graph, including any interned resource names, before
deciding whether the initial meter has stopped. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel SourceImage ParserRoom

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {inputs : Option modules.source.Inputs}

theorem settings (h : acquire t d profile ops policy inputs = .ok l) :
    l.deferred.policy = policy ∧
    «structure».solve.Layers.new l.prelude = .ok l.deferred.layers := by
  rw [acquire] at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨⟨_,_⟩,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨⟨_,_⟩,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨⟨_,_,_⟩,_,h⟩ := returned h
  obtain ⟨⟨_,_⟩,_,h⟩ := returned h
  obtain ⟨_,make,h⟩ := returned h
  rw [materialization.Deferred.new] at make
  obtain ⟨_,layers,make⟩ := returned make
  obtain ⟨_,_,make⟩ := returned make
  obtain ⟨_,_,make⟩ := returned make
  cases Result.ok_injective make
  cases Result.ok_injective h
  exact ⟨rfl,layers⟩

structure Rootless (t : RustM3.Units) (d : raw.Document) (profile : reader.Profile)
    (ops : Slice prelude.Operation) (inputs : Option modules.source.Inputs)
    (l : Loaded) : Prop where
  image : Acquired t d profile ops inputs l
  root : l.root = none
  found : l.modules.missing = false
  quiet : l.modules.cancelled = false
  requests : l.modules.requests.val = []
  pending : l.modules.deferred.val = []

theorem load (read : parser.parse t cap profile = .ok d) (nil : d.root = none)
    (fit : CallerTables.Fits ops inputs) (p : budget.Policy) :
    ∃ l, acquire t d profile ops p inputs = .ok l ∧ Rootless t d profile ops inputs l := by
  obtain ⟨_,_,again,start,budget,_⟩ := Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨a,ok,src,root,miss,quiet,req,pend,_⟩ :=
    rootless budget start nil (Resources.sufficient (allocation_room read) fit) profile p
  exact ⟨a,ok,src,root,miss,quiet,req,pend⟩

theorem prepared (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs) (run : acquire t d profile ops policy inputs = .ok l)
    (idle : Rootless t d profile ops inputs l) :
    ∃ m, Absent.Prepared l policy m none ∧ Absent.PreludeOnly l m none := by
  obtain ⟨clock,start,_,stop⟩ := source_meter l.program policy
  have ready : Absent.Prepared l policy clock none :=
    ⟨(settings run).1,idle.quiet,start,stop,by simp [idle.root,preflight.source],
      idle.image.outer read Meter.parser_storage fit⟩
  exact ⟨clock,ready,ready.withheld (.inl idle.root)⟩

end RustM4.Configured.Idle
