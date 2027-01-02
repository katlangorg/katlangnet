import Proofs.M4.ScopeInspection
import Proofs.M4.InitialLookup
import Proofs.M4.LoadedMeter

/-! The first scope table can be read on a local acquisition
before selection. A history without a successful import may
still have pending clauses. -/

namespace RustM4.Configured.Unloaded

open Aeneas.Std katlang_kernel Ownership SourceImage Absent

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {inputs : Option modules.source.Inputs}

theorem unchanged_local (stable : inputs = none ∨ Unchanged l) : Local l inputs := by
  rcases stable with rfl | unused
  · exact .inl rfl
  right
  intro unit source found
  simp [SourceImage.Recorded,unused.1] at found

theorem indexed (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l)
    (localOnly : inputs = none ∨ Unchanged l)
    (clear : initialFailure l.program l.deferred.policy = none)
    (shape : Shape l.program) :
    ∃ s, scope.build l.program l.prelude l.root = .ok s ∧ FirstLookup l s ∧
      s.regions.val = [] ∧ s.inferred.entries.val = [] := by
  obtain ⟨base,math,outer⟩ := image.outer read ParserRoom.Meter.parser_storage fit
  cases root : l.root with
  | none =>
    obtain ⟨s,call,ambient,_⟩ := no_input outer
    have safe : Traversable l.program l.prelude none := ⟨base,math,outer,by simp⟩
    obtain ⟨dir,origins,answers⟩ := queries safe call
    refine ⟨s,call,⟨ambient.tables,dir,?_,answers⟩,ambient.regions,ambient.inferred⟩
    rw [root]
    exact origins
  | some i =>
    obtain ⟨_,_,a,get⟩ := image.position read root
    obtain ⟨_,_,_,_,_,eager⟩ := layout read fit run image localOnly
    obtain ⟨cost,room⟩ := space read fit run image (unchanged_local localOnly)
      (by rwa [←(Idle.settings run).1]) shape
    obtain ⟨s,call,tabs,dir,origins,answers,empty,index⟩ :=
      room.indexed outer get fun x mem => (eager x mem).1
    exact ⟨s,call,⟨tabs,dir,by rw [root];exact origins,answers⟩,empty,index⟩

theorem initial (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l)
    (localOnly : Local l inputs)
    (clear : initialFailure l.program policy = none)
    (shape : Shape l.program) : InitialEvidence l := by
  obtain ⟨base,math,outer⟩ := image.outer read ParserRoom.Meter.parser_storage fit
  intro s built
  cases root : l.root with
  | none =>
    have safe : Traversable l.program l.prelude l.root := ⟨base,math,outer,by simp [root]⟩
    obtain ⟨dir,origins,tables,size,_,rank⟩ := built_table safe built
    exact ⟨tables,dir,origins,fun _ inj mode i bound n =>
      resolved tables.binders tables.promotions tables.properties inj rank mode i (by rwa [size]) n⟩
  | some i =>
    obtain ⟨_,_,a,get⟩ := image.position read root
    obtain ⟨_,room⟩ := space read fit run image localOnly clear shape
    obtain ⟨_,before,_,_,_,after⟩ := room.before_inspection outer get
    rw [root,before] at built
    obtain ⟨tabs,dir,origins,answers⟩ := after s built
    exact ⟨tabs,dir,by rw [root]; exact origins,answers⟩

end RustM4.Configured.Unloaded

namespace RustM4.Configured

open Aeneas.Std katlang_kernel Ownership SourceImage

def LoadSpace (l : Loaded) (inputs : Option modules.source.Inputs) :=
  (Unloaded.Local l inputs ∧ Unloaded.Shape l.program) ∨ AllowsTraversal l

end RustM4.Configured
