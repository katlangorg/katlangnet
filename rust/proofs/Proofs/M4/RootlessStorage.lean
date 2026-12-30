import Proofs.M4.IdleSource
import Proofs.M4.SourceStops

/-! With no syntax root the loader can still intern resource names.
Recover the storage guarantee from the actual history, without
identifying the name table with that of an absent loader. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel SourceImage Lowering ParserRoom

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {inputs : Option modules.source.Inputs}

theorem unchanged {state : modules.source.Modules} {start u units events resources}
    (path : History resources state start u units events)
    (noneRead : state.sources.val = []) (noneHeld : state.deferred.val = []) :
    units = [] ∧ events = [] ∧ Absent.Frame start u 0 := by
  induction path with
  | base => exact ⟨rfl,rfl,.same rfl rfl rfl rfl⟩
  | words _ _ ih => exact ⟨ih.1,ih.2.1,ih.2.2.trans (.names _ _)⟩
  | pending _ mem _ _ => simp [noneHeld] at mem
  | source _ _ src _ _ _ _ _ _ => simp [Recorded,noneRead] at src
  | splice _ mem _ _ ih => simp [ih.1] at mem

theorem readable (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs) (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l)
    (requests : l.modules.requests.val = []) (pending : l.modules.deferred.val = []) :
    Absent.Readable l.program := by
  obtain ⟨_,_,again,start,budget,_⟩ := Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage⟩ := initial start budget (sufficient (allocation_room read) fit)
  obtain ⟨_,tbl,change⟩ := Absent.before_members stage read
  have safe := change.holds (tbl.safe (offsets stage.first) (Extent.indices read))
  obtain ⟨_,_,_,_,_,blank,put,_,_,_,build,_,_,path,seen,_,_,_,_,slot,_⟩ := image
  cases Result.ok_injective (blank.symm.trans start)
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective (stage.appended.symm.trans put))
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective (stage.install.symm.trans build))
  have noSources : l.modules.sources.val = [] := by simpa [requests] using seen
  have frame := (unchanged path noSources pending).2.2
  have final := ((Absent.install stage.install).trans frame).trans (Absent.fresh slot)
  exact (final.holds safe).readable (PropertyOwners.acquired run)

end RustM4.Configured.Idle
