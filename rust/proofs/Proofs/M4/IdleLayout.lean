import Proofs.M4.RootlessResult
import Proofs.M4.WiringConnected
import Proofs.M4.IdleValidation
import Proofs.M4.Setup

/-! No syntax root. The loader can intern a resource table but
cannot install another module body. Prove the physical addresses
for every stored property and pay for all four exposure slots per
body from the source check that actually ran. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel SourceImage Lowering ParserRoom Absent.Wiring

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {inputs : Option modules.source.Inputs}

theorem no_imports {state : modules.source.Modules} {start u units events resources}
    (path : History resources state start u units events)
    (noneRead : state.sources.val = []) (noneHeld : state.deferred.val = []) :
    units = [] ∧ Absent.Wiring.Step start u := by
  induction path with
  | base => exact ⟨rfl,.refl _⟩
  | words _ _ ih => exact ⟨ih.1,ih.2.trans (.names _ _)⟩
  | pending _ mem _ _ => simp [noneHeld] at mem
  | source _ _ src _ _ _ _ _ _ => simp [Recorded,noneRead] at src
  | splice _ mem _ _ ih => simp [ih.1] at mem

theorem wiring (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs) (idle : Rootless t d profile ops inputs l) :
    Sound l.program := by
  obtain ⟨_,_,again,start,budget,_⟩ := Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage⟩ := initial start budget (sufficient (allocation_room read) fit)
  have safe := lowered stage read (PatternSlots.parsed read).groups
  obtain ⟨_,_,_,_,_,blank,put,_,_,_,build,_,_,path,seen,_,_,_,_,store,_⟩ := idle.image
  cases Result.ok_injective (blank.symm.trans start)
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective (stage.appended.symm.trans put))
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective (stage.install.symm.trans build))
  have noSources : l.modules.sources.val = [] := by simpa [idle.requests] using seen
  have stable := (no_imports path noSources idle.pending).2
  have recovery := (Absent.Wiring.slot store (by intro _ _ _;exact nofun)).1
  exact (((Absent.Wiring.install stage.install).trans stable).trans recovery).keeps safe

theorem layout {g p base math s} (sound : Sound g) (outer : Ownership.Outer g p base math)
    (entry : scope.build g p none = .ok s) : Access.Layout g s := by
  obtain ⟨_,build,ambient,_⟩ := Ownership.no_input outer
  cases Result.ok_injective (build.symm.trans entry)
  obtain ⟨_,_,_,_,_,_,_,_,levels⟩ := ambient.initial.levels
  exact ⟨by simp [levels],sound.members⟩

theorem exposure_room {g} (ok : Absent.initialFailure g policy = none) :
    4 * g.bodies.val.length ≤ Usize.max := by
  have fits := (Absent.clear_iff.mp ok).2
  have := RustM3.Driver.platform
  simp only [Excess,bytes,HostRules.nodeUnits] at fits
  omega

end RustM4.Configured.Idle
