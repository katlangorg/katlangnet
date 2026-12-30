import Proofs.M4.GraceOrder
import Proofs.M4.RootlessStorage
import Proofs.M4.RootlessStart

/-! No root was scheduled. The module history may record new
names, but it installs no expressions and cannot create a Grace
cycle. Prelude construction and recovery preserve the order too. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel SourceImage Lowering ParserRoom Absent

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {inputs : Option modules.source.Inputs}

theorem order_history {state : modules.source.Modules} {start u units events resources}
    (path : History resources state start u units events)
    (noneRead : state.sources.val = []) (noneHeld : state.deferred.val = []) :
    units = [] ∧ Additions start u := by
  induction path with
  | base => exact ⟨rfl,.same rfl rfl le_rfl⟩
  | words _ _ ih => exact ⟨ih.1,ih.2.trans (.same rfl rfl le_rfl)⟩
  | pending _ mem _ _ => simp [noneHeld] at mem
  | source _ _ src _ _ _ _ _ _ => simp [Recorded,noneRead] at src
  | splice _ mem _ _ ih => simp [ih.1] at mem

theorem grace_order (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs) (idle : Rootless t d profile ops inputs l) :
    GraceOrder l.program := by
  obtain ⟨_,_,again,start,budget,_⟩ := Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage⟩ := initial start budget (sufficient (allocation_room read) fit)
  obtain ⟨_,tables,_,later⟩ := constructed stage read
  have raw := tables.order (offsets stage.first) (Operands.parsed read)
  have built := raw.add (later.trans (Growth.install stage.install)).adds
  obtain ⟨_,_,_,_,_,blank,put,_,_,_,build,_,_,path,seen,_,_,_,_,slot,_⟩ := idle.image
  cases Result.ok_injective (blank.symm.trans start)
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective (stage.appended.symm.trans put))
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective (stage.install.symm.trans build))
  have noSources : l.modules.sources.val = [] := by simpa [idle.requests] using seen
  exact (built.add (order_history path noSources idle.pending).2).add (Growth.fresh slot).adds

end RustM4.Configured.Idle
