import Proofs.M4.ForestLoaded
import Proofs.M4.UnloadedInitial

/-! Local traversal includes a supplied table whenever no module
acquired a root. Only the narrow row charge remains on these paths. -/

namespace RustM4.Configured.Unloaded

open Aeneas.Std katlang_kernel Ownership SourceImage Absent

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {inputs : Option modules.source.Inputs}

theorem Flags.forest {g h} (same : Flags g h) (safe : Forest.Safe g) : Forest.Safe h := by
  rw [same.other]
  refine ⟨safe.blank,safe.unique,safe.bounded,?_⟩
  intro a seen
  obtain ⟨b,mem,flag,rfl⟩ := same.bodies _ seen
  have ready := safe.stored _ mem
  exact ⟨ready.head,ready.arms⟩

theorem pattern_forest (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l)
    (localOnly : Local l inputs) : HeadLists.Separate l.program := by
  obtain ⟨_,actual,same⟩ := paired read fit run image localOnly
  exact (same.forest (Forest.acquired read (without_resources fit) actual)).separate

theorem sufficient_space (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l)
    (localOnly : Local l inputs)
    (narrow : Usize.max = U32.max → RowStorage.Separate l.program) :
    LoadSpace l inputs :=
  .inl ⟨localOnly,pattern_forest read fit run image localOnly,narrow⟩

theorem initial_wide (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l)
    (localOnly : Local l inputs)
    (clear : initialFailure l.program policy = none)
    (wide : Usize.max ≠ U32.max) : InitialEvidence l :=
  initial read fit run image localOnly clear
    ⟨pattern_forest read fit run image localOnly,fun eq => (wide eq).elim⟩

end RustM4.Configured.Unloaded
