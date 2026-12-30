import Proofs.M4.BillHistory

/-! Initial lookup after a successful entry check on either
pointer width. A supplied table can still be present when no
requested module has a root. -/

namespace RustM4.Configured.Unloaded

open Aeneas.Std katlang_kernel Ownership SourceImage Absent

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {inputs : Option modules.source.Inputs}

theorem separate_rows (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l)
    (localOnly : Local l inputs) : RowStorage.Separate l.program := by
  obtain ⟨listed,once⟩ := PropertyOwners.acquisition_positions run
  exact (Bill.acquired read fit image localOnly).separate listed once

theorem local_shape (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l)
    (localOnly : Local l inputs) : Shape l.program :=
  ⟨pattern_forest read fit run image localOnly,
    fun _ => separate_rows read fit run image localOnly⟩

theorem initial_local (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l)
    (localOnly : Local l inputs)
    (clear : initialFailure l.program policy = none) : InitialEvidence l :=
  initial read fit run image localOnly clear (local_shape read fit run image localOnly)

end RustM4.Configured.Unloaded
