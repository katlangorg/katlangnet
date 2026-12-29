import Proofs.M4.MeterStorage
import Proofs.M4.InactiveAnalysis

/-! Composition from every submitted source slice. Oversize input
takes the parser's tokenless refusal. On a returned analysis with
no active fetch the caller need only supply its own table bound. -/

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel Lowering
open ParserRoom.Meter (parser_storage prelude_room)

variable {t : RustM3.Units} {cap : Usize} {profile : reader.Profile}
    {d : raw.Document} {ops : Slice prelude.Operation} {policy : budget.Policy}
    {inputs : Option modules.source.Inputs} {l : Loaded}

theorem allocation_room (read : parser.parse t cap profile = .ok d) :
    4 * (allocationCount d + 360) ≤ 3 * Usize.max := by
  by_cases bound : t.val.length ≤ 2097152
  · exact prelude_room bound read
  obtain ⟨_,get,_,tokens,_⟩ := RustM3.source_limit t cap profile (Nat.lt_of_not_ge bound)
  cases Result.ok_injective (get.symm.trans read)
  rw [(ParserRoom.empty_with_cost get tokens).1]
  exact (by decide : 4 * (0 + 360) ≤ 3 * 4294967295).trans
    (Nat.mul_le_mul_left 3 RustM3.Driver.platform)

theorem no_table_image (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops none)
    (run : acquire t d profile ops policy none = .ok l) :
    Acquired t d profile ops none l :=
  inactive_source parser_storage read fit (allocation_room read) (.inl rfl) run

theorem inactive_image {a : Analysis}
    (fit : CallerTables.Fits ops inputs) (normal : ¬Loading.Over t inputs)
    (run : with_modules t cap profile ops policy inputs = .ok a)
    (skip : inputs = none ∨ a.document.root = none ∨ a.document.diagnostics.errors.val ≠ 0) :
    ∃ l, parser.parse t cap profile = .ok a.document ∧
      acquire t a.document profile ops policy inputs = .ok l ∧
      Acquired t a.document profile ops inputs l ∧ katlang_kernel.complete l = .ok a :=
  inactive_analysis fit normal run
    (.inr ⟨parser_storage,allocation_room (Route.entry run normal).1,skip⟩)

end RustM4.SourceImage
