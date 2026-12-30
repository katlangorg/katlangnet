import Proofs.M4.AccountedLookup

/-! Initial scope evidence can be supplied by an eager build even
when the caller supplied a table. Once the construction is known,
the remaining lookup argument uses the same declarations, index
alignment, and final settlement proof for both routes. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel Ownership SourceImage

theorem lookup_start {t cap profile ops policy inputs d l a}
    (read : parser.parse t cap profile = .ok d)
    (within : ¬Loading.Over t inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (image : Acquired t d profile ops inputs l)
    (active : a.rewrites.complete = true)
    (evidence : InitialEvidence l) (saved : SavedAnswers a) : LookupAt l a := by
  have declared := declared_start read within run call active evidence saved
  have providers := declared.index (active_scan read within run call active).1
  have table := keys_start read within run call active evidence providers
  exact indexed_start read within run call image active evidence table

end RustM4.Configured
