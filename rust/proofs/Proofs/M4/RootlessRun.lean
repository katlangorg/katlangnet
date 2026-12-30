import Proofs.M4.ConfiguredProgress
import Proofs.M4.RootlessReport
import Proofs.M4.DeliveredLimit

/-! No parser root on the native public entry, including every
overlong slice. Construct the actual integrated return and the
diagnosed case of the historical correspondence. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel

theorem diagnosed {t : RustM3.Units} {d : raw.Document}
    (read : parser.parse t lexer.MAX_NOTICES .Native = .ok d) (nil : d.root = none) :
    ∃ a, analyze t lexer.MAX_NOTICES .Native = .ok a ∧
      RustM3.Spec RustM3.Grammar.language t lexer.MAX_NOTICES .Native d ∧
      a.document = d ∧ a.admission = none ∧ katlang_kernel.run t = .ok ⟨a,none⟩ ∧
      RustM3.Projection.Case t d ⟨a,none⟩ := by
  let ops := Array.to_slice (Aeneas.Std.Array.empty prelude.Operation)
  have empty : ops.val = [] := rfl
  have fit : CallerTables.Fits ops none := by simp [CallerTables.Fits,CallerTables.resources,empty]
  have within : ¬Loading.Over t none := by simp [Loading.Over]
  obtain ⟨a,call,spec,_,_,deny,delivered,_⟩ :=
    submission read nil fit within ⟨1073741824#usize,none⟩
  have same := Result.ok_injective ((Route.entry call within).1.symm.trans read)
  have analysis := (standard _ _ _ empty).trans call
  have bad : 0 < d.diagnostics.errors.val := by
    by_contra zero
    have := ParserRoom.clean_root read (by omega)
    simp [nil] at this
  exact ⟨a,analysis,by rwa [←same],same,deny,by rw [katlang_kernel.run,analysis,bind_ok,delivered],
    .diagnosed same bad deny rfl⟩

theorem oversized {t : RustM3.Units} (large : 2097152 < t.val.length) :
    ∃ d out, parser.parse t lexer.MAX_NOTICES .Native = .ok d ∧
      RustM3.Spec RustM3.Grammar.language t lexer.MAX_NOTICES .Native d ∧
      katlang_kernel.run t = .ok out ∧ out.execution ≠ some (.Err .Invariant) ∧
      RustM3.Projection.Case t d out ∧ out.execution = none := by
  obtain ⟨d,get,root,_⟩ := RustM3.source_limit t lexer.MAX_NOTICES .Native large
  obtain ⟨a,_,law,_,_,run,seen⟩ := diagnosed get root
  exact ⟨d,⟨a,none⟩,get,law,run,by simp,seen,rfl⟩

end RustM4.Configured.Idle
