import Proofs.M4.SourceTextRoute
import Proofs.M4.SourceCopyHeaders

/-! Recover headers of the graph returned by acquisition, indexed
by the same handles in the final analysis. Only a single region
in the freshly built scopes is needed. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

theorem Headers.initial {t cap profile ops policy inputs a v l start}
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (verdict : a.admission = some v)
    (acquired : acquire t a.document profile ops policy inputs = .ok l)
    (built : scope.build l.program l.prelude l.root = .ok start)
    (used : start.regions.val ≠ []) :
    Headers l.program (alloc.vec.Vec.deref a.deferred.text) := by
  obtain ⟨l',start',first,opened,d,s,u,empty,regions,save,text⟩ :=
    source_text_route call verdict
  cases Result.ok_injective (first.symm.trans acquired)
  cases Result.ok_injective (opened.symm.trans built)
  rw [text]
  exact Headers.retained save empty (by rwa [regions])

end RustM4.Clauses
