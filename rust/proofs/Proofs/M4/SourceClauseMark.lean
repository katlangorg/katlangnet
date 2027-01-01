import Proofs.M4.SourceClauseCheckpoint
import Proofs.M4.RequestedClause

/-! Initial selection starts with a fresh request and snapshots the
source table before copying anything. Missing owners and the root
have no import list to restore. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel modules.source RustM2

theorem EnteredArm.untried {t cap profile ops policy inputs a body r}
    (entered : EnteredArm a body r)
    (run : with_modules t cap profile ops policy inputs = .ok a) :
    r.item.refused = none ∧ r.item.body = body := by
  obtain ⟨_,_,_,x,_,_,_,hit,rfl⟩ := entered
  exact ⟨fresh run x (List.mem_of_find?_eq_some hit),by simpa using List.find?_some hit⟩

end RustM4.Clauses
