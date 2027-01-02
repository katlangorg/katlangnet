import Proofs.M4.ScopeForestRoots
import Proofs.M4.ScopeRowSpace
import Proofs.M4.AbsentStatic

/-! Structural sufficient conditions for scope construction. The
meter supplies all numerical resource bounds when work is scheduled.
There are no restrictions on a submission that stops at entry. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel SourceImage
open Ownership (Directory Queries)

variable {ops : Slice prelude.Operation}

def Separate (g : graph.Graph) :=
  Ownership.HeadLists.Separate g ∧ Ownership.RowStorage.Separate g

theorem scope_space {t cap profile d l policy} (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops none) (run : acquire t d profile ops policy none = .ok l)
    (clear : initialFailure l.program policy = none)
    (shape : Separate l.program) : ScopeSpace l.program := by
  have valid := Wiring.connected read fit run
  obtain ⟨_,forest⟩ := shape.1.frontier valid (Wiring.lists read fit run)
  exact ⟨shape.2.bound clear valid (Wiring.distribution read fit run),forest.budget clear⟩

theorem spaced_scopes (t : RustM3.Units) (cap : Usize) (profile : reader.Profile)
    (fit : CallerTables.Fits ops none) (policy : budget.Policy) :
    ∃ d l m reason, parser.parse t cap profile = .ok d ∧
      acquire t d profile ops policy none = .ok l ∧
      Acquired t d profile ops none l ∧ Prepared l policy m reason ∧
      ((entry l m reason ≠ none → Separate l.program) →
        ∃ a original, Opened l m reason a original ∧ Directory l.program a.scopes ∧
          Completion.ScopeOrigins l.program l.prelude (entry l m reason) a.scopes ∧
          Queries l.program a.scopes ∧ a.scopes.regions.val = [] ∧
          a.scopes.inferred.entries.val = []) := by
  obtain ⟨d,l,m,reason,read,run,image,ready,done⟩ := submission_scopes t cap profile fit policy
  refine ⟨d,l,m,reason,read,run,image,ready,?_⟩
  intro shape
  apply done
  intro active
  have clear : m.failure = none := by
    by_contra stopped
    exact active (withheld_entry (.inr (.inr stopped)))
  exact scope_space read fit run ((source_initial_stop ready.start).symm.trans clear) (shape active)

end RustM4.Configured.Absent
