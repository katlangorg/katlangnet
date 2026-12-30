import Proofs.M4.SourceBranchSummary
import Proofs.M4.SolverKeys

/-! Follow a settlement back to its own newly extended table. The
census retains the indices, but equality of the providers alone does
not transport either of the two summary fields through the solver. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel
open katlang_kernel.«structure»

def BranchRows (g : graph.Graph) (f : Facts) : Prop :=
  ∀ (j : graph.Instance) b, g.bodies.val[j.val]? = some b →
    b.kind = .Branch → ∀ y, f.summary j = .ok y →
      y.row = none ∧ y.link = .Calculation

theorem initial_branches {g s u l k m m' p f t} (start : Facts.empty p = .ok f)
    (call : «structure».settle g s f l m = .ok (u,t,k,m')) :
    ∃ original, Facts.extend f g s = .ok original ∧ BranchRows g original ∧
      Lookup.Census.Kept original t g.bodies.val.length := by
  obtain ⟨original,grow,kept⟩ := Lookup.Census.tracked start call
  exact ⟨original,grow,source_branch_summary start grow,kept⟩

end RustM4.SourceAdmission
