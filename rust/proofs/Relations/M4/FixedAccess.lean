import Relations.M4.StaticAccess
import Relations.M4.Reports

/-! The access walk decides whether a path can be checked in a pending
clause. The reporter consumes every resulting denial in order, preserving
its position and each repetition, including repetitions after the cap. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel

abbrev Denial := exposure.checks.Denied

def explicitHead (k : graph.Definition) : Bool :=
  match k with
  | .Written | .Branch => true
  | .Inferred | .Family | .Alias _ _ _ | .Native _ => false

def unaffected (s : scope.Scopes) (r : scope.Level) : Bool :=
  r.region == 0#usize || s.unused.val[r.region.val - 1]? == some true

/-- Completed denials survive a later work or storage limit. Cancellation
ends the operation without publishing them. -/
def keepDenials : Option budget.Stop → Bool
  | some .Cancelled => false
  | _ => true

def notice (d : Denial) (x : graph.Expression) : reports.Notice :=
  ⟨.Exposure,x.site,.Denied d,.Error⟩

def issue (g : graph.Graph) (d : Denial) : Option reports.Notice :=
  g.nodes.val[d.read.val]?.map (notice d)

def Addressed (g : graph.Graph) (d : Denial) : Prop :=
  ∃ x, g.nodes.val[d.read.val]? = some x

end RustM4.Access
