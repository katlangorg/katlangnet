import Relations.M4.Merging
import Relations.M4.Closure

namespace RustM4.Access

open Aeneas.Std katlang_kernel

abbrev Published := alloc.vec.Vec Requirement

def inputs (flow : Flow) (p : graph.Property) : List Need :=
  match flow.sets.val[p.body.val]? with
  | none => []
  | some set => set.needs.val

def locate (xs : Path) (n : Need) : Option (Need × Nat) :=
  (distance n.owner xs).map fun i => (n,i)

def view (r : Requirement) : Need × Nat := (⟨r.name,r.owner⟩,r.depth.val)

def Positions (g : graph.Graph) (xs : Site) (flow : Flow) (p : graph.Property) (v : Published) :=
  ∃ rs, rs.map view = (inputs flow p).filterMap (locate (xs p.owner)) ∧ Ordered g 1 rs v.val

def Classified (d : Network) (p : graph.Property) (v : Published) :=
  (v.val.map view).Nodup ∧ ∀ n k, (n,k) ∈ v.val.map view ↔
    Reaches d p.body n ∧ distance n.owner (d.paths p.owner) = some k

end RustM4.Access
