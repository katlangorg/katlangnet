import Relations.M4.ParentGraph

/-! A handle is shared when it has at least two incoming occurrences.
The root is one occurrence. Each reached parent contributes its own
outgoing positions once, including repeated positions in a bundle. -/

namespace RustM4.ParentGraph

open Structural
open scoped Classical

def Multiple (d : Network) (root q : Part) : Prop :=
  ∃ ps, Tour d [] [root] ps ∧
    2 ≤ (root :: ps.flatMap (destinations d)).countP (fun p => decide (p = q))

end RustM4.ParentGraph
