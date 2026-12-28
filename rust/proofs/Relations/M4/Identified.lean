import Relations.M4.ParentGraph
import Relations.M4.Host

namespace RustM4.ParentGraph

open Aeneas.Std katlang_kernel Structural

def erase (l : graph.HostLevel) : graph.HostLevel := {l with activation := none}

/-- Only the runtime activation of a reached host level is removed. All
other fields, including tokens, declared identities and wiring, survive. -/
structure Cleared (g : graph.Graph) (ps : List graph.Parent) (t : graph.Graph) : Prop where
  same : t = {g with levels := t.levels}
  size : t.levels.val.length = g.levels.val.length
  touched : ∀ i ∈ ps, t.levels.val[i.val]? = (g.levels.val[i.val]?).map erase
  kept : ∀ i : graph.Parent, i ∉ ps → t.levels.val[i.val]? = g.levels.val[i.val]?

def Misplaced (g : graph.Graph) (d : Network) (root : Part) :=
  ∃ k, Reached d root (.Level k) ∧ Host.Misplaced g k

end RustM4.ParentGraph
