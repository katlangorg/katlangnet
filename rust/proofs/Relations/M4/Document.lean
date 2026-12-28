import Relations.M4.Rebase

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel

def baseOf (u : graph.Unit) (g : graph.Graph) : lower.Region :=
  ⟨u,alloc.vec.Vec.len g.nodes,alloc.vec.Vec.len g.bodies,alloc.vec.Vec.len g.rows,
    alloc.vec.Vec.len g.patterns,alloc.vec.Vec.len g.links⟩

/-- Count every possible interning request separately. Reuse will
consume less storage. These are bounds on the data, not loop fuel. -/
def headCount (d : raw.Document) : Nat :=
  (d.tree.patterns.val.map fun v => v.val.length).sum

structure FitsTables (u : graph.Unit) (g : graph.Graph) (t : Slice U16) (d : raw.Document) : Prop where
  nodes : g.nodes.val.length + d.tree.nodes.val.length ≤ Usize.max
  rows : g.rows.val.length + d.tree.bundles.val.length ≤ Usize.max
  chains : g.links.val.length + d.tree.links.val.length ≤ Usize.max
  patterns : g.patterns.val.length + d.tree.patterns.val.length ≤ Usize.max
  names : g.names.words.val.length + d.tree.nodes.val.length + headCount d ≤ Usize.max
  forms : ∀ e ∈ d.tree.nodes.val, Fits (baseOf u g) t d e.form
  items : ∀ v ∈ d.tree.bundles.val, ∀ n ∈ v.val, Room (baseOf u g).nodes n
  links : ∀ v ∈ d.tree.links.val, ∀ l ∈ v.val, Room (baseOf u g).nodes l.operand
  heads : ∀ v ∈ d.tree.patterns.val, ∀ p ∈ v.val, Heads.Present (baseOf u g) t d p

structure Sizes (g h : graph.Graph) (tree : raw.Tree) : Prop where
  nodes : h.nodes.val.length = g.nodes.val.length + tree.nodes.val.length
  rows : h.rows.val.length = g.rows.val.length + tree.bundles.val.length
  patterns : h.patterns.val.length = g.patterns.val.length + tree.patterns.val.length

end RustM4.Lowering
