import Relations.M4.Children

/-! Written depth. A refused open target is read without a charge for each
step of its paths. So its written parts must be bounded beforehand, as the
loader bounds the written program. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas.Std katlang_kernel Ownership

/-- An expression with at most `h` levels of written parts. -/
inductive Deep (g : graph.Graph) : Nat → graph.Node → Prop
  | intro {h : Nat} {n : graph.Node} {e : graph.Expression} {xs : List Address}
      (read : g.nodes.val[n.val]? = some e) (list : children g e.term = some xs)
      (next : ∀ x ∈ xs, Deep g h x.1) : Deep g (h+1) n

/-- `m` is met on the way from `n` along receivers without arguments. -/
inductive Heads (g : graph.Graph) : graph.Node → graph.Node → Prop
  | here (n : graph.Node) : Heads g n n
  | next {n r m b : graph.Node} {e : graph.Expression} {k o} (read : g.nodes.val[n.val]? = some e)
      (dot : e.term = .Dot r k o none b) (rest : Heads g r m) : Heads g n m

end RustM4.Configured.SourceScheduledChecks
