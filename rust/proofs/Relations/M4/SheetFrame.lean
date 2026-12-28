import Relations.M4.Worksheet

/-! Conditions on the change from an initially lowered graph to the
publication of a closed, single-declaration program. The two maps
track expression and bundle positions through rewriting. The frame
does not mention worksheets, source parsing, calls of the projector,
or a selected argument index. -/

namespace RustM4.Sheet

open Aeneas.Std katlang_kernel

structure Moved (f : graph.Node → graph.Node)
    (r : graph.Rows → graph.Rows) (x y : graph.Expression) : Prop where
  site : y.site = x.site
  extent : y.extent = x.extent
  shape : match x.term with
    | .Boolean b => y.term = .Boolean b
    | .Empty => y.term = .Empty
    | .Call n args => y.term = .Call (f n) (r args)
    | .Spread n s => y.term = .Spread (f n) s
    | _ => True

structure Shell (r : graph.Rows → graph.Rows) (x y : graph.Algorithm) : Prop where
  opens : y.opens = r x.opens
  output : y.output = r x.output
  members : y.properties = x.properties
  pending : y.pending = x.pending
  block : y.block = x.block
  imported : y.module = x.module
  written : x.kind = .Written → y.kind = .Written ∧ y.parameters = x.parameters

def NamedBy (g : graph.Graph) (id : graph.Instance) (m : graph.Member) :=
  ∃ b, g.bodies.val[id.val]? = some b ∧ b.properties.val = [m]

structure Frame (g : graph.Graph) (a : Analysis) (id : graph.Instance)
    (f : graph.Node → graph.Node) (r : graph.Rows → graph.Rows) : Prop where
  words : Words.Embeds g.names a.program.names
  declarations : ∀ (m : graph.Member) p, g.members.val[m.val]? = some p →
    a.program.members.val[m.val]? = some p
  binders : ∀ (i : graph.Patterns) v, g.patterns.val[i.val]? = some v →
    a.program.patterns.val[i.val]? = some v
  bodies : ∀ (i : graph.Instance) x, g.bodies.val[i.val]? = some x →
    ∃ y, a.program.bodies.val[i.val]? = some y ∧ Shell r x y
  closed : ∀ b, a.program.bodies.val[id.val]? = some b →
    ∃ ps, a.program.patterns.val[b.parameters.val]? = some ps ∧ ps.val = []
  rows : ∀ i ns, Bundle g i ns → Bundle a.program (r i) (ns.map f)
  nodes : ∀ (i : graph.Node) x, g.nodes.val[i.val]? = some x →
    ∃ y, a.program.nodes.val[(f i).val]? = some y ∧ Moved f r x y
  callee : ∀ (i : graph.Node) x n args m y wordId, g.nodes.val[i.val]? = some x →
    x.term = .Call n args → NamedBy g id m → g.nodes.val[n.val]? = some y →
    y.term = .Read wordId → Origin a (f n) n (.Direct m) ∧
      ∃ e, a.program.nodes.val[(f n).val]? = some e ∧ e.term = .Read wordId
  useSite : ∀ (m : graph.Member) p b (n : graph.Node) x wordId,
    g.members.val[m.val]? = some p → g.bodies.val[p.body.val]? = some b →
    Bundle g b.output [n] → g.nodes.val[n.val]? = some x → x.term = .Read wordId →
    ∃ y l hit owner, a.program.nodes.val[(f n).val]? = some y ∧ y.term = .Parameter wordId ∧
      Origin a (f n) n (.Parameter p.body) ∧ a.program.nodes.val[n.val]? = some x ∧
      a.program.bodies.val[p.body.val]? = some owner ∧
      a.scopes.levels.val[p.body.val]? = some l ∧
      Ownership.Entry a.scopes.captures (Access.binderHead l owner) wordId hit

end RustM4.Sheet
