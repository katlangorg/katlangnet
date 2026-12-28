import Relations.M4.OutsideClauses

/-! A simple sufficient shape for a pending program. The arms are
unrestricted. In particular any one of them can contain a load. -/

namespace RustM4.Loading

open Aeneas.Std katlang_kernel

def ClosedOpens (g : graph.Graph) (a : graph.Algorithm) : Prop :=
  ∃ v, g.rows.val[a.opens.val]? = some v ∧ v.val = []

def Family (g : graph.Graph) (i : graph.Instance) : Prop :=
  ∃ a, g.bodies.val[i.val]? = some a ∧ a.kind = .Family ∧ ClosedOpens g a

def Constant (g : graph.Graph) (n : graph.Node) : Prop :=
  ∃ e, g.nodes.val[n.val]? = some e ∧
    ((∃ b, e.term = .Boolean b) ∨ ∃ x, e.term = .Number x)

structure Families (g : graph.Graph) (id : graph.Instance) (a : graph.Algorithm) : Prop where
  root : g.bodies.val[id.val]? = some a
  opens : ClosedOpens g a
  declarations : ∀ (m : graph.Member), m ∈ a.properties.val →
    ∃ p, g.members.val[m.val]? = some p ∧ Family g p.body
  rows : ∃ v, g.rows.val[a.output.val]? = some v ∧ ∀ n ∈ v.val, Constant g n

end RustM4.Loading
