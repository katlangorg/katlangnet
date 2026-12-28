import Generated.KatlangKernel

/-! A single module replacement changes one address. Even the other
fields of the changed record must be preserved. In particular a module
with a similar public interface is not an interchangeable destination. -/

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel

def AtSite (g : graph.Graph) (node : graph.Node) (holder : Option graph.Member) : Prop :=
  match holder with
  | none => node.val < g.nodes.val.length
  | some m => m.val < g.members.val.length

def Replacement (g h : graph.Graph) (node : graph.Node) (holder : Option graph.Member)
    (id : graph.Instance) : Prop :=
  match holder with
  | none =>
    ∃ e nodes, g.nodes.val[node.val]? = some e ∧ h = {g with nodes} ∧
      nodes.val = g.nodes.val.set node.val {e with term := .Block id}
  | some m =>
    ∃ p members, g.members.val[m.val]? = some p ∧ h = {g with members} ∧
      members.val = g.members.val.set m.val {p with body := id}

def Receipt (a b : modules.acquire.Loader) (r : modules.acquire.Request)
    (unit : graph.Unit) (cached : Bool) : Prop :=
  ∃ splices, b = {a with state := {a.state with splices}} ∧
    splices.val = a.state.splices.val ++ [⟨r.literal.node,unit,r.context.owner,cached⟩]

end RustM4.SourceImage
