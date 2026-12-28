import Relations.M4.Host

/-! Address space available at the host boundary. Forward handles are
checked against the completed registration. An expression or member can
name only an original algorithm, never a private view allocated later. -/

namespace RustM4.Host.Bounds

open Aeneas.Std katlang_kernel

def Located : Option graph.Site → Prop
  | none => True
  | some s => s.span.start.val ≤ s.span.end.val

def Term (g : graph.Graph) (count : Nat) : graph.Term → Prop
  | .Number .. | .Boolean .. | .Empty => True
  | .Text n _ | .Read n | .Parameter n => n.val < g.names.words.val.length
  | .Block i => i.val < count
  | .List r | .Capture r => r.val < g.rows.val.length
  | .Call n r | .Select n r => n.val < g.nodes.val.length ∧ r.val < g.rows.val.length
  | .Unary _ n | .Spread n _ => n.val < g.nodes.val.length
  | .Binary _ a b => a.val < g.nodes.val.length ∧ b.val < g.nodes.val.length
  | .Comparison first links => first.val < g.nodes.val.length ∧ links.val < g.links.val.length
  | .Dot receiver nm _ args fallback =>
    receiver.val < g.nodes.val.length ∧ nm.val < g.names.words.val.length ∧
    fallback.val < g.nodes.val.length ∧ ∀ r ∈ args, r.val < g.rows.val.length
  | .Hole | .Grace .. => False

def Pattern (g : graph.Graph) (p : graph.Pattern) :=
  (match p.kind with
  | .Bind b => b.name.val < g.names.words.val.length
  | .Text n => n.val < g.names.words.val.length
  | .Number .. | .Boolean .. => True
  | .List ps | .Sequence ps | .Unpack ps => ps.val < g.patterns.val.length) ∧ Located p.written

def Body (g : graph.Graph) (count : Nat) (a : graph.Algorithm) :=
  a.opens.val < g.rows.val.length ∧ a.output.val < g.rows.val.length ∧
  a.parameters.val < g.patterns.val.length ∧
  (∀ p ∈ a.parent, p.val < g.levels.val.length) ∧
  (match a.kind with
  | .Alias target _ _ => target.val < g.nodes.val.length
  | _ => True) ∧
  ∀ arm ∈ a.arms.val, arm.body.val < count ∧ arm.patterns.val < g.patterns.val.length

def Policy (n : graph.Names) : host.Access → Prop
  | .Captured ns owners =>
    (∀ i ∈ ns.val, i.val < n.words.val.length) ∧
    ∀ v ∈ owners, ∀ k ∈ v.val, k.name.val < n.words.val.length
  | _ => True

def Starts (g : graph.Graph) (count : Nat) : host.Entry → Prop
  | .Algorithm i => i.val < count
  | .Expression i => i.val < g.nodes.val.length

def Declarations (g : graph.Graph) (a : Slice host.Access) (count : Nat) :=
  (∀ body ∈ g.bodies.val, Body g count body) ∧
  (∀ p ∈ g.members.val, p.name.val < g.names.words.val.length ∧ p.body.val < count ∧
    Located p.site) ∧ ∀ x ∈ a.val, Policy g.names x

def Valid (g : graph.Graph) (a : Slice host.Access) (count : Nat) (entry : host.Entry) :=
  Starts g count entry ∧
  (∀ e ∈ g.nodes.val, Term g count e.term ∧ Located e.site) ∧
  (∀ r ∈ g.rows.val, ∀ i ∈ r.val, i.val < g.nodes.val.length) ∧
  (∀ v ∈ g.links.val, ∀ l ∈ v.val, l.operand.val < g.nodes.val.length) ∧
  (∀ ps ∈ g.patterns.val, ∀ p ∈ ps.val, Pattern g p) ∧ Declarations g a count

end RustM4.Host.Bounds
