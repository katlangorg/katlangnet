import Relations.M4.RolePaths

/-! Only the declaration that a written call invokes contributes an
output marker. A bare name or path is its own callee unless it was
lowered. A known namespace names a declaration only at a member ingress. -/

namespace RustM4.Roles

open Aeneas.Std katlang_kernel «structure» signature

def inner : graph.Term → Option graph.Node
  | .Grace n _ _ => some n
  | _ => none

inductive Plain (g : graph.Graph) : graph.Node → graph.Node → graph.Expression → Prop
  | here {n : graph.Node} {e : graph.Expression}
      (read : g.nodes.val[n.val]? = some e) (endAt : inner e.term = none) :
      Plain g n n e
  | grace {n : graph.Node} {e : graph.Expression} {next raw value}
      (read : g.nodes.val[n.val]? = some e) (link : inner e.term = some next)
      (tail : Plain g next raw value) : Plain g n raw value

/-- The name or path whose callable a written call invokes. -/
def reaches (g : graph.Graph) (f : Facts) (n : graph.Node) (pick : Option graph.Node) :
    graph.Term → Prop
  | .Call callee _ => ∃ i e, Plain g callee i e ∧ pick = if bare e.term then some i else none
  | .Dot _ _ _ list lex => ∃ r : Reference, f.references.val[n.val]? = some r ∧
    match r.route with
    | .Declared _ => pick = if list.isSome then some n else none
    | .Extension .Always => ∃ i e, Plain g lex i e ∧ pick = some i
    | _ => pick = none
  | _ => pick = none

def Invoked (g : graph.Graph) (f : Facts) (root : graph.Node) (pick : Option graph.Node) : Prop :=
  ∃ n e, Plain g root n e ∧ reaches g f n pick e.term

/-- A member call keeps its own arguments, so its receiver fact is not
that of the member. -/
def Space (g : graph.Graph) (f : Facts) (n : graph.Node) (space : Namespace) : Prop :=
  ∃ e : graph.Expression, ∃ r : Reference,
    g.nodes.val[n.val]? = some e ∧ f.references.val[n.val]? = some r ∧
    match e.term with
    | .Dot _ _ _ (some _) _ =>
      match r.route with
      | .Declared m => ∃ p : graph.Property, ∃ t : Summary, g.members.val[m.val]? = some p ∧
          f.summaries.val[p.body.val]? = some t ∧ space = t.surface
      | _ => space = .Value
    | _ => space = r.receiver

def carrier (env : scope.Scopes) (space : Namespace)
    (decl : Option graph.Member) : Prop :=
  match space with
  | .Known i => ∃ l : scope.Level, env.levels.val[i.val]? = some l ∧
    decl = match l.ingress with
      | some (.Member m) => some m
      | _ => none
  | _ => decl = none

def outputMarker (g : graph.Graph) (decl : Option graph.Member) (choice : Option graph.Member) : Prop :=
  match decl with
  | some i => ∃ p : graph.Property, g.members.val[i.val]? = some p ∧
    choice = if p.marker.isSome then some i else none
  | none => choice = none

def Mark (g : graph.Graph) (refs : References) (n : graph.Node) (choice : Option graph.Member) : Prop :=
  match written refs.map n with
  | none => choice = none
  | some raw => ∃ e : graph.Expression, ∃ r : Reference, ∃ f,
    g.nodes.val[n.val]? = some e ∧ refs.facts.references.val[raw.val]? = some r ∧
    (if bare e.term && r.lowered.isNone && (member g refs n).isSome then
      ∃ m x, Plain g raw m x ∧ f = some m
     else Invoked g refs.facts raw f) ∧
    match f with
    | none => choice = none
    | some i => ∃ space decl, Space g refs.facts i space ∧
      carrier refs.scopes space decl ∧ outputMarker g decl choice

end RustM4.Roles
