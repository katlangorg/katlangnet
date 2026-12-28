import Relations.Observation

/-! Binding position at the evaluator boundary. This observation reads
the admitted graph directly, without searching source text, running
projection, or interpreting a raw worksheet. -/

namespace RustM4.Items

open Aeneas.Std katlang_kernel

def names (titleAt : graph.Name) (p : graph.Pattern) : Prop :=
  ∃ binder : graph.Capture, p.kind = .Bind binder ∧ binder.name = titleAt

def FirstAt (titleAt : graph.Name) (ps : List graph.Pattern) (i : Nat) : Prop :=
  (∃ p, ps[i]? = some p ∧ names titleAt p) ∧
  ∀ j, j < i → ∀ p, ps[j]? = some p → ¬names titleAt p

def Selected (g : graph.Graph) (id : graph.Instance) (i : Usize) : Prop :=
  ∃ root m p a rows n expr params titleAt,
    g.bodies.val[id.val]? = some root ∧ root.properties.val[0]? = some m ∧
    g.members.val[m.val]? = some p ∧ g.bodies.val[p.body.val]? = some a ∧
    g.rows.val[a.output.val]? = some rows ∧ rows.val = [n] ∧
    g.nodes.val[n.val]? = some expr ∧ expr.term = .Parameter titleAt ∧
    g.patterns.val[a.parameters.val]? = some params ∧ FirstAt titleAt params.val i.val

def Agrees (g : graph.Graph) (id : graph.Instance) : elaboration.Program → Prop
  | .Literal _ => True
  | .Call proc _ _ => match proc.body with
    | .Constant _ => True
    | .Parameter index => Selected g id index

end RustM4.Items
