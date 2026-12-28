import Relations.M4.Obligations

/-! Source has no submitted parent levels. It evaluates a block expression
in the rewritten graph. The walk for structural safety includes pending
clauses. The declaration walk excludes each pending body and its contents
until the body is selected. -/

namespace RustM4.Completion

open Aeneas.Std katlang_kernel

def available (g : graph.Graph) : Structural.Part → Bool
  | .Body i => match g.bodies.val[i.val]? with
    | some a => !a.pending
    | none => false
  | _ => true

structure Active (g : graph.Graph) (i : graph.Node) (r : ParentGraph.Network) : Prop where
  start : .Expr i ∈ r.nodes
  direct : ∀ p ∈ r.nodes, ∃ es, Structural.Children g true p es ∧
    r.children p = es.filter (fun e => available g e.part)
  closed : ∀ p ∈ r.nodes, ∀ e ∈ r.children p, e.part ∈ r.nodes

def FirstVerdict (g : graph.Graph) (i : graph.Node) (access : Slice host.Access)
    (r : ParentGraph.Network) (v : admission.Verdict) : Prop :=
  ∃ conflict, Written.Keys.FirstConflict g access r (.Expr i) conflict ∧
    match conflict with
    | some c => ∃ loc, Admit.blame g c = some loc ∧ v = .Refused ⟨.Declaration c,loc⟩
    | none => ∀ xs, ParentGraph.Tour r [] [.Expr i] xs →
      match xs.findSome? (Admit.Walk.sameLevel g) with
      | some m => ∃ p, g.members.val[m.val]? = some p ∧ v = .Refused ⟨.Duplicate m,p.site⟩
      | none => HostRules.Stopped g (.Expression i) v ∨ HostRules.Validated g r (.Expression i) v

/-- Source admission gets an empty host access vector. The expression
wrapping the actual root is the last allocation made by check_root.
Check the structure first and then the first conflict, duplicate and
remaining admission rules on that same expression. -/
def SourceDecision (g : graph.Graph) (id : graph.Instance) (v : admission.Verdict) : Prop :=
  ∃ (i : graph.Node) (x : graph.Expression) (d : Structural.Diagram), i.val + 1 = g.nodes.val.length ∧
    g.nodes.val[i.val]? = some x ∧ x.term = .Block id ∧ x.site = none ∧
    g.levels.val = [] ∧ Structural.Layout g .Evaluation d ∧ .Expr i ∈ d.nodes ∧
    ((¬Structural.Below d (.Expr i) 300 ∧ ∃ err, v = .Structure err ∧
      Structural.FirstRefusal g .Evaluation d 300#usize (.Expr i) err) ∨
     (Structural.Below d (.Expr i) 300 ∧
      ∃ (r : ParentGraph.Network) (access : Slice host.Access), Active g i r ∧ access.val = [] ∧
        FirstVerdict g i access r v))

end RustM4.Completion
