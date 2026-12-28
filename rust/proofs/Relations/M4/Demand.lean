import Relations.M4.Cardinality
import Relations.M4.Ownership

/-! A lifted use has a resolved callee and a VALUE role. A guarded
role is enabled by the final classification of its named equation.
The empty pattern list has its reserved address zero. -/

namespace RustM4.Lifting

open Aeneas.Std katlang_kernel

abbrev Demand := signature.seal.Demand
abbrev Plan := signature.seal.Plan

def answer (s : signature.Selection) (k : signature.Key) : Option signature.Answer :=
  s.answers.val[k.val]?.join

def opened (s : signature.Selection) (k : signature.Key) : Bool :=
  ((answer s k).map (fun a => decide (a.patterns.val ≠ 0))).getD false

def enabled (s : signature.Selection) : signature.Role → Bool
  | .Value => true
  | .Callable => false
  | .Guarded k => opened s k

def active (s : signature.Selection) (r : signature.Read) : Bool :=
  (r.guard.map (opened s)).getD true

def head (s : signature.Selection) : signature.Signature → Option graph.Patterns
  | .Known (.External ps) => some ps
  | .Known (.Equation key) => (answer s key).map (·.patterns)
  | _ => none

def contract (s : signature.Selection) (id : graph.Instance) : Option graph.Patterns :=
  s.system.signatures.val[id.val]?.bind (head s)

def requested (s : signature.Selection) (g : graph.Graph)
    (n : graph.Node) : Option Demand := do
  let u ← s.system.uses.val[n.val]?
  guard (enabled s u.role)
  let c ← u.callee
  let ps ← contract s c
  let items ← g.patterns.val[ps.val]?
  guard (Cardinality.required items.val)
  pure ⟨n,c,ps⟩

def Bound (s : signature.Selection) (g : graph.Graph) (n : graph.Node) : Prop :=
  ∃ u, s.system.uses.val[n.val]? = some u ∧
    ∀ c, u.callee = some c → enabled s u.role = true →
      c.val < s.system.signatures.val.length ∧
      ∀ p, contract s c = some p → p.val < g.patterns.val.length

def targets (s : signature.Selection) (g : graph.Graph) : List signature.Read →
    List graph.Instance → List Demand
  | [],_ => []
  | r :: rs,seen =>
    if active s r && !(seen.contains r.identity) then
      (requested s g r.reference).toList ++ targets s g rs (r.identity::seen)
    else targets s g rs seen

def Known (t : scope.Index Unit) (seen : List graph.Instance) : Prop :=
  ∀ i, i ∈ seen ↔ Ownership.Entry t i 0#usize ()

end RustM4.Lifting
