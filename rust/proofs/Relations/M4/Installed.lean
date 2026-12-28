import Relations.M4.Forwarding

/-! The installed plan belongs to one declaring instance. Within the plan
the first occurrence of a binding name supplies its mode. A pre-existing
decision for an owner and name has priority over every new binding. -/

namespace RustM4.Forwarding

open Aeneas.Std katlang_kernel Ownership

def matchesAt (owner i : graph.Instance) (n : graph.Name) (p : graph.Pattern) : Supply :=
  match p.kind with
  | .Bind b => if i = owner ∧ n = b.name then some ⟨owner,b.mode⟩ else none
  | _ => none

def installed (owner i : graph.Instance) (n : graph.Name) (prior : Supply)
    (ps : List graph.Pattern) : Supply :=
  prior.or (ps.findSome? (matchesAt owner i n))

def Extends (owner : graph.Instance) (ps : List graph.Pattern)
    (r u : rewrite.Rewrites) : Prop :=
  u = {r with lifted := u.lifted} ∧
  ∀ i n prior, Exact r.lifted i n prior → Exact u.lifted i n (installed owner i n prior ps)

def chosen (s : signature.Signature) (plans : List signature.seal.Plan) :
    Option signature.seal.Plan :=
  match s with
  | .Known (.Equation k) => plans[k.val]?
  | _ => none

end RustM4.Forwarding
