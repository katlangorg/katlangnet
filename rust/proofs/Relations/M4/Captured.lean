import Relations.M4.Closure
import Relations.M4.Levels

/-! A parameter is captured at the first declaring level on the
lexical path. A family arm has the signature of its own written head.
A property with the same spelling supplies no parameter position. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel Ownership

def binderHead (l : scope.Level) (a : graph.Algorithm) : graph.Patterns :=
  match l.ingress with
  | some (.Arm _ _) => l.signature
  | _ => a.parameters

inductive Captured (s : scope.Scopes) (g : graph.Graph) (word : graph.Name) :
    Option graph.Instance → Nat → Option graph.Instance → Prop where
  | miss : Captured s g word none 0 none
  | found {i : graph.Instance} {l a x} :
      s.levels.val[i.val]? = some l → g.bodies.val[i.val]? = some a →
      Entry s.captures (binderHead l a) word x → Captured s g word (some i) 1 (some i)
  | next {i : graph.Instance} {l a steps owner} :
      s.levels.val[i.val]? = some l → g.bodies.val[i.val]? = some a →
      (¬∃ x, Entry s.captures (binderHead l a) word x) →
      Captured s g word l.parent steps owner → Captured s g word (some i) (steps+1) owner

end RustM4.Access
