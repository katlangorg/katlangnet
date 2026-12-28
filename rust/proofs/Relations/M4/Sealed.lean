import Relations.M4.Demand
import Relations.M4.RegionGate

namespace RustM4.Lifting

open Aeneas.Std katlang_kernel

/-- Aligned with every node slot, including unused and synthetic ones.
Membership depends on the final classifications and the body that owns
the resolved target. No writer may substitute a different callee. -/
inductive Marked (s : signature.Selection) (g : graph.Graph) :
    Nat → List signature.Use → List signature.Use → Prop where
  | endAt {i} : Marked s g i [] []
  | next {i : graph.Node} {u us vs} :
    Marked s g (i.val+1) us vs →
    Marked s g i.val (u::us) ({u with demand := requested s g i}::vs)

def Reads (s : signature.Selection) (g : graph.Graph) :=
  ∀ i : graph.Node, i.val < s.system.uses.val.length → Bound s g i

def Sealed (s t : signature.Selection) (g : graph.Graph) : Prop :=
  t = {s with system := {s.system with uses := t.system.uses}} ∧
  Marked s g 0 s.system.uses.val t.system.uses.val

/-- Earlier uses keep their entire record. The current unit writes
a demand at each remaining position, in order. -/
def SealedFrom (s t : signature.Selection) (g : graph.Graph) (first : Nat) : Prop :=
  t = {s with system := {s.system with uses := t.system.uses}} ∧
  ∃ vs, t.system.uses.val = s.system.uses.val.take first ++ vs ∧
    Marked s g first (s.system.uses.val.drop first) vs

inductive Parameters (s : signature.Selection) (env : scope.Scopes) (e : signature.Equation) :
    Option signature.Answer → graph.Patterns → Prop where
  | absent : Parameters s env e none e.own
  | answer {a : signature.Answer} {l : scope.Level} :
    env.levels.val[e.owner.val]? = some l →
    Parameters s env e (some a) (if blocked s l.region then e.own else a.patterns)

inductive Plans (s : signature.Selection) (g : graph.Graph) (env : scope.Scopes) :
    List signature.Equation → List (Option signature.Answer) → List Plan → Prop where
  | empty : Plans s g env [] [] []
  | step {e : signature.Equation} {entry parameters} {d : alloc.vec.Vec Demand}
      {es answers ps} : Parameters s env e entry parameters →
    d.val = targets s g e.reads.val [] → Plans s g env es answers ps →
    Plans s g env (e::es) (entry::answers) (⟨e.own,parameters,d⟩::ps)

end RustM4.Lifting
