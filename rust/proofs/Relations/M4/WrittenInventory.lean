import Relations.M4.WrittenLabels

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel Structural

open ParentGraph Admit.Walk

def Addresses (g : graph.Graph) (xs : List Part) (tag i : Usize) : Prop :=
  (tag = 0#usize ∧ (.Expr i : Part) ∈ xs) ∨
  (tag = 1#usize ∧ ∃ b, (.Rows i b : Part) ∈ xs) ∨
  (tag = 2#usize ∧ (.Patterns i : Part) ∈ xs) ∨
  (tag = 3#usize ∧ (.Body i : Part) ∈ xs) ∨
  (tag = 4#usize ∧ (.Body i : Part) ∈ xs ∧
     ∃ a, g.bodies.val[i.val]? = some a ∧ a.kind = .Family)

/-- Labels are arbitrary. Only their equality on reachable fields is significant. -/
def Faithful (g : graph.Graph) (acc : Slice host.Access) (xs : List Part) (l : Labels) :=
  ∀ tag i j, Addresses g xs tag i → Addresses g xs tag j →
    (l tag i = l tag j ↔ description g acc l tag i = description g acc l tag j)

def format (l : Labels) (i : graph.Instance) (a : graph.Algorithm) : Form :=
  match a.kind with
  | .Family => .family (l 4#usize i)
  | .Alias node ref _ => .link (l 0#usize node) ref
  | _ => .rows (l 2#usize a.parameters) (l 1#usize a.output)

def Item (g : graph.Graph) (l : Labels) (id : Step) (o : Occurrence) : Prop :=
  ∃ a, g.bodies.val[id.1.val]? = some a ∧ a.identity = id.2 ∧
    o = ⟨id.1,id.2,l 3#usize id.1,l 1#usize a.opens,format l id.1 a⟩

/-- Declaration order, raw identity and independently specified field labels.
Repeated declarations are compared with the first, in observation order. -/
def Inventory (g : graph.Graph) (acc : Slice host.Access) (xs : List Part)
    (os : List Occurrence) : Prop :=
  ∃ l, Faithful g acc xs l ∧ List.Forall₂ (Item g l) (xs.filterMap (written g)) os

def FirstConflict (g : graph.Graph) (acc : Slice host.Access) (d : Network)
    (root : Part) (first : Option admission.Conflict) : Prop :=
  ∃ xs os, Tour d [] [root] xs ∧ Inventory g acc xs os ∧
    first = selected (differences [] os)

end RustM4.Written.Keys
