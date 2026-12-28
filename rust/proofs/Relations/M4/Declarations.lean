import Relations.M4.Levels
import Relations.M4.Patterns

/-! The first binding and its written position survive later equal
names in the same pattern. Declaration admission is a separate judgment. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {α : Type}

def pick (owner a n : Usize) : List (Usize × α) → Option α
  | [] => none
  | (key,x)::rest => if a = owner ∧ n = key then some x else pick owner a n rest

def Extends (t u : scope.Index α) (owner : Usize) (entries : List (Usize × α)) : Prop :=
  ∀ a b answer, Exact t a b answer → Exact u a b (answer.or (pick owner a b entries))

def named (p : graph.Pattern) : Option (Usize × scope.Binding) :=
  match p.kind with
  | .Bind c => some (c.name,⟨c,p.written,p.origin⟩)
  | _ => none

def declared (g : graph.Graph) (m : graph.Member) : Option (Usize × graph.Member) :=
  g.members.val[m.val]?.map fun p => (p.name,m)

def NamesAt (g : graph.Graph) (ps : graph.Patterns)
    (xs : List graph.Pattern) : Prop :=
  ∃ v, g.patterns.val[ps.val]? = some v ∧ Patterns.Expansion g v.val xs

end RustM4.Ownership
