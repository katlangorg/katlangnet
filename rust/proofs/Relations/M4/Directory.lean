import Relations.M4.Declarations

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

def Recorded (g : graph.Graph) (s : scope.Scopes) (id : graph.Patterns) : Prop :=
  ∃ ps, NamesAt g id ps ∧
    ∀ n, Exact s.captures id n (pick id id n (ps.filterMap named))

def Directory (g : graph.Graph) (s : scope.Scopes) : Prop :=
  ∀ id : graph.Patterns, if s.indexed.val[id.val]? = some true then Recorded g s id
    else ∀ n, Exact s.captures id n none

end RustM4.Ownership
