import Relations.M4.FixedMiss

/-! The last inspection pass in MOD-10. A pending level inherits
stability from its lexical parent. A module-dependent open spoils
the chain even in a written body. A module-dependent use in that
body cannot by itself change its written list. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel

/-- Valid addresses and parent-before-child order. No condition on
the initial values of any of the flags. -/
inductive FlagOrder (g : graph.Graph) (s : scope.Scopes) : List graph.Instance → Prop
  | nil : FlagOrder g s []
  | cons {i : graph.Instance} {l a rest} :
      s.levels.val[i.val]? = some l → g.bodies.val[i.val]? = some a → i ∉ rest →
      (∀ j : graph.Instance, l.parent = some j →
        j ∉ i::rest ∧ j.val < s.levels.val.length) →
      FlagOrder g s rest → FlagOrder g s (i::rest)

def Inherits (s : scope.Scopes) (parent : Option graph.Instance) (b : Bool) : Prop :=
  match parent with
  | none => b = true
  | some i => ∃ l, s.levels.val[i.val]? = some l ∧ b = l.fixed_list

def independent (l : scope.Level) (kind : graph.Definition) (outer : Bool) : Bool :=
  if l.opens_module then false
  else match kind with
  | .Branch | .Written => outer
  | _ => !l.reaches && outer

def listed (l : scope.Level) (kind : graph.Definition) (outer : Bool) : scope.Level :=
  if l.region = 0#usize then l
  else {l with fixed_list := independent l kind outer}

/-- Read the parent flag on the *final* table. The other fields of
every level and all entries outside the supplied order survive. -/
structure Classified (g : graph.Graph) (s t : scope.Scopes) (ids : List graph.Instance) : Prop where
  untouched : ∀ i : graph.Instance, i ∉ ids → t.levels.val[i.val]? = s.levels.val[i.val]?
  entry : ∀ i : graph.Instance, i ∈ ids → ∀ l a,
    s.levels.val[i.val]? = some l → g.bodies.val[i.val]? = some a →
    ∃ b, Inherits t l.parent b ∧ t.levels.val[i.val]? = some (listed l a.kind b)

end RustM4.FixedMiss
