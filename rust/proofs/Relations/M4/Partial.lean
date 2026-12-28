import Relations.M4.Support

/-! A classification is a total Boolean map on *positions* of the
component's links. The positional order is fixed by the links table.
Nothing constrains indices outside it. A search node represents all
classifications compatible with the choices already made. -/

namespace RustM4.Support

open Aeneas.Std katlang_kernel

abbrev Choice := Option Bool
abbrev Bits := List Choice

def Extends (xs : Bits) (v : Marking) : Prop :=
  ∀ i b, xs[i]? = some (some b) → v i = b

def release : Choice → Choice
  | some false => some false
  | _ => none

def Within (xs : Bits) (v : Marking) : Prop :=
  ∀ i, xs[i]? = some (some false) → v i = false

def Partition (a l r : Assignment) (i : Nat) : Prop :=
  l.values.val.length = a.values.val.length ∧ r.values.val.length = a.values.val.length ∧
  ∀ v, (Extends l.values.val v ↔ Extends a.values.val v ∧ v i = false) ∧
    (Extends r.values.val v ↔ Extends a.values.val v ∧ v i = true)

end RustM4.Support
