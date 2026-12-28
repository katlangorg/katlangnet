import Relations.M4.Partial

/-! A partial table constrains a main trial where an independent
calculation has settled. In a search for support, only a new positive
result can force a previously undecided class. A retained false class
is not itself a removed link. The separate refutation test handles
links actually removed from the proposed support. -/

namespace RustM4.Support

open Aeneas.Std katlang_kernel

abbrev Action := signature.search.Action

def known (s : Reading) (k : Key) : Choice :=
  if s.waiting.val[k.val]? = some true then none
  else (s.cells.val[k.val]?).join.map flag

def advice (support : Bool) (x seen : Choice) : Choice :=
  if support && (x.isSome || seen != some true) then none else seen

def Satisfies (i : Nat) (keys : List Key) (s : Reading) (support : Bool) (xs : Bits)
    (v : Marking) : Prop :=
  ∀ j k b, keys[j]? = some k →
    advice support (xs[i+j]?).join (known s k) = some b → v (i+j) = b

def Complete (xs : Bits) : Prop := none ∉ xs

def holes (xs : Bits) : Nat := xs.count none

def ResultOf (a b : Assignment) (action : Action) (valid : Marking → Prop) : Prop :=
  match action with
  | .Reject => ∀ v, Extends a.values.val v → ¬ valid v
  | .Again => holes b.values.val < holes a.values.val ∧
      ∀ v, Extends b.values.val v ↔ Extends a.values.val v ∧ valid v
  | .Split i => b = a ∧ b.values.val[i.val]? = some none ∧
      ∀ v, Extends a.values.val v → valid v
  | .Complete => b = a ∧ Complete b.values.val ∧
      ∀ v, Extends a.values.val v → valid v

end RustM4.Support
