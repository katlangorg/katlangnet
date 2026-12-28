import Relations.M4.Pruning

namespace RustM4.Support

open Aeneas.Std katlang_kernel

def space (s : Reading) (ks : List Key) : Prop :=
  ∀ k ∈ ks, k.val < s.classes.val.length ∧ k.val < s.unassigned.val.length

def Value (s : Reading) (k : Key) (x : Choice) : Prop :=
  s.classes.val[k.val]? = some (x.getD false) ∧ s.unassigned.val[k.val]? = some x.isNone

structure Marked (s t : Reading) (ks : List Key) (xs : Bits) : Prop where
  data : t = {s with classes := t.classes, unassigned := t.unassigned}
  size : t.classes.val.length = s.classes.val.length ∧ t.unassigned.val.length = s.unassigned.val.length
  fresh : List.Forall₂ (Value t) ks xs
  rest : ∀ k : Key, k ∉ ks → t.classes.val[k.val]? = s.classes.val[k.val]? ∧
    t.unassigned.val[k.val]? = s.unassigned.val[k.val]?

end RustM4.Support
