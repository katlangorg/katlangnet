import Relations.M4.Wiring

/-! A class is identified by its exact contents in this catalog.
The two handles are a sort and an arena address, never a hash of the
class. The relation below also tolerates different sharing of occurrences. -/

namespace RustM4.Written

open Aeneas.Std katlang_kernel

def Holds (s : admission.written.Shapes) (tag index : Usize) (k : catalog.Key) (id : Usize) :=
  Class s tag index id ∧ s.classes.keys.val[id.val]? = some k

def Available (s : admission.written.Shapes) (tag index : Usize) : Prop :=
  ¬∃ x, Class s tag index x

def Extends (s t : admission.written.Shapes) : Prop :=
  ∀ tag i k id, Holds s tag i k id → Holds t tag i k id

structure Limit (s : admission.written.Shapes) (n : Nat) : Prop where
  catalog : s.classes.keys.val.length + n ≤ Usize.max
  table : s.table.entries.val.length + n ≤ Usize.max

end RustM4.Written
