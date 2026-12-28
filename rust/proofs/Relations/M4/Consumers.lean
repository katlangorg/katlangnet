import Generated.KatlangKernel

/-! Two uses where syntax contains more names than a value demand
can reach. Position is zero based. -/

namespace RustM4

open Aeneas.Std katlang_kernel

namespace Roles

def valueSlot (pos : Usize) (known : Bool) : Bool :=
  known && pos != 1#usize

end Roles

namespace Lookup

open «structure»

def readsName : Route → Bool
  | .Extension _ => true
  | .Declared _ | .Intrinsic _ _ | .BranchOnly _ | .Failure | .Pending => false

end Lookup
end RustM4
