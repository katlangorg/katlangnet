import Relations.M4.Consumers

namespace RustM4

open Aeneas.Std katlang_kernel

namespace Roles

/-- Only the statically positioned second argument supplies the callback.
Positions that cannot be known yet also avoid an eager value demand. -/
theorem callback (pos : Usize) (known : Bool) :
    signature.roles.position .Callback pos known = .ok (valueSlot pos known) := by
  cases known <;> simp [signature.roles.position,valueSlot]

end Roles

namespace Lookup

open «structure»

theorem use_name (r : Route) :
    exposure.collect.reads_fallback r = .ok (readsName r) := by
  cases r <;> simp [exposure.collect.reads_fallback,readsName]

end Lookup
end RustM4
