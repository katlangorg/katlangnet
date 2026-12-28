import Relations.M4.Offers
import Relations.M4.Consumers

/-! Q-17 and E-18. A stored name at a missed edge is read only if
extension dispatch can happen. This judgment includes the runtime
alternative and never rewrites the stored binding. -/

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel «structure»

def ordinary (p : prelude.Prelude) (n : graph.Name) : Bool :=
  n != p.string && n != p.invoke && n != p.arguments && n != p.algorithm

end RustM4.Lookup
