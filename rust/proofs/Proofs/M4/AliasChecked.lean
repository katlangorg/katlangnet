import Proofs.M4.AliasContexts
import Proofs.M4.AliasRefused
import Proofs.M4.AliasAllowed

namespace RustM4.Host.AliasPair

open Aeneas.Std katlang_kernel

def checked (cycle : Bool) : Result admission.Verdict := do
  let (node,input) ← built cycle
  let decision ← host.submit input (.Expression node)
  .ok decision.result

/-- Only the binding for z in the right block varies. The written
target responsible for the back edge owns the reported source span. -/
theorem submitted_verdict (cycle : Bool) :
    checked cycle = .ok (if cycle then problem else .Admitted) := by
  simp only [checked,constructed,bind_ok,uncurry_apply_pair]
  cases cycle
  · exact allowed
  · exact refused

end RustM4.Host.AliasPair
