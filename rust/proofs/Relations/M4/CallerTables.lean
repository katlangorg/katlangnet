import Generated.KatlangKernel

/-! A slice and every nested vector can fit in isolation while the caller
could never store their disjoint payloads together. Count only supplied
data, before the kernel makes a copy or builds a prelude. -/

namespace RustM4.CallerTables

open Aeneas.Std katlang_kernel

def resources : Option modules.source.Inputs → List modules.source.Resource
  | none => []
  | some table => table.resources.val

def responseUnits : modules.source.Response → Nat
  | .Source s | .Failed s => s.val.length
  | .Cancelled => 0

def operationUnits (op : prelude.Operation) : Nat :=
  op.name.val.length + (op.parameters.val.map (·.val.length)).sum

def resourceUnits (r : modules.source.Resource) : Nat :=
  r.canonical.val.length + (r.aliases.val.map (·.val.length)).sum + responseUnits r.response

/-- Each operation, resource, parameter and alias occupies at least
sixteen bytes on the native 64-bit target even for an empty spelling.
Charge two bytes per UTF-16 unit in the owned buffers. The root text
may be borrowed so this bound does not count it a second time.
This necessary address-space bound gives no guarantee of allocation. -/
def Fits (ops : Slice prelude.Operation) (inputs : Option modules.source.Inputs) : Prop :=
  let rs := resources inputs
  let headers := ops.val.length + rs.length +
    (ops.val.map (·.parameters.val.length)).sum + (rs.map (·.aliases.val.length)).sum
  16 * headers + 2 * ((ops.val.map operationUnits).sum + (rs.map resourceUnits).sum) ≤ Usize.max

end RustM4.CallerTables
