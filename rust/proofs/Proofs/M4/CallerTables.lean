import Relations.M4.CallerTables

namespace RustM4.CallerTables

open Aeneas.Std katlang_kernel

private theorem floor : 65536 ≤ Usize.max := by
  rcases Usize.bounds_eq with h|h <;> rw [h] <;> simp [U32.max,U64.max,U32.numBits,U64.numBits]

/-- Leave space for the fixed builtins and all names supplied by the
caller. Prelude installation and the subsequent passes still need proofs. -/
theorem room {ops : Slice prelude.Operation} {inputs : Option modules.source.Inputs}
    (h : Fits ops inputs) :
    ops.val.length + (ops.val.map (·.parameters.val.length)).sum + 256 ≤ Usize.max ∧
    (resources inputs).length + (resources inputs |>.map (·.aliases.val.length)).sum + 256 ≤ Usize.max ∧
    (ops.val.map operationUnits).sum + ((resources inputs).map resourceUnits).sum < Usize.max := by
  have := floor
  simp only [Fits] at h
  omega

theorem impossible {ops : Slice prelude.Operation} (full : ops.val.length = Usize.max)
    (inputs : Option modules.source.Inputs) : ¬Fits ops inputs := by
  intro h
  have := (room h).1
  omega

theorem empty {ops : Slice prelude.Operation} (emptyOps : ops.val = [])
    {inputs : Option modules.source.Inputs} (emptyResources : resources inputs = []) :
    Fits ops inputs := by
  simp [Fits,emptyOps,emptyResources]

/-- A nonempty caller with an operation, a parameter, a resource and
an alias. The response can carry either source or failure text. -/
theorem single {ops : Slice prelude.Operation} {op : prelude.Operation}
    {inputs : Option modules.source.Inputs} {r : modules.source.Resource}
    (one : ops.val = [op]) (present : resources inputs = [r])
    (parameter : op.parameters.val.length = 1) (aliasCount : r.aliases.val.length = 1)
    (units : operationUnits op + resourceUnits r ≤ 8192) : Fits ops inputs := by
  have := floor
  simp [Fits,one,present,parameter,aliasCount]
  omega

end RustM4.CallerTables
