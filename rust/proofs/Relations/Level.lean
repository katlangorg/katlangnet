import KatLangArityLaws
import Generated.KatlangKernel

/-!
Input and output relations for one level. KatLang owns the specifications.
The Rust tags describe only the current head of each pattern.
-/

namespace RustBinder

open Aeneas.Std
open katlang_kernel.binder
open KatLang (NeedPattern CallableParameter CallableSignature needMinimumSuppliedSlots)

/-- One immediate need pattern becomes one Rust position. -/
def classify : NeedPattern → PatternKind
  | .bind _ false => .Normal
  | .bind _ true => .Collecting
  | .metaRef _ => .Meta
  | .sequence _ => .Sequence
  | .list _ => .List
  | .unpack _ => .Unpack
  | .literal _ => .Literal

def signatureKind (p : CallableParameter) : PatternKind :=
  match p.kind with
  | .normal => .Normal
  | .collecting => .Collecting
  | .metaRef => .Meta

def signatureLevel (sig : CallableSignature) : List NeedPattern :=
  sig.parameters.map fun p => NeedPattern.ofParameter (.capture p)

/-- The only well-formedness check needed for cardinality and allocation.
Name validity, clause formation and nested levels belong to other operations. -/
abbrev Valid (ps : List NeedPattern) : Prop :=
  (ps.filter NeedPattern.isCollecting).length ≤ 1

structure Describes (layout : Layout) (ps : List NeedPattern) : Prop where
  valid : Valid ps
  positions : layout.positions.val = ps.length
  minimum : layout.fixed.val = needMinimumSuppliedSlots ps
  collector : layout.collector.map (·.val) = ps.findIdx? NeedPattern.isCollecting

/-- Rejection here is an internal layout error, never a KatLang error. -/
def Validation (ps : List NeedPattern)
    (run : Result (core.result.Result Layout LayoutError)) : Prop :=
  if Valid ps then ∃ l, run = .ok (.Ok l) ∧ Describes l ps
  else run = .ok (.Err .MultipleCollectors)

end RustBinder
