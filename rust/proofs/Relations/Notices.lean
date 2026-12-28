import Generated.KatlangKernel

/-! The retained prefix, severity of any omission and total number of
errors are observations of the complete history in emission order. -/

namespace RustM3

open Aeneas.Std katlang_kernel diagnostics

def errorBit (d : Diagnostic) : Bool :=
  match d.severity with
  | .Error => true
  | .Warning => false

def marker (ds : List Diagnostic) : Option Severity :=
  if ds.isEmpty then none else if ds.any errorBit then some .Error else some .Warning

/-- These four observations read the complete history, including any
omitted suffix. They classify host limits separately from the language
diagnostics stored in the visible prefix. -/
def limits (history : List Diagnostic) : Limits :=
  ⟨history.any (fun d => match d.issue with | .SourceLength _ => true | _ => false),
   history.any (fun d => match d.issue with | .Syntax .Nesting => true | _ => false),
   history.any (fun d => match d.issue with | .Syntax .Chain => true | _ => false),
   history.any (fun d => match d.issue with | .Syntax .Structure => true | _ => false)⟩

structure Retains (sink : Notices) (history : List Diagnostic) (capacity : Nat) : Prop where
  bound : sink.capacity.val = capacity
  stored : sink.prefix.val = history.take capacity
  missing : sink.dropped = marker (history.drop capacity)
  errors : sink.errors.val = history.countP errorBit
  recorded : sink.limits = limits history
  total : sink.count.val = history.length
  first : sink.first_error = history.find? errorBit

/-- Preserve the M2 compact diagnostics for the two unambiguous single-error
records. A truncated prefix or any other history needs the complete document. -/
def refusal (d : raw.Document) : elaboration.Diagnostic :=
  match d.diagnostics.dropped, d.diagnostics.prefix.val with
  | none, [⟨.Syntax (.Unexpected .RParen),some s,_⟩] => .UnexpectedToken s
  | none, [⟨.Syntax .MultipleCollectors,some s,_⟩] => .InvalidCollectingBinding s
  | _, _ => .Source d

end RustM3
