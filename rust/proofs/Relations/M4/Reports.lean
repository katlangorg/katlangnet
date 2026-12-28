import Relations.Notices

/-! A diagnostic history is a single list in reporting order. The syntax
portion is never interleaved with later reports. The independent Boolean
history also includes entries which the display will never store. -/

namespace RustM4.Reporting

open Aeneas.Std katlang_kernel

def error (event : reports.Notice) : Bool :=
  match event.severity with
  | .Error => true
  | .Warning => false

def overflow (omitted : List Bool) : Option diagnostics.Severity :=
  if omitted.isEmpty then none else if omitted.any id then some .Error else some .Warning

def severity (early : List diagnostics.Diagnostic) (late : List reports.Notice) : List Bool :=
  early.map RustM3.errorBit ++ late.map error

structure Summary (s : reports.Reports) (early : List diagnostics.Diagnostic)
    (late : List reports.Notice) (cap : Nat) : Prop where
  available : s.available.val = cap - early.length
  retained : s.prefix.val = late.take (cap - early.length)
  syntaxErrors : s.syntax_errors.val = early.countP RustM3.errorBit
  errors : s.errors.val = early.countP RustM3.errorBit + late.countP error
  total : s.count.val = early.length + late.length
  dropped : s.dropped = overflow ((severity early late).drop cap)

def Preview (raw : diagnostics.Notices) (s : reports.Reports) :=
  raw.prefix.val.map (Sum.inl (β := reports.Notice)) ++ s.prefix.val.map Sum.inr

def Complete (early : List diagnostics.Diagnostic) (late : List reports.Notice) :=
  early.map (Sum.inl (β := reports.Notice)) ++ late.map Sum.inr

end RustM4.Reporting
