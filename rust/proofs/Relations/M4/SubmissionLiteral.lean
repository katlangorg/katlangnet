import Relations.Document
import Relations.Notices
import Relations.M4.Written

namespace RustM4.Host.Input

open Aeneas.Std katlang_kernel RustM3

/-- On the host boundary a sign is supplied separately and E denotes e.
A complete spelling has one magnitude spanning the whole input, followed
by EOF. The scanner history includes errors beyond the diagnostic cap. -/
def exponent (u : U16) : U16 := if u = 69#u16 then 101#u16 else u

def fields (size : Nat) (ts : List lexer.Token) (ns : List (Nat × Nat))
    (ds : List diagnostics.Diagnostic) : Option (Nat × Nat) :=
  if ts.length = 2 ∧ ds.any errorBit = false then
    match ts[0]? with
    | none => none
    | some t =>
      if t.span.start.val = 0 ∧ t.span.end.val = size then
        match t.payload with
        | .Number i => ns[i.val]?
        | _ => none
      else none
  else none

def Decodes (s : Bool) (out : Option graph.Number) : Option (Nat × Nat) → Prop
  | none => out = none
  | some (c,q) => ∃ n, out = some n ∧ FiniteRecord s c q n

def Literal (text : Slice U16) (s : Bool) (out : Option graph.Number) : Prop :=
  if text.val.length ≤ 2097152 then
    ∃ (input : Slice U16), ∃ ts ns ds,
      input.val = text.val.map exponent ∧ Lex.Document input ts ns ds ∧
        Decodes s out (fields text.val.length ts ns ds)
  else out = none

end RustM4.Host.Input
