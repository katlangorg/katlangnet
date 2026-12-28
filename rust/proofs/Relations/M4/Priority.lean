import Relations.M4.Errors

/-! The declaration check may need an alias target for blame. The outer
option distinguishes an invalid handle from a valid unlocated occurrence.
Duplicates always use the repeated occurrence. -/

namespace RustM4.Admit

open Aeneas.Std katlang_kernel

def start : host.Entry → preflight.Part
  | .Expression n => .Expr n
  | .Algorithm i => .Body i

def aliasPart : admission.Field → Bool
  | .AliasTarget | .AliasKind | .AliasOpens | .AliasDeclarations => true
  | _ => false

def blame (g : graph.Graph) (c : admission.Conflict) : Option (Option graph.Site) := do
  if aliasPart c.field then
    let a ← g.bodies.val[c.next.val]?
    match a.kind with
    | .Alias target _ _ => (g.nodes.val[target.val]?).map (·.site)
    | _ => some none
  else some none

abbrev Core := Except KatLang.AdmissionViolation Unit

def Follows (n : Labels) (g : graph.Graph) (r : admission.Verdict) (x : Core) : Prop :=
  match r,x with
  | .Admitted,.ok () => True
  | .Refused f,.error v => means n g f.violation = some v
  | _,_ => False

inductive Stage where
  | program (e : KatLang.Expr)
  | algorithm (a : KatLang.Algorithm) (label : KatLang.Ident)

def submitted : Stage → KatLang.Expr
  | .program e => e
  | .algorithm a _ => .algorithmExpr a

def tested : Stage → Core
  | .program e => KatLang.checkProgramAdmission e
  | .algorithm a k => KatLang.checkAlgorithmAdmission a k

def bodyTest : Stage → Core
  | .program e => KatLang.validateExprTree e [] e.aliasCount
  | .algorithm a k => KatLang.validateAlgorithmTree a k [] a.aliasCount

def judged (stage : Stage) : Core :=
  let e := submitted stage
  match KatLang.hostTokenViolation? e with
  | some v => .error v
  | none =>
    match KatLang.declarationViolation? e with
    | some v => .error v
    | none =>
      match KatLang.duplicateNameViolation? e with
      | some v => .error v
      | none => bodyTest stage

end RustM4.Admit
