import Relations.SyntaxLanguage

/-! Host refusals are separate observations. A verdict on bounded parsing
does not assign a grammatical error to a worksheet whose structure could
not be processed under this profile. These flags read *all* reports. -/

namespace RustM3.Host

open Aeneas.Std katlang_kernel Grammar Storage diagnostics

inductive Verdict where
  | clean
  | malformed
  | limited

def classify (l : Limits) (blocked : Bool) : Verdict :=
  if l.source || l.nesting || l.chain || l.structure then .limited
  else if blocked then .malformed else .clean

def noneSet : Limits := ⟨false,false,false,false⟩

def count (l : Limits) := l.source.toNat + l.nesting.toNat + l.chain.toNat + l.structure.toNat

def flags (d : Detail) : Limits :=
  match d with
  | .simple .Nesting _ => ⟨false,true,false,false⟩
  | .simple .Chain _ => ⟨false,false,true,false⟩
  | .simple .Structure _ => ⟨false,false,false,true⟩
  | _ => noneSet

def noted (m : Message) := flags m.detail

def policy (ds : List Diagnostic) (ms : List Message) : Limits :=
  let initial := limits ds
  ⟨initial.source,
   initial.nesting || ms.any (fun m => (noted m).nesting),
   initial.chain || ms.any (fun m => (noted m).chain),
   initial.structure || ms.any (fun m => (noted m).structure)⟩

def verdict (doc : raw.Document) : Verdict :=
  classify doc.diagnostics.limits (decide (0 < doc.diagnostics.errors.val))

def Decision (text : Units) (profile : reader.Profile) (v : Verdict) : Prop :=
  ∃ ts ns ds out, Lex.Document text ts ns ds ∧ language text ts ns profile out ∧
    classify (policy ds out.reports) (ds.any errorBit || out.reports.any isError) = v

def HostReports : Prop :=
  ∀ text profile, ∃ ts ns ds out, Lex.Document text ts ns ds ∧ language text ts ns profile out ∧
    ∀ cap, ∃ doc, parser.parse text cap profile = .ok doc ∧ Spec language text cap profile doc ∧
      doc.diagnostics.limits = policy ds out.reports ∧
      count doc.diagnostics.limits = doc.root.isNone.toNat ∧
      ∀ v, Decision text profile v ↔ verdict doc = v

end RustM3.Host
