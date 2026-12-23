import Relations.Position
import Relations.SyntaxLanguage

/-! The formatter looks up both ends independently. An absent location
performs no lookup. Retention can add only an unlocated marker. -/

namespace RustM3.Location

open Aeneas.Std katlang_kernel lexer

def Resolved (text : Units) (ts : List Token) (offset : source.Offset) : Prop :=
  ∃ t p, ts[ts.findIdx (fun t => decide (offset.val ≤ t.span.end.val))]? = some t ∧
    t.span.start.val ≤ offset.val ∧ offset.val ≤ t.span.end.val ∧
    t.column.val + (offset.val-t.span.start.val) ≤ Usize.max ∧
    source.position text offset = .ok (.Ok p) ∧
    (p.line.val,p.column.val) = atOffset text.val offset.val ∧
    (p.line.val,p.column.val) = (t.line.val,t.column.val+(offset.val-t.span.start.val))

def Mapped (text : Units) (ts : List Token) (loc : Option source.Span) : Prop :=
  match loc with
  | none => locate text.val loc = none
  | some s => Resolved text ts s.start ∧ Resolved text ts s.end ∧
      locate text.val loc = some (atOffset text.val s.start.val,atOffset text.val s.end.val)

/-- Raw phase order and locations before and after the diagnostic cap.
The optional marker belongs to neither source phase and bears no span. -/
def ReportPositions : Prop :=
  ∀ text cap profile, ∃ d, ∃ history : List diagnostics.Diagnostic,
    parser.parse text cap profile = .ok d ∧
    Spec Grammar.language text cap profile d ∧
    Retains d.diagnostics history (min cap.val 1000) ∧
    (∀ msg ∈ history, Mapped text d.tokens.val msg.location) ∧
    (∀ msg ∈ d.diagnostics.prefix.val, Mapped text d.tokens.val msg.location) ∧
    Mapped text d.tokens.val none

end RustM3.Location
