import Relations.Heads
import Relations.Kind

/-! A declaration is a syntactic judgement on an unconsumed suffix.
It determines the introducer, including malformed but recognizable
heads (reserved Boolean, Grace on a property, and misplaced markers).
The recursive premises refer only to strictly later positions. -/

namespace RustM3.Layout

open Aeneas.Std katlang_kernel lexer layout

def boolean : Kind → Bool
  | .KeywordTrue | .KeywordFalse => true
  | _ => false

def target : Head → Bool
  | .Property | .Binding => true
  | _ => false

def graceful : Head → Bool
  | .Property | .GracedProperty | .PublicProperty => true
  | _ => false

def published (t : Token) : Head → Head
  | .Open => .PublicOpen
  | .Property => .PublicProperty
  | .Clause r => .PublicClause r
  | .Reserved r => if boolean t.kind then .Reserved r else .None
  | _ => .None

def named (k : Kind) : Prop :=
  k = .Identifier ∨ k = .KeywordTrue ∨ k = .KeywordFalse

def starter (k : Kind) : Prop :=
  named k ∨ k = .KeywordOpen ∨ k = .KeywordPublic ∨ k = .Tilde ∨ k = .Star

def clauseLabel (k : Kind) : Option Index → Head
  | none => .None
  | some r => if boolean k then .Reserved r else .Clause r

def nameRole (i : Usize) (first stop next : Token) (suffix : Head) (arm : Option Index) : Head :=
  if stop.kind = .Equals ∧ stop.line = first.line then
    if boolean first.kind then .Reserved i else .Property
  else if boolean first.kind = false ∧ stop.kind = .Comma ∧ next.line = first.line ∧ target suffix then
    .Binding
  else clauseLabel first.kind arm

inductive Role (p : Page) : Nat → Head → Prop where
  | other {i} : ¬starter (p.word i).kind → Role p i .None
  | opening {i} : (p.word i).kind = .KeywordOpen → Role p i .Open
  | identifier (i : Usize) {j suffix r} :
    named (p.word i.val).kind → After p i.val j →
    Role p (j+1) suffix → MaybeClose p i.val r →
    Role p i.val (nameRole i (p.word i.val) (p.word j) (p.word (j+1)) suffix r)
  | exposed {i suffix} : (p.word i).kind = .KeywordPublic → Role p (i+1) suffix →
    Role p i (if (p.word i).line = (p.word (i+1)).line
      then published (p.word (i+1)) suffix else .None)
  | collector {i suffix} : (p.word i).kind = .Star → Role p (i+1) suffix →
    Role p i (if (p.word (i+1)).line = (p.word i).line ∧ target suffix then .Binding else .None)
  | grace {i suffix} : (p.word i).kind = .Tilde → Role p (i+1) suffix →
    Role p i (if (p.word i).line = (p.word (i+1)).line ∧ graceful suffix
      then .GracedProperty else .None)

end RustM3.Layout
