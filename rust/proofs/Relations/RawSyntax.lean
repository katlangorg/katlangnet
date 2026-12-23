import Relations.Layout

/-! Supplemental source syntax. A value of Expression is a finite tree.
No syntax rule can mention an arena offset, including in an error.
Numbers refer to the ordered lexical magnitude table. Span, Kind and
Grouping are data alphabets. The declaration list distinguishes a
property with an omitted list from a single clause with zero parameters. -/

namespace RustM3.Syntax

open Aeneas.Std katlang_kernel lexer

abbrev Span := source.Span

inductive NameKind where
  | fixed
  | collect (mark : Span)
  | metaRef

inductive Pattern where
  | bind (id : Span) (kind : NameKind)
  | hole (serial : Nat)
  | num (negative : Bool) (record : Nat) (s : Span)
  | string (content : Span) (s : Span)
  | boolean (value : Bool) (s : Span)
  | seq (items : List Pattern) (s : Option Span)
  | list (items : List Pattern) (s : Option Span)

structure Site where
  extent : Option Span
  written : Option Span
  depth : Nat

def atSpan (s : Span) (depth : Nat := 0) : Site := ⟨some s,some s,depth⟩

structure Head where
  parameters : List Pattern
  nameSpan : Span
  headSpan : Span
  whole : Span
  recovered : Bool
  isPublic : Bool
  marked : Option Span

structure Family where
  kind : raw.Grouping
  isPublic : Bool
  marked : Option Span

mutual
  inductive Expression where
    | mk (form : Form) (site : Site)
  inductive Form where
    | num (record : Nat)
    | string (content : Span) (recovered : Bool)
    | boolean (b : Bool)
    | empty
    | resolve (spelling : Span)
    | placeholder
    | load
    | grace (e : Expression) (before after : Nat)
    | capture (items : List Expression)
    | list (items : List Expression)
    | block (body : Scope)
    | call (f : Expression) (args : List Expression)
    | dot (recv : Expression) (member : Span) (args : Option (List Expression)) (fallback : Expression)
    | project (e : Expression) (items : List Expression)
    | spread (e : Expression) (markerSpan : Span)
    | unary (op : Kind) (operand : Expression)
    | binary (op : Kind) (a b : Expression)
    | comparison (first : Expression) (links : List (Kind × Expression))
  inductive Scope where
    | mk (opens : List Expression) (members : List Declaration)
        (output : List Expression) (writtenBlock : Bool)
  inductive Declaration where
    | single (id : Span) (body : Scope) (isPublic : Bool) (marked : Option Span)
    | clauses (group : Family) (first : Arm) (rest : List Arm)
    | assignment (serial writtenRow : Nat) (targets : List Pattern) (body : Scope)
  inductive Arm where
    | mk (head : Head) (body : Scope)
end

def Expression.form : Expression → Form
  | .mk f _ => f

def Expression.site : Expression → Site
  | .mk _ s => s

def isSpread : Expression → Bool
  | .mk (.spread ..) _ => true
  | _ => false

def widen (g : Span) (e : Expression) : Expression :=
  let loc := match e.form with
    | .resolve _ | .grace .. => e.site.extent
    | _ => some g
  .mk e.form ⟨loc,some g,e.site.depth⟩

def group (s : Span) (es : List Expression) : Expression := match es with
  | [] => .mk .empty (atSpan s)
  | [e] => if isSpread e then .mk (.capture es) (atSpan s) else widen s e
  | _ => .mk (.capture es) (atSpan s)

def dot (s : Site) (r : Expression) (member : Span)
    (args : Option (List Expression)) (f : Expression) : Expression :=
  .mk (if isSpread r then .call f (r :: args.getD []) else .dot r member args f) s

end RustM3.Syntax
