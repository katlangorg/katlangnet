import Relations.Level

/-!
M2 concrete syntax. The generated structures serve only as data carriers in
this grammar. No lexer, parser, resolver, evaluator or hypothesis about the
outcome of one occurs in the definition of a source judgement.
-/

namespace RustM2

open Aeneas.Std
open katlang_kernel

abbrev Span := source.Span
/-- Grammar terminals of the preserved M2 language. These include line
separators even though LF is trivia in the M3 token representation. -/
inductive Terminal where
  | Open | Close | Equal | Comma | Star | Line | Name | Boolean (value : Bool)

structure Tok where
  kind : Terminal
  span : Span

structure Parsed where
  worksheet : syntax.Worksheet
  unexpected_closer : Option source.Span

abbrev Text := Slice U16

def letter (n : Nat) : Prop := 65 ≤ n ∧ n ≤ 90 ∨ 97 ≤ n ∧ n ≤ 122 ∨ n = 95
def constituent (n : Nat) : Prop := letter n ∨ 48 ≤ n ∧ n ≤ 57

/-- Unicode White_Space on the BMP, except the syntactic LF. -/
def horizontal (n : Nat) : Prop :=
  n ∈ [9, 11, 12, 13, 32, 133, 160, 5760, 8232, 8233, 8239, 8287, 12288] ∨
    8192 ≤ n ∧ n ≤ 8202

def spelling (units : List U16) : String :=
  String.ofList (units.map fun u => Char.ofNat u.val)

def unitsAt (text : Text) (s : Span) : List U16 :=
  (text.val.drop s.start.val).take (s.end.val - s.start.val)

def ident (text : Text) (s : Span) : String := spelling (unitsAt text s)

def reserved : List String :=
  ["true", "false", "div", "mod", "and", "or", "xor", "not", "public", "open", "load"]

inductive Word (units : List U16) : Terminal → Prop where
  | yes : spelling units = "true" → Word units (.Boolean true)
  | no : spelling units = "false" → Word units (.Boolean false)
  | id : spelling units ∉ reserved → Word units .Name

inductive Symbol : Nat → Terminal → Prop where
  | lf : Symbol 10 .Line
  | left : Symbol 40 .Open
  | right : Symbol 41 .Close
  | star : Symbol 42 .Star
  | comma : Symbol 44 .Comma
  | equal : Symbol 61 .Equal

/-- A partition of the source into horizontal space, single characters
and maximal words. All coordinates in the grammar are UTF-16 offsets. -/
inductive Spells : Nat → List U16 → List Tok → Prop where
  | nil (i) : Spells i [] []
  | space {i u us ts} : horizontal u.val → Spells (i + 1) us ts →
      Spells i (u :: us) ts
  | symbol {i u k s us ts} : Symbol u.val k →
      s.start.val = i → s.end.val = i + 1 → Spells (i + 1) us ts →
      Spells i (u :: us) (⟨k,s⟩ :: ts)
  | word {i u rest k s us ts} : letter u.val → (∀ v ∈ rest, constituent v.val) →
      (∀ v, us.head? = some v → ¬ constituent v.val) → Word (u :: rest) k →
      s.start.val = i → s.end.val = i + (u :: rest).length →
      Spells s.end.val us ts → Spells i (u :: rest ++ us) (⟨k,s⟩ :: ts)

def extent (first last : Span) : Span := ⟨first.start,last.end⟩

/-- The subscript chooses the only legal role of a name in a leaf.
Groups overwrite the expression extent, never the identifier extent. -/
inductive Leaf : Bool → List Tok → syntax.Expression → Prop where
  | boolean {arg b s} : Leaf arg [⟨.Boolean b,s⟩] ⟨.Literal (.Boolean b),s⟩
  | empty {arg l r} : Leaf arg [⟨.Open,l⟩,⟨.Close,r⟩] ⟨.Literal .Empty,extent l r⟩
  | parameter {s} : Leaf false [⟨.Name,s⟩] ⟨.Reference s,s⟩
  | call {n l r} : Leaf true [⟨.Name,n⟩,⟨.Open,l⟩,⟨.Close,r⟩] ⟨.Nullary n,extent n r⟩
  | group {arg ts e l r} : Leaf arg ts e →
      Leaf arg (⟨.Open,l⟩ :: ts ++ [⟨.Close,r⟩]) ⟨e.term,extent l r⟩

inductive Parameter : List Tok → syntax.Parameter → Prop where
  | fixed {s} : Parameter [⟨.Name,s⟩] ⟨s,false⟩
  | collect {star s} : star.end = s.start →
      Parameter [⟨.Star,star⟩,⟨.Name,s⟩] ⟨s,true⟩

inductive Argument : List Tok → syntax.Argument → Prop where
  | one {ts e} : Leaf true ts e → Argument ts ⟨e,false⟩
  | spread {ts e star} : Leaf true ts e → e.span.end = star.start →
      Argument (ts ++ [⟨.Star,star⟩]) ⟨e,true⟩

/-- Nonempty, comma-delimited list with no trailing comma. -/
inductive Sep {α : Type} (P : List Tok → α → Prop) : List Tok → List α → Prop where
  | one {ts a} : P ts a → Sep P ts [a]
  | more {ts a comma us rest} : P ts a → Sep P us rest →
      Sep P (ts ++ ⟨.Comma,comma⟩ :: us) (a :: rest)

inductive Head : List Tok → List syntax.Parameter → Prop where
  | nil : Head [] []
  | some {ts ps} : Sep Parameter ts ps → Head ts ps

inductive Args (closer : Span) : List Tok → List syntax.Argument → Option Span → Prop where
  | nil : Args closer [] [] none
  | some {ts args} : Sep Argument ts args → Args closer ts args none
  | trailing {ts args comma} : Sep Argument ts args →
      Args closer (ts ++ [⟨.Comma,comma⟩]) args (some closer)

def lines (ss : List Span) : List Tok := ss.map (fun s => ⟨.Line,s⟩)

inductive Rows : List Tok → Parsed → Prop where
  | literal {before after ts v s} : Leaf false ts ⟨.Literal v,s⟩ →
      Rows (lines before ++ ts ++ lines after) ⟨.Literal v,none⟩
  | call {before after between n l r eq lf c o z ps bs args issue}
      (parameters : alloc.vec.Vec syntax.Parameter) (body : syntax.Expression)
      (arguments : alloc.vec.Vec syntax.Argument) :
      Head ps parameters.val → Leaf false bs body → Args z args arguments.val issue →
      Rows (lines before ++ [⟨.Name,n⟩,⟨.Open,l⟩] ++ ps ++ [⟨.Close,r⟩,⟨.Equal,eq⟩] ++ bs ++
        [⟨.Line,lf⟩] ++ lines between ++ [⟨.Name,c⟩,⟨.Open,o⟩] ++ args ++ [⟨.Close,z⟩] ++ lines after)
        ⟨.Application ⟨n,parameters,body,c,extent c z,arguments⟩,issue⟩

def names (text : Text) (ps : List syntax.Parameter) : List String :=
  ps.map fun p => ident text p.name

def collectors (ps : List syntax.Parameter) : Nat := (ps.filter (·.collecting)).length

/-- Scope and recovery constraints, specified by membership and spelling. -/
structure Closed (text : Text) (a : syntax.Application) (issue : Option Span) : Prop where
  ordinary : ident text a.name ∉ ["MinDecimalPlaces", "MaxDecimalPlaces"]
  callee : ident text a.callee = ident text a.name
  nested : ∀ arg ∈ a.arguments.val, ∀ n, arg.expression.term = .Nullary n →
    ident text n = ident text a.name
  unique : (names text a.parameters.val).Nodup
  bound : ∀ s, a.body.term = .Reference s → ident text s ∈ names text a.parameters.val
  recovery : collectors a.parameters.val ≤ 1 ∨ issue = none

def scope (text : Text) (p : Parsed) : Prop :=
  match p.worksheet with
  | .Literal _ => True
  | .Application a => Closed text a p.unexpected_closer

structure Input (text : Text) (p : Parsed) : Prop where
  length : text.val.length ≤ 4096
  grammar : ∃ tokens, Spells 0 text.val tokens ∧ Rows tokens p
  closed : scope text p

def issueFor (p : Parsed) : Option elaboration.Diagnostic :=
  match p.worksheet with
  | .Literal _ => none
  | .Application a =>
      if 1 < collectors a.parameters.val then some (.InvalidCollectingBinding a.name)
      else p.unexpected_closer.map elaboration.Diagnostic.UnexpectedToken

end RustM2
