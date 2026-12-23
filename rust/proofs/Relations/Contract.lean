import Relations.Messages
import Relations.Embedding

/-! Target statements for the source contract. A language relation is a
judgement on original source, its lexical partition, host policy, syntax,
diagnostics in emission order, and recovery. No judgement takes as input
a success bit, a parser, a limit to search to, or an execution transcript.
Proving a statement about one of these interfaces requires the actual
language instance. -/

namespace RustM3

open Aeneas.Std katlang_kernel

abbrev Units := Slice U16

structure Outcome where
  root : Option Syntax.Scope
  firstReserved : Option source.Offset
  height : Option Nat
  reports : List Storage.Message

abbrev Language := Units → List lexer.Token → List (Nat × Nat) → reader.Profile → Outcome → Prop

def Spec (grammar : Language) (text : Units) (cap : Usize) (profile : reader.Profile)
    (doc : raw.Document) : Prop :=
  ∃ lexed out, Lex.Document text doc.tokens.val (doc.numbers.val.map Lex.value) lexed ∧
    grammar text doc.tokens.val (doc.numbers.val.map Lex.value) profile out ∧
    Storage.Corresponds doc out.root ∧ out.firstReserved = doc.first_reserved ∧
    out.height = doc.height.map UScalar.val ∧ Storage.History doc lexed out.reports (min cap.val 1000)

def Total (grammar : Language) : Prop :=
  ∀ text cap profile, ∃ d, parser.parse text cap profile = .ok d ∧ Spec grammar text cap profile d

def Complete (grammar : Language) : Prop :=
  ∀ text ts ns ds profile out, Lex.Document text ts ns ds →
    grammar text ts ns profile out → ∀ cap,
    ∃ d, parser.parse text cap profile = .ok d ∧ d.tokens.val = ts ∧
      d.numbers.val.map Lex.value = ns ∧ Storage.Corresponds d out.root ∧
      out.firstReserved = d.first_reserved ∧ out.height = d.height.map UScalar.val ∧
      Storage.History d ds out.reports (min cap.val 1000)

def Accepts (grammar : Language) (text : Units) (profile : reader.Profile) : Prop :=
  ∃ ts ns ds o, Lex.Document text ts ns ds ∧ grammar text ts ns profile o ∧
    o.root.isSome = true ∧ (ds.any errorBit || o.reports.any Storage.isError) = false

def Acceptance (grammar : Language) : Prop :=
  ∀ text cap profile, Accepts grammar text profile ↔
    ∃ d, parser.parse text cap profile = .ok d ∧ d.root.isSome = true ∧ d.diagnostics.errors.val = 0

def Rejection (grammar : Language) : Prop :=
  ∀ text cap profile, ¬Accepts grammar text profile →
    ∃ d, parser.parse text cap profile = .ok d ∧ Spec grammar text cap profile d ∧
      0 < d.diagnostics.errors.val

end RustM3
