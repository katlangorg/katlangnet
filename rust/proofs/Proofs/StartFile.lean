import Proofs.LogicalPage
import Proofs.WholeContract
import Proofs.Boot

/-! The lexical and layout callers construct the complete initial state. The over-length path never allocates a parser or reads the first token. -/

namespace RustM3.Grammar

open Aeneas.Std katlang_kernel RustM2 Layout

open Machine

variable {text : Units} {cap : Usize} {profile : reader.Profile}

def Verified (text : Units) (cap : Usize) (profile : reader.Profile) : Prop :=
  ∃ d, parser.parse text cap profile = .ok d ∧ Spec language text cap profile d

theorem overLength (long : 2097152 < text.val.length) : Verified text cap profile := by
  obtain ⟨d,get,root,ts,ns,height,first,reports,_⟩ := source_limit text cap profile long
  let lexed : diagnostics.Diagnostic := ⟨.SourceLength (Slice.len text),none,.Error⟩
  have large := Nat.not_le.mpr long
  refine ⟨d,get,[lexed],stopped {},?_,?_,?_,?_,?_,[],.nil,reports⟩
  · simp [Lex.Document,large,ts,ns,lexed]
  · simp [language,large,ts,ns]
  · simp [Storage.Corresponds,root,stopped]
  · exact first.symm
  simp [height,stopped]

structure Start (text : Units) (cap : Usize) (profile : reader.Profile)
    (s : Source) (m : parser.Parser) (ds : List diagnostics.Diagnostic) : Prop where
  bound : text.val.length ≤ 2097152
  lexical : Lex.Spells text.val 0 1 1 0 m.input.tape.tokens.val (m.numbers.val.map Lex.value) ds
  numbers : ∀ n ∈ m.numbers.val, Decimal.Finite n
  location : OnPage s text m.input.tape.tokens.val (m.numbers.val.map Lex.value) profile
  syntaxPage : Realizes s m.input.tape
  capacity : Retains m.input.notes ds (min cap.val 1000)
  first : m.input = Recovery.initial m.input.tape m.input.notes profile m.input.owed
  clean : Recovery.Matches m.input.owed []
  frames : Pending m.stack [Machine.start]
  allocated : m = root m.input m.numbers m.stack
  short : s.page.words.length ≤ text.val.length

theorem beginFile (small : text.val.length ≤ 2097152) (cap : Usize) (profile : reader.Profile) :
    ∃ s m ds, Start text cap profile s m ds ∧
      parser.parse text cap profile = parser.Parser.complete m text 0#usize := by
  obtain ⟨tokens,ds,lex,parts,notices,numbers⟩ := Lex.tokenize text cap
  rw [Lex.Document,ite_eq_left small] at parts
  obtain ⟨t,p,o,st,boot,pos,size,_,_,⟨aligned,idx⟩,obligations,ready⟩ :=
    bootstrap lex parts profile
  let a : Clauses.Input := ⟨text.val,tokens.numbers.val.map Lex.value⟩
  let s := annotated aligned a profile
  let r := Recovery.initial t tokens.diagnostics profile o
  let m := root r tokens.numbers st
  refine ⟨s,m,ds,⟨small,?_,numbers,?_,realizes aligned a profile,notices,rfl,obligations,ready,rfl,size⟩,boot⟩
  · change Lex.Spells text.val 0 1 1 0 t.tokens.val _ ds
    rwa [pos]
  exact preparedPage aligned idx text _ profile

def Final (s : Source) (m : parser.Parser) (ds : List diagnostics.Diagnostic) (cap : Usize)
    (out : Outcome) (d : raw.Document) : Prop :=
  whole s out ∧ d.tokens = m.input.tape.tokens ∧ d.numbers = m.numbers ∧
    Storage.Corresponds d out.root ∧ out.firstReserved = d.first_reserved ∧
    out.height = d.height.map UScalar.val ∧ Storage.History d ds out.reports (min cap.val 1000)

theorem verified {s m ds out d} (h : Start text cap profile s m ds)
    (boot : parser.parse text cap profile = parser.Parser.complete m text 0#usize)
    (run : parser.Parser.complete m text 0#usize = .ok d)
    (finish : Final s m ds cap out d) : Verified text cap profile := by
  obtain ⟨derivation,words,nums,tree,first,height,reports⟩ := finish
  refine ⟨d,boot.trans run,ds,out,?_,?_,tree,first,height,reports⟩
  · rw [Lex.Document,ite_eq_left h.bound,words,nums]
    exact h.lexical
  rw [language,ite_eq_left h.bound,words,nums]
  exact ⟨s,h.location,derivation⟩

theorem allFiles (driver :
    ∀ text cap profile s m ds, Start text cap profile s m ds →
      ∃ out d, parser.Parser.complete m text 0#usize = .ok d ∧ Final s m ds cap out d) :
    Total language := by
  intro t n policy
  by_cases small : t.val.length ≤ 2097152
  · obtain ⟨s,m,ds,started,boot⟩ := beginFile small n policy
    obtain ⟨out,d,run,h⟩ := driver t n policy s m ds started
    exact verified started boot run h
  exact overLength (Nat.lt_of_not_ge small)

end RustM3.Grammar
