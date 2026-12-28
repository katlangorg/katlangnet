import Proofs.Elaboration
import Proofs.Blocking
import Proofs.Projection

/-! Composition through the new production front end. All historical
observations use the sublanguage embedding in Relations.Embedding. -/

namespace RustM2

open Aeneas.Std katlang_kernel

namespace Front

open Elab RustM3.Fragment

def Executes : Prop :=
  ∀ (t : Text) (w : syntax.Worksheet) (program : elaboration.Program),
    Prepared t w program →
    ∃ r, evaluation.execute program = .ok (.Ok r) ∧ Live t w r

abbrev ParsedBy (t : Text) (doc : raw.Document) :=
  parser.parse t lexer.MAX_NOTICES .Native = .ok doc

theorem refused (t : Text) (p : Parsed) {doc} (parse : ParsedBy t doc) (image : Image doc p)
    {d} (issue : issueFor p = some d) :
    ∃ r, RustM2.Projected t (.Ok r) ∧ Refusal d r := by
  obtain ⟨noDrop,observed⟩ := image
  rw [issue] at observed
  have info : 0 < doc.diagnostics.errors.val ∧ RustM3.refusal doc = d := by
    cases d with
    | UnexpectedToken | InvalidCollectingBinding =>
      obtain ⟨bit,record⟩ := observed
      exact ⟨by omega,by simp [RustM3.refusal,noDrop,record,Fault]⟩
    | Source _ => exact False.elim observed
  rw [←info.2]
  exact RustM3.no_execution t doc parse info.1

theorem checked (t : Text) (p : Parsed) (source : Input t p)
    {doc} (image : Image doc p) (clean : issueFor p = none) :
    ∃ program, FragmentPlan t doc (.Ok program) ∧
      Prepared t p.worksheet program := by
  obtain ⟨_,observed⟩ := image
  rw [clean] at observed
  obtain ⟨bit,_,root⟩ := observed
  have read := project root
  rcases p with ⟨w,issue⟩
  cases w with
  | Literal v => exact ⟨.Literal v,.literal read,rfl⟩
  | Application a =>
    have few : collectors a.parameters.val ≤ 1 := by
      by_contra! h
      simp [issueFor,h] at clean
    have hc : Closed t a issue := source.closed
    have closed : Closed t a none :=
      ⟨hc.ordinary,hc.callee,hc.nested,hc.unique,hc.bound,.inl few⟩
    obtain ⟨_,lex,rows⟩ := source.grammar
    obtain ⟨program,get,ready⟩ := checked_call t a (facts source.length lex rows) closed few
    exact ⟨program,.call read get,ready⟩

theorem front (t : Text) (p : Parsed) (h : Input t p)
    {doc} (parse : ParsedBy t doc) (image : Image doc p) :
    match issueFor p with
    | some d => ∃ r, RustM2.Projected t (.Ok r) ∧ Refusal d r
    | none => ∃ program, (∀ res, evaluation.execute program = .ok res → Projected t res) ∧
        Prepared t p.worksheet program := by
  cases issue : issueFor p with
  | some d => exact refused t p parse image issue
  | none =>
    obtain ⟨program,ok,hp⟩ := checked t p h image issue
    have fields := image.2
    rw [issue] at fields
    exact ⟨program,fun _ ran => .ran parse fields.1 h.length ok ran,hp⟩

theorem compose (exec : Executes) (embedding : Preservation) : SourceObservation := by
  intro t p h
  obtain ⟨doc,parse,image⟩ := embedding t p h
  have res := front t p h parse image
  cases issue : issueFor p with
  | some d => rw [issue] at res; exact res
  | none =>
    rw [issue] at res
    obtain ⟨program,eq,ready⟩ := res
    obtain ⟨r,ran,live⟩ := exec t p.worksheet program ready
    exact ⟨r,eq _ ran,live⟩

end Front
end RustM2
