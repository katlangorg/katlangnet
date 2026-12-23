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
    elaboration.elaborate t doc = .ok (.Ok (.Refused d)) ∧
    ∃ r, katlang_kernel.run t = .ok (.Ok r) ∧ Refusal d r := by
  obtain ⟨noDrop,observed⟩ := image
  rw [issue] at observed
  have info : 0 < doc.diagnostics.errors.val ∧ RustM3.refusal doc = d := by
    cases d with
    | UnexpectedToken | InvalidCollectingBinding =>
      obtain ⟨bit,record⟩ := observed
      exact ⟨by omega,by simp [RustM3.refusal,noDrop,record,Fault]⟩
    | Source _ => exact False.elim observed
  rw [←info.2]
  exact ⟨RustM3.barred t doc info.1,RustM3.no_execution t doc parse info.1⟩

theorem checked (t : Text) (p : Parsed) (source : Input t p)
    {doc} (image : Image doc p) (clean : issueFor p = none) :
    ∃ program, elaboration.elaborate t doc = .ok (.Ok (.Accepted program)) ∧
      Prepared t p.worksheet program := by
  obtain ⟨_,observed⟩ := image
  rw [clean] at observed
  obtain ⟨bit,_,root⟩ := observed
  have bound : ¬ Slice.len t > 4096#usize := by
    simpa [UScalar.lt_equiv] using source.length
  have clear : diagnostics.Notices.blocked doc.diagnostics = .ok false := by
    simp [diagnostics.Notices.blocked,eqval,bit]
  simp only [elaboration.elaborate,clear,bind_ok,ite_eq_right bound,project root]
  rcases p with ⟨w,issue⟩
  cases w with
  | Literal v => exact ⟨.Literal v,rfl,rfl⟩
  | Application a =>
    have few : collectors a.parameters.val ≤ 1 := by
      by_contra! h
      simp [issueFor,h] at clean
    have hc : Closed t a issue := source.closed
    have closed : Closed t a none :=
      ⟨hc.ordinary,hc.callee,hc.nested,hc.unique,hc.bound,.inl few⟩
    obtain ⟨_,lex,rows⟩ := source.grammar
    exact checked_call t a (facts source.length lex rows) closed few

theorem front (t : Text) (p : Parsed) (h : Input t p)
    {doc} (parse : ParsedBy t doc) (image : Image doc p) :
    match issueFor p with
    | some d => ∃ r, katlang_kernel.run t = .ok (.Ok r) ∧ Refusal d r
    | none => ∃ program, katlang_kernel.run t = evaluation.execute program ∧
        Prepared t p.worksheet program := by
  cases issue : issueFor p with
  | some d => exact (refused t p parse image issue).2
  | none =>
    obtain ⟨program,ok,hp⟩ := checked t p h image issue
    exact ⟨program,by simp [katlang_kernel.run,show parser.parse _ _ _ = _ from parse,ok],hp⟩

theorem compose (exec : Executes) (embedding : Preservation) : SourceObservation := by
  intro t p h
  obtain ⟨doc,parse,image⟩ := embedding t p h
  have res := front t p h parse image
  cases issue : issueFor p with
  | some d => rw [issue] at res; exact res
  | none =>
    rw [issue] at res
    obtain ⟨program,eq,ready⟩ := res
    rw [eq]
    exact exec t p.worksheet program ready

end Front
end RustM2
