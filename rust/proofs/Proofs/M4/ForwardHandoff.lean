import Proofs.M4.SheetRead
import Proofs.M4.SheetBinding
import Proofs.M4.SourceReady
import Proofs.M4.Handoff

/-! Forward use of the historical input judgment. No projection, length
check, binder search, execution, or delivery result is a premise. The
condition on the graph is separate from the construction of that graph. -/

namespace RustM4.Sheet

open Aeneas.Std katlang_kernel RustM2

private theorem prepare {a : Analysis} {id w program} {t : Text}
    (size : t.val.length ≤ 4096)
    (raw : syntax.project a.document = .ok (.Ok w))
    (published : projection.published a id w = .ok (.Ok w))
    (plan : FragmentPlan t a.document (.Ok program))
    (position : ∃ b, projection.binding a.program id = .ok b ∧
      elaboration.agrees program b = .ok true) :
    elaboration.elaborate t a id = .ok (.Ok program) := by
  obtain ⟨_,bound,agrees⟩ := position
  have within : ¬ Slice.len t > 4096#usize := by simpa [UScalar.lt_equiv] using size
  cases plan with
  | literal read =>
    cases core.result.Result.Ok.inj (Result.ok_injective (read.symm.trans raw))
    simp [elaboration.elaborate,within,read,published,bound,agrees]
  | call read app =>
    cases core.result.Result.Ok.inj (Result.ok_injective (read.symm.trans raw))
    simp [elaboration.elaborate,within,read,published,app,bound,agrees]

/-- Every input in the historical domain which the admitted graph
presents runs with the original trace, result and state. In particular
the premise does not name an index for a parameter read. -/
theorem run_fragment {g : graph.Graph} {t : Text} {p : Parsed} {a : Analysis}
    (input : Input t p) (clean : issueFor p = none)
    (analysis : analyze t lexer.MAX_NOTICES .Native = .ok a)
    (accepted : a.admission = some .Admitted)
    (keys : Words.Identifies g.names)
    (shape : Presents t g a p.worksheet) :
    ∃ r, katlang_kernel.run t = .ok ⟨a,some (.Ok r)⟩ ∧ Live t p.worksheet r := by
  obtain ⟨d,get,image⟩ := RustM3.Fragment.preservation t p input
  cases Result.ok_injective ((Route.process analysis).1.symm.trans get)
  obtain ⟨program,plan,ready⟩ := Front.checked t p input image clean
  have fields := image.2
  rw [clean] at fields
  have read := RustM3.Fragment.project fields.2.2
  obtain ⟨_,id,root,ps,row,atRoot,stored,done,opens,head,nil,one,content⟩ := shape
  have gate := (Access.run_ready analysis accepted atRoot stored head
    (by rw [nil,Cardinality.empty])).2
  have aligned := Access.capture_index analysis accepted
  have projection := published aligned stored done opens head nil one content
  have position := binding keys stored content ready
  have call := prepare input.length read projection plan position
  obtain ⟨r,ran,live⟩ := RustM2.execution t p.worksheet program ready
  refine ⟨r,?_,live⟩
  rw [katlang_kernel.run,analysis,bind_ok,Route.on_approval _ _ accepted,atRoot]
  simp [project_execution,gate,call,ran]

/-- The two historic diagnostic families stop before admission, even
without any assumption about the M4 graph or capture index. -/
theorem run_diagnosed {t : Text} {p : Parsed} {a : Analysis} {issue}
    (input : Input t p) (bad : issueFor p = some issue)
    (analysis : analyze t lexer.MAX_NOTICES .Native = .ok a) :
    RustM3.Fragment.Image a.document p ∧ a.admission = none ∧
      katlang_kernel.run t = .ok ⟨a,none⟩ := by
  obtain ⟨d,get,image⟩ := RustM3.Fragment.preservation t p input
  obtain ⟨read,gate⟩ := Route.process analysis
  cases Result.ok_injective (read.symm.trans get)
  have no : a.admission = none := by
    cases verdict : a.admission with
    | none => rfl
    | some v =>
      have zero := (gate.mp (by rw [verdict];rfl)).1.1
      have fields := image.2
      cases issue <;> simp [bad,zero] at fields
  exact ⟨image,no,by rw [katlang_kernel.run,analysis,bind_ok,Route.no_admission _ _ (by simp [no])]⟩

end RustM4.Sheet
