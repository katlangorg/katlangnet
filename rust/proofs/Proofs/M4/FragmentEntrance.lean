import Proofs.M4.SheetContents
import Proofs.M4.FragmentDelivery
import Proofs.M4.ProjectionCoverage

/-! The parsed document determines a concrete graph before the
prelude is attached. Identify the words and root directly from
the parser and the extracted call to lower.append. -/

namespace RustM4.Sheet

open Aeneas.Std katlang_kernel RustM2 Lowering

theorem initial_graph {t : Text} {p : Parsed} (input : Input t p)
    (clean : issueFor p = none) {a : Analysis}
    (analysis : analyze t lexer.MAX_NOTICES .Native = .ok a) :
    ∃ b g id, graph.Graph.empty = .ok b ∧
      lower.append 0#usize t a.document b = .ok (baseOf 0#usize b,g) ∧
      a.document.root = some id ∧ Words.Identifies g.names ∧
      (∀ f r, Frame g a id f r → a.root = some id → Presents t g a p.worksheet) := by
  obtain ⟨d,get,image⟩ := RustM3.Fragment.preservation t p input
  cases Result.ok_injective (get.symm.trans (Route.process analysis).1)
  obtain ⟨program,_,plan⟩ := Front.checked t p input image clean
  have observed := image.2
  rw [clean] at observed
  obtain ⟨_,_,i,hit,raw⟩ := observed
  obtain ⟨b,start,index,count,empty,_⟩ := Lowering.start
  obtain ⟨_,_,again,base,budget,_⟩ := ParserRoom.Meter.parser_storage t lexer.MAX_NOTICES .Native
  cases Result.ok_injective (again.symm.trans (Route.process analysis).1)
  cases Result.ok_injective (base.symm.trans start)
  obtain ⟨g,write,words,_,linked,_⟩ := Lowering.append index count budget
  have pos : Edge (baseOf 0#usize b).bodies i i := by simp [Edge,baseOf,empty]
  refine ⟨b,g,i,start,write,hit,words.identifies,?_⟩
  intro f r frame actual
  exact frame.present words.identifies linked rfl raw pos actual plan

/-- Only the accepted historical inputs need a transformation
argument. The graph in the premise is fixed by the executed parser
and the actual initial allocation. The diagnostic families use the
same total analysis as all other submitted inputs. -/
theorem by_frame (scheduled : Configured.Scheduled)
    (transform : ∀ t p, Input t p → issueFor p = none → ∀ a,
      analyze t lexer.MAX_NOTICES .Native = .ok a →
      ∀ b g id, graph.Graph.empty = .ok b →
      lower.append 0#usize t a.document b = .ok (baseOf 0#usize b,g) →
      a.document.root = some id →
      a.admission = some .Admitted ∧ ∃ f r, Frame g a id f r) :
    Completion.FragmentAgreement := by
  intro t p input
  obtain ⟨a,analysis⟩ := DeliveryProof.native_analysis scheduled t lexer.MAX_NOTICES .Native
  cases issue : issueFor p with
  | some d =>
    obtain ⟨image,stop,run⟩ := run_diagnosed input issue analysis
    exact ⟨_,run,image,stop,rfl⟩
  | none =>
    obtain ⟨b,g,id,start,write,root,words,showing⟩ := initial_graph input issue analysis
    obtain ⟨accepted,f,r,frame⟩ := transform t p input issue a analysis b g id start write root
    have result := analysis
    unfold analyze at result
    obtain ⟨_,_,result⟩ := returned result
    unfold katlang_kernel.process at result
    obtain ⟨_,_,result⟩ := returned result
    unfold with_policy at result
    obtain ⟨i,_,_,actual,doc,_⟩ := SourceAdmission.entrance result accepted
    cases Option.some.inj (doc.symm.trans root)
    obtain ⟨r',run,live⟩ := run_fragment input issue analysis accepted words (showing f r frame actual)
    obtain ⟨_,read,image⟩ := RustM3.Fragment.preservation t p input
    cases Result.ok_injective (read.symm.trans (Route.process analysis).1)
    exact ⟨_,run,image,accepted,r',rfl,live⟩

end RustM4.Sheet
