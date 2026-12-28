import Proofs.M4.SheetContents
import Proofs.M4.ForwardHandoff

/-! Follow the M3 fragment image through the actual lowering invocation.
What remains between lowering and publication is a graph relation over
declaration indices, occurrences, signatures and selected names. -/

namespace RustM4.Sheet

open Aeneas.Std katlang_kernel RustM2 Lowering

theorem source_worksheet {t : Text} {p : Parsed} {a : Analysis}
    (input : Input t p)
    (analysis : analyze t lexer.MAX_NOTICES .Native = .ok a)
    (accepted : a.admission = some .Admitted) :
    issueFor p = none ∧
    ∃ init id ops policy, graph.Graph.empty = .ok init ∧
      parser.parse t lexer.MAX_NOTICES .Native = .ok a.document ∧
      with_modules t lexer.MAX_NOTICES .Native ops policy none = .ok a ∧
      a.document.root = some id ∧ a.root = some id ∧
      (Budget 0#usize init t a.document →
        ∃ g prelude extended loaded,
          lower.append 0#usize t a.document init = .ok (baseOf 0#usize init,g) ∧
          katlang_kernel.prelude.install g ops = .ok (prelude,extended) ∧
          katlang_kernel.acquire t a.document .Native ops policy none = .ok loaded ∧
          loaded.prelude = prelude ∧ katlang_kernel.complete loaded = .ok a ∧
          Words.Identifies g.names ∧
          (∀ f r, Frame g a id f r →
            ∃ report, katlang_kernel.run t = .ok ⟨a,some (.Ok report)⟩ ∧
              Live t p.worksheet report)) := by
  have clean : issueFor p = none := by
    cases why : issueFor p with
    | none => rfl
    | some issue =>
      have no := (run_diagnosed input why analysis).2.1
      rw [no] at accepted
      contradiction
  have parse := (Route.process analysis).1
  obtain ⟨d,get,image⟩ := RustM3.Fragment.preservation t p input
  cases Result.ok_injective (parse.symm.trans get)
  obtain ⟨program,_,plan⟩ := Front.checked t p input image clean
  have fields := image.2
  rw [clean] at fields
  obtain ⟨i,atI,root⟩ := fields.2.2
  obtain ⟨init,new,index,count,empty,_⟩ := Lowering.start
  have run := analysis
  unfold analyze at run
  obtain ⟨ops,_,run⟩ := returned run
  unfold katlang_kernel.process at run
  obtain ⟨policy,_,run⟩ := returned run
  unfold with_policy at run
  obtain ⟨_,id,_,_,_,_,doc,_,_,_,_,_,out,_⟩ := Access.source_entry run accepted
  cases Option.some.inj (atI.symm.trans doc)
  refine ⟨clean,init,i,ops,policy,new,parse,run,atI,out,?_⟩
  intro budget
  obtain ⟨g,append,words,_,linked,_⟩ := Lowering.append index count budget
  obtain ⟨p0,extended,loaded,install,acquire,_,_,_,pre,done⟩ :=
    Lowering.consumer parse new empty append run (by simp [Loading.Over])
  refine ⟨g,p0,extended,loaded,append,install,acquire,pre,done,words.identifies,?_⟩
  intro f r frame
  have pos : Edge (baseOf 0#usize init).bodies i i := by simp [Edge,baseOf,empty]
  exact run_fragment input clean analysis accepted words.identifies
    (frame.present words.identifies linked rfl root pos out plan)

end RustM4.Sheet
