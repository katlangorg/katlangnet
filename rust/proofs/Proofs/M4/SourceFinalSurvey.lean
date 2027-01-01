import Proofs.M4.RootedSignatures
import Proofs.M4.SourceFinalSurveyDefs
import Proofs.M4.SourceFinalSurveyQueries
import Proofs.M4.SourceFinalSurveyObserve
import Proofs.M4.SourceFinalSurveySolve
import Proofs.M4.SourceFinalSurveyParts
import Proofs.M4.SourceFinalSurveyVotes
import Proofs.M4.SourceFinalSurveyOrder
import Proofs.M4.SourceFinalSurveyReturned
import Proofs.M4.SourceFinalSurveyRuns
import Proofs.M4.SourceFinalSurveyShape
import Proofs.M4.SourceFinalSurveyGrowth
import Proofs.M4.SourceFinalSurveyClosing
import Proofs.M4.SourceFinalSurveyFrame
import Proofs.M4.SourceFinalSurveyReplay
import Proofs.M4.SourceFinalSurveyAlias

/-! The role queries hold on every returned rooted resolution with
a complete rewrite. The alias example also satisfies both surveys
when the role calculation uses the rewritten target. -/

namespace RustM4.Configured.SourceFinalSurvey

open Aeneas.Std katlang_kernel

/-- The tables and the receiver relation are for the returned graph. Only
the marker proof goes back to the loaded nodes. -/
theorem Run.bounds {b : Analysis} (x : Run b) :
    Prefix x.first b.program ⟨b.scopes,b.facts,b.map⟩ ∧
    Receivers x.first b.program ⟨b.scopes,b.facts,b.map⟩ ∧ Heads b.selection b.program := by
  obtain ⟨adds,known⟩ := x.tables
  have prior := x.prefix (t := b.map) (extended adds)
  have old := x.before
  have first : Receivers x.first x.picked ⟨b.scopes,b.facts,x.map⟩ := by
    rw [adds.program]
    exact ⟨old.length,old.origins,old.chained⟩
  have found := detected_of x.mapped x.clean
  obtain ⟨stable,nodes,patterns,_,final⟩ := rewrite_addresses x.rewrite x.complete first
    (by rw [adds.program]; exact fun p hit => (found.targets p hit).2)
  exact ⟨⟨prior.firm,prior.stable.trans stable,prior.nodes.trans nodes,prior.terms,prior.plain⟩,final,
    known.after stable (by rw [patterns])⟩

/-- Every present occurrence has a marker, a head query and a guard.
This includes the occurrences added by rewriting. -/
theorem source_root_queries : FromRoot Queries := by
  intro t cap profile ops policy inputs fit within d l a first original root staged
    read rooted load call entry start step chosen trace same active
  obtain ⟨run⟩ := source_root_run t cap profile ops policy inputs fit within d l a first original
    root staged read rooted load call entry start step chosen trace same active
  obtain ⟨prefixes,receivers,heads⟩ := run.bounds
  exact fun spell _ => queries prefixes receivers heads spell

/-- The same production state witnesses the physical-output mismatch
and satisfies the corrected equation survey and the written survey. -/
theorem alias_surveys :
    ∃ (b : Analysis) start other, b.selection.system.equations.val = [start,other] ∧
      AliasSurvey.Transport b other ∧ Queries b ∧
      ∀ m, Completion.Survey b.selection b.program (AliasSurvey.refs b) m ∧
        Completion.WrittenSurvey b.selection b.program (AliasSurvey.refs b) m := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,fit,room,read,root,load,first,step,call,_,done,
    ⟨start,other,eqs,_,transport⟩,surveys⟩ := AliasSurvey.source_alias_run
  obtain ⟨_,_,_,_,_,_,get,take,beginAt,solve,sel,rewrites,_,_,_,_,_,trace⟩ :=
    Applied.receipt call room
  cases Result.ok_injective (get.symm.trans read)
  cases Result.ok_injective (take.symm.trans load)
  obtain ⟨rfl,pair⟩ := Prod.mk.inj (Result.ok_injective (beginAt.symm.trans first))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  cases Result.ok_injective (solve.symm.trans step)
  refine ⟨_,start,other,eqs,transport,?_,surveys⟩
  exact source_root_queries _ _ _ _ _ _ fit room _ _ _ _ _ _ _ read root load call
    (checks read fit load call (by rw [rewrites]; exact done)) first step sel
    (trace done).1 (trace done).2 done

end RustM4.Configured.SourceFinalSurvey
