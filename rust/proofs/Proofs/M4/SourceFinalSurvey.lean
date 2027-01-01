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

/-! The three obligations on returned rooted runs. The first holds for
all spellings. The equation survey and its conjunction with the written
survey fail on the alias in `A=if`. That run still satisfies every
query and the independent written survey.

The proofs concern the extracted definitions. The concrete computation
uses SourceRuns and its correspondence lemmas. There is no additional
model of an external call. -/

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

/-- The same production state admits all three role queries and the written
survey. The contradiction is entirely in the equation survey. -/
theorem alias_obstruction :
    ∃ b, AliasRow b 1#usize ∧ Queries b ∧
      ∀ m, Completion.WrittenSurvey b.selection b.program ⟨b.scopes,b.facts,b.map⟩ m ∧
        ¬ Completion.Survey b.selection b.program ⟨b.scopes,b.facts,b.map⟩ m := by
  obtain ⟨_,_,_,_,_,_,_,_,b,_,_,fit,room,read,root,load,call,check,first,step,sel,trace,same,
    done,row,written⟩ := alias_run
  exact ⟨b,row,source_root_queries _ _ _ _ _ _ fit room _ _ _ _ _ _ _ read root load call check
    first step sel trace same done,fun m => ⟨written m,row.impossible m⟩⟩

end RustM4.Configured.SourceFinalSurvey
