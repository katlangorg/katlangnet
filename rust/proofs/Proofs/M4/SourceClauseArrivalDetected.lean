import Proofs.M4.SourceClauseArrivalChosen
import Proofs.M4.SourceScheduledResolutionSettle
import Proofs.M4.SourceScheduledRewritingDetection
import Proofs.M4.SourceFinalSurveyReplay

/-! Detection preserves the old vectors and appends only flat ones. -/

namespace RustM4.Configured.SourceClauseArrival.Nesting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Access.Root SourceChoosing
open Ownership (total)
open Ownership.HeadLists

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h a : graph.Graph} {w u : Nat → Nat} {O : List Nat} {i j : Nat}
  {p q : graph.Pattern} {v z : alloc.vec.Vec graph.Pattern} {ps qs : List graph.Pattern}
  {k l : graph.Patterns} {s : scope.Scopes}

open SourceAdmission SourceAdmission.SourceBranches Structural SourceScheduledResolution
open Ownership (subcost)

theorem Sound.detected {x : Analysis} {sc map} (ok : Sound x.program)
    (det : SourceScheduledRewriting.Detected x sc h map) : Sound h := by
  obtain ⟨price,r⟩ := ok
  let f := fun i => if i < x.program.patterns.val.length then price i else Ownership.HeadLists.width h i
  have move : More x.program price h f := by
    refine ⟨det.patterns.length_le,?_,fun i hi => ite_eq_left hi,fun _ ok => ok.keep det.patterns⟩
    obtain ⟨xs,eq⟩ := det.patterns
    simp [mass,← eq]
  have blank : ∀ i v, x.program.patterns.val.length ≤ i → h.patterns.val[i]? = some v →
      children v.val = [] := by
    intro i v high read
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j hit
    obtain ⟨p,mem,down⟩ := List.mem_filterMap.mp hit
    obtain ⟨_,kind⟩ := det.flat _ _ high read _ mem
    simp [Patterns.child,kind] at down
  refine ⟨f,fun i v read => ?_,fun v hit => ?_⟩
  · by_cases low : i < x.program.patterns.val.length
    · have orig := List.getElem?_eq_getElem low
      cases Option.some.inj (read.symm.trans (Clauses.CopyWalk.at_old det.patterns orig))
      rw [move.prior _ low,((r.links _ (List.getElem_mem low)).more move).2]
      exact r.measured _ _ orig
    simp [f,low,weight,Ownership.HeadLists.width,row,read,blank _ _ (not_lt.mp low) read,total]
  obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp hit
  by_cases low : i < x.program.patterns.val.length
  · have orig := List.getElem?_eq_getElem low
    cases Option.some.inj (read.symm.trans (Clauses.CopyWalk.at_old det.patterns orig))
    exact ((r.links _ (List.getElem_mem low)).more move).1
  simp [Links,blank _ _ (not_lt.mp low) read]

end RustM4.Configured.SourceClauseArrival.Nesting
