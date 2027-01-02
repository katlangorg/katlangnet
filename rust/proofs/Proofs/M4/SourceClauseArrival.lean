import Proofs.M4.SourceClauseArrivalCopy
import Proofs.M4.SourceClauseArrivalSites
import Proofs.M4.SourceClauseArrivalStart
import Proofs.M4.SourceClauseArrivalTrail
import Proofs.M4.SourceClauseArrivalWalk
import Proofs.M4.SourceClauseArrivalLoad
import Proofs.M4.SourceClauseArrivalCounts
import Proofs.M4.SourceClauseArrivalMembers
import Proofs.M4.SourceClauseArrivalUnused
import Proofs.M4.SourceClauseArrivalOld
import Proofs.M4.SourceClauseArrivalCredit
import Proofs.M4.SourceClauseArrivalAccepted
import Proofs.M4.SourceClauseArrivalRoots
import Proofs.M4.SourceClauseArrivalLocal
import Proofs.M4.SourceClauseArrivalLocalCopy
import Proofs.M4.SourceClauseArrivalLower
import Proofs.M4.SourceClauseArrivalText
import Proofs.M4.SourceClauseArrivalSelection
import Proofs.M4.SourceClauseArrivalWidths
import Proofs.M4.SourceClauseArrivalDetect
import Proofs.M4.SourceClauseArrivalRewrite
import Proofs.M4.SourceClauseArrivalAnalysis
import Proofs.M4.SourceClauseArrivalOriginal
import Proofs.M4.SourceClauseArrivalTags
import Proofs.M4.SourceClauseArrivalCopyMass
import Proofs.M4.SourceClauseArrivalSuffix
import Proofs.M4.SourceClauseArrivalPrices
import Proofs.M4.SourceClauseArrivalCharges
import Proofs.M4.SourceClauseArrivalMass
import Proofs.M4.SourceClauseArrivalSpace
import Proofs.M4.SourceClauseArrivalDiagonal
import Proofs.M4.SourceClauseArrivalRequests
import Proofs.M4.SourceClauseArrivalArms
import Proofs.M4.SourceClauseArrivalZone
import Proofs.M4.SourceClauseArrivalMove
import Proofs.M4.SourceClauseArrivalPlaces
import Proofs.M4.SourceClauseArrivalSeats
import Proofs.M4.SourceClauseArrivalGauge
import Proofs.M4.SourceClauseArrivalFinancing
import Proofs.M4.SourceClauseArrivalAtoms
import Proofs.M4.SourceClauseArrivalRow
import Proofs.M4.SourceClauseArrivalCompute
import Proofs.M4.SourceClauseArrivalTargets
import Proofs.M4.SourceClauseArrivalOpen
import Proofs.M4.SourceClauseArrivalHeads
import Proofs.M4.SourceClauseArrivalParse
import Proofs.M4.SourceClauseArrivalBuffers
import Proofs.M4.SourceClauseArrivalRecheck
import Proofs.M4.SourceClauseArrivalTemporary
import Proofs.M4.SourceClauseArrivalContinuations
import Proofs.M4.SourceClauseArrivalTransfer
import Proofs.M4.SourceClauseArrivalRetained
import Proofs.M4.SourceClauseArrivalNewRows
import Proofs.M4.SourceClauseArrivalVisits
import Proofs.M4.SourceClauseArrivalWeights
import Proofs.M4.SourceClauseArrivalRates
import Proofs.M4.SourceClauseArrivalPut
import Proofs.M4.SourceClauseArrivalStacks
import Proofs.M4.SourceClauseArrivalLayers
import Proofs.M4.SourceClauseArrivalMerge
import Proofs.M4.SourceClauseArrivalComposed
import Proofs.M4.SourceClauseArrivalResults
import Proofs.M4.SourceClauseArrivalChosen
import Proofs.M4.SourceClauseArrivalDetected
import Proofs.M4.SourceClauseArrivalAnswers
import Proofs.M4.SourceClauseArrivalKeys
import Proofs.M4.SourceClauseArrivalStages
import Proofs.M4.SourceClauseArrivalInvoice
import Proofs.M4.SourceClauseArrivalSettlement
import Proofs.M4.SourceClauseArrivalLedger
import Proofs.M4.SourceClauseArrivalPairs
import Proofs.M4.SourceClauseArrivalRounds
import Proofs.M4.SourceClauseArrivalTrials
import Proofs.M4.SourceClauseArrivalRules
import Proofs.M4.SourceClauseArrivalVerdicts
import Proofs.M4.SourceClauseArrivalPublish
import Proofs.M4.SourceClauseArrivalUnits
import Proofs.M4.SourceClauseArrivalRegion
import Proofs.M4.SourceClauseArrivalJoint
import Proofs.M4.SourceClauseArrivalPartitions
import Proofs.M4.SourceClauseArrivalSurveys
import Proofs.M4.SourceClauseArrivalTurns
import Proofs.M4.SourceClauseArrivalInitial

/-! Resume the existing scopes at the actual return of materialization.
The request, copied forest, load and first-run scopes all come from
the program's own calls. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel Ownership SourceEntering SourceAdmission RustM3.Projection Clauses

/-- All the return facts, with the size of the price table stated as
a function of sharing in the first analysis. -/
theorem source_clause_facts (room : Roomy) (facts : SourceScheduledChecks.Standings)
    (slim : Slim) {t cap profile ops policy table}
    (fit : CallerTables.Fits ops (some table)) (legal : ¬Loading.Over t (some table)) {a : Analysis}
    (call : with_modules t cap profile ops policy (some table) = .ok a)
    (root : a.document.root ≠ none) (admitted : a.admission = some .Admitted)
    (pub : a.modules.published = true) (ok : Admissible a)
    {i r} (arm : EnteredArm a i r) (body : r.item.body = i) (fresh : r.item.refused = none)
    {b d z : Analysis} (start : materialization.begin a r = .ok b)
    {item} (made : materialization.copied b r.item = .ok (item,d))
    (loaded : materialization.load d r item table = .ok z) (fuel : z.meter.failure = none) :
    Extends a.program z.program ∧
    (∃ l seen, acquire t a.document profile ops policy (some table) = .ok l ∧
      Visits a.program (changed l a) seen ∧ ∃ w, Charges z.program w ∧ BinderCredit a.scopes w ∧
        2 * total w (HeadLists.slotsOf z.program) ≤ 2 * repeats a.program seen + 1517717460) ∧
    (1 + z.program.nodes.val.length + vacancy (feeAt z.program (bodyCost z.program))
      (grown z.program a.scopes) ≤ Usize.max) ∧
    2 * z.program.nodes.val.length ≤ Usize.max ∧
    2 * z.program.bodies.val.length ≤ Usize.max ∧
    a.scopes.unused.val.length + z.program.bodies.val.length ≤ Usize.max ∧
    a.scopes.properties.entries.val.length +
      vacancy (widthAt z.program) (grown z.program a.scopes) ≤ Usize.max ∧
    SourceScheduledSettlement.Reads z.program ∧
    Untouched z.program (hasParent a.scopes) := by
  obtain ⟨_,_,l,_,_,_,_,acquired,_,eligible,pub',root',_⟩ := Access.source_entry call admitted
  have result := outcome room facts slim fit legal call root admitted pub ok arm body fresh
    start made loaded fuel l acquired
  obtain ⟨_,path⟩ := result.trail
  have first := analyzed facts fit legal call admitted acquired
  obtain ⟨_,_,_,_,same,_⟩ := Route.on_root pub' eligible root'
  have initial : a.document.diagnostics.errors.val = 0 := by rw [same]; exact eligible.1
  have seats := family_seats first.input fit legal (Route.entry call legal).1 initial acquired
  have bound := (accepted_size call admitted).1
  obtain ⟨unused,props⟩ := old_counts facts fit legal call admitted
  obtain ⟨left,right⟩ := result.room unused props
  have old : ∀ i, hasParent a.scopes i → i.val < a.program.bodies.val.length := by
    rintro i ⟨_,get,_⟩
    exact (List.getElem?_eq_some_iff.mp get).choose.trans_le result.old.levels
  obtain ⟨seen,walk,prices⟩ := names facts fit legal call admitted acquired first result
  exact ⟨path.keeps,⟨l,seen,acquired,walk,prices⟩,
    path.space bound first.price result.old.levels,path.nodes bound Gauge.narrow,path.bodies,
    left,right,result.reads,path.text (first.text seats) old⟩

theorem source_clause_arrival (room : Roomy) (facts : SourceScheduledChecks.Standings)
    (slim : Slim) : Arrives := by
  intro t cap profile ops policy table fit legal a call root admitted pub ok i r arm body fresh
    b start item d made z loaded clean full fuel
  obtain ⟨keep,⟨l,seen,load,walk,w,heads,credit,size⟩,space,nodes,bodies,unused,props,reads,unchanged⟩ :=
    source_clause_facts room facts slim fit legal call root admitted pub ok arm body fresh start made
      loaded fuel
  have bound := Nesting.sharing Nesting.issued call admitted
    (analyzed facts fit legal call admitted load) load walk
  exact ⟨keep,⟨w,⟨size.trans bound,heads⟩,credit⟩,space,nodes,bodies,unused,props,reads,
    fun _ _ j x _ => unchanged j x⟩

theorem source_clause_scopes (room : Roomy) (facts : SourceScheduledChecks.Standings)
    (slim : Slim) : Resumed :=
  request_scopes_from room facts slim (source_clause_arrival room facts slim)

end RustM4.Configured.SourceClauseArrival
