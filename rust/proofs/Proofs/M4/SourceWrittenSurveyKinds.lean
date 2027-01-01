import Proofs.M4.SourceWrittenSurveyScan
import Proofs.M4.SourceBranchRounds
import Proofs.M4.ActiveKeys
import Proofs.M4.SourceAliasAvailability

/-! No non-inferred body can become an alias. Reuse the solver's
preservation lemma for an arbitrary set of summary slots. Only the
indexing predicate of BranchRows uses the auxiliary domain. All calls
of the solver use the original graph. -/

namespace RustM4.Configured.SourceWrittenSurvey

open Aeneas.Std katlang_kernel RustM2 SourceAdmission SourceFinalSurvey
open scoped SourceFinalSurvey
open katlang_kernel.«structure»

variable {g domain : graph.Graph} {f t : Facts}

private def domainAt (g : graph.Graph) (i : graph.Instance) (a : graph.Algorithm) :=
  {g with bodies := RustM3.write g.bodies i {a with kind := .Branch}}

private theorem extended_rows {s p u} (init : Facts.empty p = .ok f)
    (run : Facts.extend f g s = .ok u) {i : graph.Instance} {a : graph.Algorithm}
    (lookup : g.bodies.val[i.val]? = some a) (kind : a.kind ≠ .Inferred) :
    BranchRows (domainAt g i a) u := by
  intro j b read isBranch y get
  by_cases eq : i = j
  swap
  · simp only [domainAt,RustM3.write_val,List.getElem?_set_ne (show i.val ≠ j.val from
      fun h => eq (UScalar.eq_of_val_eq h))] at read
    exact source_branch_summary init run j b read isBranch y get
  subst i
  have here := (Admit.body_iff ..).mpr lookup
  have hit := BranchFacts.slot.mp get
  have made : Summary.new g s j = .ok y := (survey_step% source_branch_summary initial) init run j y hit
  delta Summary.new at made
  obtain ⟨row,pick,made⟩ := returned made
  delta lone_row at pick
  rw [here,bind_ok] at pick
  obtain ⟨_,_,pick⟩ := returned pick
  have none : row = .none := by
    cases how : a.kind <;> simp [how] at kind pick <;> exact pick.symm
  subst row
  cases how : a.kind <;> simp only [how] at kind
  all_goals try exact (kind rfl).elim
  all_goals
    simp only [core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,
      ↓reduceIte,bind_ok,here,how] at made
    obtain ⟨_,_,made⟩ := returned made
    obtain ⟨_,_,made⟩ := returned made
    cases Result.ok_injective made
    exact ⟨rfl,rfl⟩

private theorem after_solver {g s u l k m m'} (h : BranchRows domain f)
    (call : solve.run g s f l m = .ok (u,t,k,m')) : BranchRows domain t := by
  rw [solve.run] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨room,_⟩,_,call⟩ := returned call
  cases room
  case false => cases Result.ok_injective call; exact h
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨ready,_⟩,_,call⟩ := returned call
  cases ready
  case false => cases Result.ok_injective call; exact h
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨a,x,b,clock⟩,process,call⟩ := returned call
  have indexed : BranchRows domain x :=
    (survey_step% settled_branches round_preserves) g _ s f _ _ _ h (a,x,b,clock) process
  change (if core.option.Option.is_none clock.failure then (do
    let (u',t',c') ← solve.finish g a x clock
    .ok (u',t',b,c')) else .ok (a,x,b,clock)) = Result.ok (u,t,k,m') at call
  split at call
  · obtain ⟨⟨_,_,_⟩,done,call⟩ := returned call
    cases Result.ok_injective call
    intro j b get kind
    exact source_final_branches done (indexed j b get kind)
  cases Result.ok_injective call
  exact indexed

private theorem after_rounds {g s u l k m m' p} (start : Facts.empty p = .ok f)
    (call : «structure».settle g s f l m = .ok (u,t,k,m')) :
    ∀ (i : graph.Instance) a, g.bodies.val[i.val]? = some a → a.kind ≠ .Inferred →
      BranchRows (domainAt g i a) t := by
  intro i a read kind
  obtain ⟨_,grow,_,_⟩ := initial_branches start call
  have init := extended_rows start grow read kind
  rw [«structure».settle,grow,bind_ok] at call
  obtain ⟨⟨a,x,b,clock⟩,run,call⟩ := returned call
  have indexed := after_solver init run
  change (if core.option.Option.is_none clock.failure then (do
    let (fresh,next) ← «structure».order.Facts.order_inputs x g a
    let empty ← alloc.vec.Vec.is_empty next.regions
    if empty then .ok (next,fresh,b,clock)
    else do
      let z ← «structure».deferred.Facts.opened_verdicts fresh g next
      .ok (z,fresh,b,clock))
    else .ok (a,x,b,clock)) = Result.ok (u,t,k,m') at call
  split at call
  · obtain ⟨⟨_,_⟩,order,call⟩ := returned call
    obtain ⟨empty,_,call⟩ := returned call
    cases empty with
    | true => cases Result.ok_injective call; exact indexed.order_inputs order
    | false =>
      obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      exact indexed.order_inputs order
  cases Result.ok_injective call
  exact indexed

/-- Only the closed-list check and native or family slots inspect the
definition tag. -/
def Observed (k : graph.Definition) : Prop :=
  Roles.closed k = true ∨ Roles.contract k ≠ .Neutral

def Calculated (g : graph.Graph) (f : Facts) : Prop :=
  ∀ (i : graph.Instance) a, g.bodies.val[i.val]? = some a → Observed a.kind →
    ∀ y, f.summary i = .ok y → y.row = none ∧ y.link = .Calculation

open SourceRecording SourceScheduledRewriting

theorem calculated {b : Analysis} (x : Run b) : Calculated x.picked b.facts := by
  obtain ⟨input,⟨old,start⟩,settle⟩ := x.mapped.toSettled
  have blank := blank_map input start
  obtain ⟨same,_⟩ := SourceScheduledSettlement.opened start
  obtain ⟨⟨v0,at0,empty0⟩,_⟩ := loaded_empty input
  rw [← same] at at0
  let S : graph.Node → Prop := fun n => n.val < x.first.program.nodes.val.length
  have zero : SourceRecording.Row S x.first.program.nodes.val.length Shut x.first.program 0#usize :=
    ⟨not_false,v0,at0,by rw [empty0]; nofun⟩
  have ok := (SourceFinalSurvey.ready x.mapped.toSettled x.clean).inside
  have base : Sited S x.first.program.nodes.val.length Shut x.first.program x.first.map := by
    refine ⟨le_rfl,nofun,fun n low => ⟨low,_,List.getElem?_eq_getElem low,?_⟩,fun i p read => ?_⟩
    · exact SourceWrittenSurvey.fine ok (ok.terms _ (List.getElem_mem low))
    unfold overlay.Map.empty at blank
    obtain ⟨_,_,blank⟩ := returned blank
    rw [← Result.ok_injective blank] at read
    simp at read
  obtain ⟨_,_,extend,detect,_⟩ := x.mapped
  have ground := (source_settled_facts x.mapped.toSettled x.clean).ground
  have first := detected_pass (base.extend extend) zero
    (fun l mem n hit => (ground.occurrences l mem n hit).low) (detect x.clean)
  intro i a read observed
  rw [x.tables.1.program] at read
  change x.detected.bodies.val[i.val]? = some a at read
  have low := (List.getElem?_eq_some_iff.mp read).choose
  rw [(detected_of x.mapped x.clean).stable.fixed.length] at low
  obtain ⟨z,hit⟩ : ∃ z, x.first.program.bodies.val[i.val]? = some z := ⟨_,List.getElem?_eq_getElem low⟩
  have orig : z.kind ≠ .Inferred := by
    rcases first.kinds _ z a hit read with eq | ⟨_,_,_,eq⟩
    · intro k
      simp [Observed,eq,k,Roles.closed,Roles.contract] at observed
    simp [Observed,eq,Roles.closed,Roles.contract] at observed
  have kept := after_rounds (starting_facts start) settle i z hit orig
  exact kept i {z with kind := .Branch} (by simp [domainAt,RustM3.write_val,low]) rfl

end RustM4.Configured.SourceWrittenSurvey
