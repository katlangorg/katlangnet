import Proofs.M4.SourceClauseArrivalInvoice

/-! Charge the accepted heads against the answer table before replay. -/

namespace RustM4.Configured.SourceClauseArrival.Nesting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Access.Root SourceChoosing
open Ownership (total)
open Ownership.HeadLists

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h a : graph.Graph} {w u : Nat → Nat} {O : List Nat} {i j : Nat}
  {p q : graph.Pattern} {v z : alloc.vec.Vec graph.Pattern} {ps qs : List graph.Pattern}
  {k l : graph.Patterns} {s : scope.Scopes}

open SourceFinalSurvey SourceAdmission.SourceBranches

theorem sharing (selected : ∀ {b : Analysis} (x : Run b), Invoice x.ready x.choice)
    {t cap profile ops policy table} {a : Analysis}
    (call : with_modules t cap profile ops policy (some table) = .ok a)
    (admitted : a.admission = some .Admitted)
    {l} (accepted : Analyzed l a) (load : acquire t a.document profile ops policy (some table) = .ok l)
    {seen} (walk : Visits a.program (changed l a) seen) :
    2 * repeats a.program seen + 1517717460 ≤ Usize.max := by
  have input := accepted.input
  obtain ⟨_,_,_,b,_,_,_,again,pass,ok,_,_,_,_,_,check⟩ := Access.source_entry call admitted
  cases Result.ok_injective (again.symm.trans load)
  obtain ⟨start,r,_,P⟩ := SourceRecording.passed Expansion.ParserJobs.source_parser_actions input pass ok
  obtain ⟨_,begun⟩ := P.start
  obtain ⟨_,_,_,_,_,begun',_,_,empty,_⟩ := Access.inspected pass
  cases Result.ok_injective (begun.symm.trans begun')
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,done⟩ := P.trace.stages
  have active : r.rewrites.complete = true := by rw [done]
  obtain ⟨x,load',first,choose⟩ := stages input begun P.run P.trace active empty
  have initiated := SourceScheduledSettlement.opened begun
  have plans := (SourceFinalPlans.source_resolved P.trace empty initiated.2.2).plans
  have det := detected_of x.mapped x.clean
  have firstTable : x.first.program = l.program := by rw [first,initiated.1]
  rw [← first] at choose
  have slots := Schedule.identity_storage P.stamped
  simp only [Schedule.storage,Prod.mk.injEq] at slots
  have frame := (Access.admission_frame check).2.2.1
  have patterns : a.program.patterns = r.program.patterns := by rw [frame]; exact slots.2.2.1.symm
  obtain ⟨w,sized⟩ := accepted.changed_sizes
  obtain ⟨_,other,cost⟩ := visits_of sized
  cases walk.unique other
  have placed : changed l a ⊆ slotsOf a.program := fun _ hit => (List.mem_filter.mp hit).1
  have origin : ∀ i ∈ changed l a, ∃ (j : Nat) (y z : graph.Algorithm),
      x.detected.bodies.val[j]? = some y ∧ r.program.bodies.val[j]? = some z ∧
        z.parameters.val = i ∧ ¬Ownership.DeclaredHead x.first.program z.parameters := by
    intro i hit
    obtain ⟨j,_,body,read,rfl,new⟩ := changed_of hit
    have stamped := Access.Placement.identity_stamp P.stamped
    have index := congrArg (·[j.val]?) stamped.fields
    rw [frame] at read
    simp only [List.getElem?_map,read,Option.map_some] at index
    obtain ⟨z,at_,matchZ⟩ := Option.map_eq_some_iff.mp index.symm
    have param : z.parameters = body.parameters := (congrArg graph.Algorithm.parameters matchZ :)
    have low : j.val < b.program.bodies.val.length := (List.getElem?_eq_some_iff.mp read).choose
    have lengths := (Access.Placement.checked pass ok).fixed.length
    have other := det.stable.fixed.length
    rw [firstTable] at other
    have before : j.val < x.detected.bodies.val.length := by rwa [other,← lengths]
    refine ⟨_,_,z,List.getElem?_eq_getElem before,at_,by rw [param],?_⟩
    rwa [firstTable,param]
  have budget := invoice x (selected x) plans choose patterns sized (changed_once _ _) placed origin
  rw [cost] at budget
  have cells := (accepted_size call admitted).2
  unfold HostRules.linkUnits at cells
  have bound : mass a.program ≤ 134217728 := by unfold mass; omega
  have charged : repeats a.program seen ≤ total (Ownership.HeadLists.width a.program) seen :=
    Ownership.subcost (List.diff_sublist _ _).subperm _
  have := RustM3.spaceForSource
  omega

end RustM4.Configured.SourceClauseArrival.Nesting
