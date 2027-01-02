import Proofs.M4.SourceClauseArrivalUnused
import Proofs.M4.SourceClauseArrivalMembers
import Proofs.M4.SourceClauseArrivalLoad

/-! The two old tables used when reserving room for the second build.
Settlement leaves both alone. Completion changes only the sites, the
index marks and the captures. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel Ownership SourceImage SourceAdmission.SourceBranches
open RustM3.Projection SourceEntering

private theorem built_counts {g : graph.Graph} {p : prelude.Prelude} {s : scope.Scopes}
    {i : graph.Instance} {a base math : graph.Algorithm} {cost : Nat → Nat}
    (space : TraversalSpace g cost) (data : Outer g p base math)
    (read : g.bodies.val[i.val]? = some a) (call : scope.build g p (some i) = .ok s) :
    s.unused.val.length ≤ g.bodies.val.length ∧
      s.properties.entries.val.length ≤ total propertyCount g.bodies.val := by
  obtain ⟨first,w,init,_,pending,run⟩ := Ownership.start data read
  obtain ⟨t,done,events,_⟩ := run_once space init.initial data read .refl init.initial.credit
    init.tables init.directory pending
  have whole : scope.build g p (some i) = inspected t g p := by rw [run,done,bind_ok]; rfl
  have inspect : inspected t g p = .ok s := whole.symm.trans call
  have count := events.census init.initial.census
  have paid := events.paid (init.initial.paid data)
  rw [inspected_count inspect,(inspection_keeps_sites inspect).properties]
  exact ⟨count.unused.trans ((Nat.le_add_left _ _).trans count.entered),
    paid.width.trans (paid.total_cost propertyCount)⟩

private theorem begin_counts {l : Loaded} {a : Analysis} {old} (input : Schedule.Input l)
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) :
    a.scopes.unused.val.length ≤ l.program.bodies.val.length ∧
      a.scopes.properties.entries.val.length ≤ total propertyCount l.program.bodies.val := by
  obtain ⟨single,_,live⟩ := Expansion.ParserJobs.source_parser_actions.documents
  obtain ⟨t,cap,profile,ops,policy,inputs,d,j,fit,legal,read,root,run,image,_,active⟩ := input
  have built := (SourceScheduledSettlement.opened start).2.2
  have entry : l.root = some j := by
    obtain ⟨_,_,_,_,_,_,_,_,same,_⟩ := image
    exact same.trans root
  obtain ⟨_,_,outer⟩ := image.outer read ParserRoom.Meter.parser_storage fit
  obtain ⟨_,_,_,get⟩ := image.position read entry
  rw [entry] at built
  by_cases localOnly : Unloaded.Local l inputs
  · obtain ⟨_,room⟩ := Unloaded.space read fit run image localOnly active.1
      (Unloaded.local_shape read fit run image localOnly)
    exact built_counts room outer get built
  cases inputs with
  | none => exact (localOnly (.inl rfl)).elim
  | some table =>
    obtain ⟨_,room⟩ := (single.single.imported live fit legal read run
      (fun h => localOnly (.inr h))).2 policy active.1
    exact built_counts room outer get built

private theorem unused_stable {s t : scope.Scopes} (steps : Settlement.Updates t s) :
    t.unused = s.unused := by
  induction steps with
  | refl => rfl
  | promoted _ _ ih | excluded _ _ ih | flag _ _ ih => exact ih

theorem old_counts (facts : SourceScheduledChecks.Standings) {t cap profile ops policy table}
    (fit : CallerTables.Fits ops (some table)) (legal : ¬Loading.Over t (some table)) {a : Analysis}
    (call : with_modules t cap profile ops policy (some table) = .ok a)
    (admitted : a.admission = some .Admitted) :
    a.scopes.unused.val.length ≤ 33554432 ∧
      a.scopes.properties.entries.val.length ≤ 33554432 := by
  have actions := Expansion.ParserJobs.source_parser_actions
  have read := (Route.entry call legal).1
  obtain ⟨_,_,l,b,_,_,_,load,pass,ok,pub,root,_⟩ := Access.source_entry call admitted
  obtain ⟨_,_,_,_,eq,_⟩ := Route.on_root pub ok root
  have document : a.document = b.document := by rw [eq]
  have scopes : a.scopes = b.scopes := by rw [eq]
  rw [document] at read
  have input := passes_input fit legal read (by rw [← document]; exact load) pass ok
  obtain ⟨x,r,d,P⟩ := SourceRecording.passed actions input pass ok
  have clear := P.trace.clear
  obtain ⟨old,start⟩ := P.start
  have state : SourceScheduledChecks.Stamped l x r d b.program :=
    ⟨⟨input,P.start,P.run,clear,facts _ input _ old start _ P.run clear⟩,P.stamped⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,settle,_⟩ := P.trace.stages
  have updates := Settlement.updates settle
  obtain ⟨u,cover,whole⟩ := state.covered
  cases Result.ok_injective (cover.symm.trans P.covered)
  have unused : b.scopes.unused = r.scopes.unused := by rw [whole.frame]
  have props : b.scopes.properties = r.scopes.properties := by rw [whole.frame]
  rw [scopes,unused,props,unused_stable updates,(updates.tracks (.refl _)).properties]
  obtain ⟨one,two⟩ := begin_counts input start
  have count := (Schedule.census actions input (.refl _)).2.2
  have same : total propertyCount l.program.bodies.val = l.program.members.val.length :=
    (Schedule.initial_counts actions input).1
  omega

theorem Outcome.room {a : Analysis} {g : graph.Graph} {place body}
    {source} (result : Outcome source a place g body) (unused : a.scopes.unused.val.length ≤ 33554432)
    (props : a.scopes.properties.entries.val.length ≤ 33554432) :
    a.scopes.unused.val.length + g.bodies.val.length ≤ Usize.max ∧
    a.scopes.properties.entries.val.length + vacancy (widthAt g) (grown g a.scopes) ≤ Usize.max := by
  obtain ⟨_,trail⟩ := result.trail
  have levels := result.old.levels
  have longer := (prior% SourceEnteringRested Configured.SourceEntering.Extends.size) trail.keeps
  have len : (grown g a.scopes).length = g.bodies.val.length := by
    rw [grown,List.length_append,List.length_replicate]
    omega
  have vacant : vacancy (widthAt g) (grown g a.scopes) ≤ total propertyCount g.bodies.val :=
    vacancy_bodies propertyCount len
  have := RustM3.Driver.platform
  have := trail.properties
  have := trail.bodies
  omega

end RustM4.Configured.SourceClauseArrival
