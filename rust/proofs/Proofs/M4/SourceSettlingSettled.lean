import Proofs.M4.SourceSettlingTables
import Proofs.M4.SourceSettlingBodies
import Proofs.M4.SourceSettlingLists

/-! Everything that a clean settlement leaves. The scope builder gives the seats
and the parents, the parser and the loader give the parameter lists, and the
settlement itself gives the recovered names and the kept answers. -/

namespace RustM4.Configured.SourceSettling

open Aeneas Aeneas.Std Result katlang_kernel SourceAdmission.SourceBranches
open SourceScheduledResolution (NarrowRoom FallbackRoom opening_deep)
open SourceScheduledRewriting (ready)

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
  {k : «structure».solve.Layers} {m : budget.Meter}

/-- The settlement starts with the tables of the loaded program. -/
theorem settled_lists (state : Schedule.Settled l a s f k m) :
    (∀ v ∈ a.program.patterns.val, ∃ ys,
      Patterns.Expansion a.program v.val ys ∧ ys.length ≤ 134217728) ∧
    a.program.patterns.val.length ≤ 33554432 ∧
    (a.program.patterns.val.map fun v => v.val.length).sum ≤ 134217728 := by
  obtain ⟨input,⟨old,start⟩,_⟩ := state
  obtain ⟨_,_,nodes,links⟩ :=
    Schedule.initial_counts Expansion.ParserJobs.source_parser_actions input
  obtain ⟨order,safe⟩ := Order.input_ordered Expansion.ParserJobs.source_parser_actions input
  rw [(SourceScheduledSettlement.opened start).1]
  simp only [HostRules.nodeUnits,HostRules.linkUnits] at nodes links
  refine ⟨fun v mem => ?_,by omega,by omega⟩
  obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨ys,flat,less⟩ := Order.flattened order safe.unique read
  exact ⟨ys,flat,by omega⟩

/-- Everything that the later stages read after a clean settlement. -/
theorem source_settled_facts (narrow : NarrowRoom) (few : FallbackRoom)
    (state : Schedule.Settled l a s f k m) (clean : m.failure = none) : Firm a s f := by
  have base := ready narrow few state clean
  have ground := base.known.ground
  have levels := ground.levels
  have large : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  obtain ⟨slim,native⟩ := settled_slim narrow state clean
  obtain ⟨bodies,_,_,_,_,_,built,listed⟩ := settled_built state
  have forest := (settled_forest state ground.members).2.1
  have directive : f.prelude.directive.val < a.program.members.val.length := by
    obtain ⟨input,⟨old,start⟩,_⟩ := state
    rw [native]
    exact (opening_deep Expansion.ParserJobs.source_parser_actions input start).2.directive
  have written : ∀ n, Placed s n → SourceScheduledSettlement.Written a.program n :=
    fun n ⟨v,mem,hit⟩ => ground.occurrences v mem n hit
  refine {
    ground := ground
    held := base.known.held
    seats := ?_
    upward := fun i low => built.upward i (levels ▸ low)
    uses := settled_uses state
    directive := directive
    misses := settled_misses state
    levels := forest
    root := listed
    recovered := base.known.recovered
    answers := slim.1
    providers := settled_supplied narrow state clean
    parents := levels ▸ built.parents
    owners := ?_
    rows := built.rows
    parts := built.parts
    lists := (settled_lists state).1
    counts := (settled_lists state).2 }
  · intro v mem
    have seat := built.seats v mem
    unfold SourceScheduledChecks.Seated
    cases tag : v.ingress with
    | none => trivial
    | some e =>
      have known := seat e tag
      cases e <;> first | exact known | exact fun r hit => written _ (built.rows v mem r hit)
  · intro r hit
    obtain ⟨i,low,read⟩ := List.mem_iff_getElem.mp hit
    obtain ⟨n,rfl⟩ : ∃ n : graph.Node, n.val = i := Lowering.address (low.trans_le s.sites.property)
    exact base.known.owners n r (by rw [List.getElem?_eq_getElem low,read])

end RustM4.Configured.SourceSettling
