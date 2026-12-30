import Proofs.M4.AbsentRoom
import Proofs.M4.ScopeBuilt

/-! Static workspace obligations for the no-table route. Neither
a completed scope, an owner chain nor an estimate on any intermediate
binder index is supplied by the caller. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel SourceImage
open Ownership (Directory Queries StackSpace HeadBudget)

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {m : budget.Meter} {reason : Option preflight.Rejection}

def ScopeSpace (g : graph.Graph) : Prop :=
  StackSpace g ∧ ∃ cost, HeadBudget g cost

theorem indexed_from_graph (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops none) (run : acquire t d profile ops policy none = .ok l)
    (ready : Prepared l policy m reason)
    (bounds : entry l m reason ≠ none → ScopeSpace l.program) :
    ∃ s, scope.build l.program l.prelude (entry l m reason) = .ok s ∧
      Ownership.Tables s ∧ Directory l.program s ∧ Completion.ScopeOrigins l.program l.prelude (entry l m reason) s ∧
      Queries l.program s ∧ s.regions.val = [] ∧ s.inferred.entries.val = [] := by
  obtain ⟨base,math,outer⟩ := ready.outer
  cases atEntry : entry l m reason with
  | none =>
    obtain ⟨s,call,ambient,_⟩ := Ownership.no_input outer
    have safe : Ownership.Traversable l.program l.prelude none := ⟨base,math,outer,by simp⟩
    obtain ⟨dir,origins,answers⟩ := Ownership.queries safe call
    exact ⟨s,call,ambient.tables,dir,origins,answers,ambient.regions,ambient.inferred⟩
  | some i =>
    obtain ⟨_,_,a,get⟩ := (no_table_image read fit run).position read (active_entry.mp atEntry).1
    obtain ⟨stack,cost,heads⟩ := bounds (by simp [atEntry])
    have stage := available read fit run
    have links := Wiring.route stage (Wiring.connected read fit run) (Wiring.lists read fit run)
    have room : Ownership.TraversalSpace l.program cost :=
      ⟨links,Wiring.distribution read fit run,stack,stage.readable.terms,heads⟩
    exact room.indexed outer get fun x mem => (Wiring.eager read fit run x mem).1

theorem scoped_from_graph (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops none) (run : acquire t d profile ops policy none = .ok l)
    (ready : Prepared l policy m reason)
    (bounds : entry l m reason ≠ none → ScopeSpace l.program) :
    ∃ s, scope.build l.program l.prelude (entry l m reason) = .ok s ∧
      Directory l.program s ∧ Completion.ScopeOrigins l.program l.prelude (entry l m reason) s ∧
      Queries l.program s ∧ s.regions.val = [] ∧ s.inferred.entries.val = [] := by
  obtain ⟨s,call,_,record⟩ := indexed_from_graph read fit run ready bounds
  exact ⟨s,call,record⟩

theorem submission_scopes (t : RustM3.Units) (cap : Usize) (profile : reader.Profile)
    (fit : CallerTables.Fits ops none) (policy : budget.Policy) :
    ∃ d l m reason, parser.parse t cap profile = .ok d ∧
      acquire t d profile ops policy none = .ok l ∧
      Acquired t d profile ops none l ∧ Prepared l policy m reason ∧
      ((entry l m reason ≠ none → ScopeSpace l.program) →
        ∃ a original, Opened l m reason a original ∧ Directory l.program a.scopes ∧
          Completion.ScopeOrigins l.program l.prelude (entry l m reason) a.scopes ∧
          Queries l.program a.scopes ∧ a.scopes.regions.val = [] ∧
          a.scopes.inferred.entries.val = []) := by
  obtain ⟨d,l,_,read,run,ok,_⟩ := submission_walk t cap profile fit policy
  obtain ⟨clock,why,ready⟩ := prepare read fit run
  refine ⟨d,l,clock,why,read,run,ok,ready,?_⟩
  intro room
  obtain ⟨s,call,answers⟩ := scoped_from_graph read fit run ready room
  obtain ⟨a,old,opened,eq⟩ := ready.enter call
  exact ⟨a,old,opened,by rwa [eq]⟩

end RustM4.Configured.Absent
