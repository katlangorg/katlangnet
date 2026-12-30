import Proofs.M4.AbsentEmpty
import Proofs.M4.ScopeLimits
import Proofs.M4.LoadedScopes

/-! No caller module table. Every body starts eager, so a completed
traversal has no pending region to inspect. Factor out exactly the
allocation and expansion claims at an admitted source root. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel SourceImage

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {m : budget.Meter} {reason : Option preflight.Rejection}

open Ownership (FitsWork Directory Queries Outer)

def RoomAt (l : Loaded) (i : graph.Instance) : Prop :=
  ∀ a base math, l.program.bodies.val[i.val]? = some a →
    Outer l.program l.prelude base math → FitsWork l.program l.prelude i a base math

theorem scope_bound (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops none) (run : acquire t d profile ops policy none = .ok l) :
    AllowsTraversal l ↔ ∀ i, l.root = some i → RoomAt l i := by
  have source := no_table_image read fit run
  have links := Wiring.route (available read fit run) (Wiring.connected read fit run)
    (Wiring.lists read fit run)
  constructor
  · intro ok i root a base math get data
    obtain ⟨prior,_⟩ := source.position read root
    exact (Ownership.safe_iff links data get).mp (ok i a base math root prior get data)
  intro room i a base math root _ get data
  exact (Ownership.safe_iff links data get).mpr (room i root a base math get data)

theorem scopes (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops none)
    (run : acquire t d profile ops policy none = .ok l) (ready : Prepared l policy m reason)
    (room : ∀ i, entry l m reason = some i → RoomAt l i) :
    ∃ s, scope.build l.program l.prelude (entry l m reason) = .ok s ∧
      Directory l.program s ∧ Completion.ScopeOrigins l.program l.prelude (entry l m reason) s ∧
      Queries l.program s ∧ s.regions.val = [] ∧ s.inferred.entries.val = [] := by
  obtain ⟨base,math,outer⟩ := ready.outer
  have construct : Ownership.Traversable l.program l.prelude (entry l m reason) := by
    refine ⟨base,math,outer,?_⟩
    intro i atEntry
    have root := (active_entry.mp atEntry).1
    obtain ⟨_,_,a,get⟩ := (no_table_image read fit run).position read root
    have links := Wiring.route (available read fit run) (Wiring.connected read fit run)
      (Wiring.lists read fit run)
    exact ⟨a,get,(Ownership.safe_iff links outer get).mpr (room i atEntry a base math get outer)⟩
  have complete : ∃ s, scope.build l.program l.prelude (entry l m reason) = .ok s ∧
      s.regions.val = [] ∧ s.inferred.entries.val = [] := by
    obtain ⟨u,v,data,entryBound⟩ := construct
    cases entered : entry l m reason with
    | none =>
      obtain ⟨s,call,ambient,_⟩ := Ownership.no_input data
      exact ⟨s,call,ambient.regions,ambient.inferred⟩
    | some i =>
      obtain ⟨_,get,safe⟩ := entryBound i entered
      have early := Wiring.eager read fit run
      obtain ⟨_,s,_,call,_,_,_,_,_,_,_,inferred,regions⟩ :=
        Ownership.construct_scopes data get safe fun x mem => (early x mem).1
      exact ⟨s,call,regions,inferred⟩
  obtain ⟨s,call,rest⟩ := complete
  obtain ⟨dir,origins,answers⟩ := Ownership.queries construct call
  exact ⟨s,call,dir,origins,answers,rest⟩

theorem submission_entry (t : RustM3.Units) (cap : Usize) (profile : reader.Profile)
    (fit : CallerTables.Fits ops none) (policy : budget.Policy) :
    ∃ d l m reason, parser.parse t cap profile = .ok d ∧
      acquire t d profile ops policy none = .ok l ∧
      Acquired t d profile ops none l ∧ Prepared l policy m reason ∧
      ((∀ i, entry l m reason = some i → RoomAt l i) →
        ∃ a original, Opened l m reason a original ∧ Directory l.program a.scopes ∧
          Completion.ScopeOrigins l.program l.prelude (entry l m reason) a.scopes ∧
          Queries l.program a.scopes ∧ a.scopes.regions.val = [] ∧
          a.scopes.inferred.entries.val = []) := by
  obtain ⟨d,l,_,read,run,ok,_⟩ := submission_walk t cap profile fit policy
  obtain ⟨clock,why,ready⟩ := prepare read fit run
  refine ⟨d,l,clock,why,read,run,ok,ready,?_⟩
  intro room
  obtain ⟨s,call,answers⟩ := scopes read fit run ready room
  obtain ⟨a,old,opened,eq⟩ := ready.enter call
  exact ⟨a,old,opened,by rwa [eq]⟩

end RustM4.Configured.Absent
