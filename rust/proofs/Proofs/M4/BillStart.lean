import Proofs.M4.BillLookup

/-! Initial scope construction for submitted sources. A stopped
entry registers the two prelude namespaces and visits no root.
A running entry with no resource or pending body has the storage
it needs on either pointer width. -/

namespace RustM4.Configured.Unloaded

open Aeneas.Std katlang_kernel Ownership SourceImage Absent

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {inputs : Option modules.source.Inputs}

structure Start (l : Loaded) (a : Analysis) (root : Option graph.Instance) : Prop where
  tables : Tables a.scopes
  directory : Directory l.program a.scopes
  source : Completion.ScopeOrigins l.program l.prelude root a.scopes
  queries : Queries l.program a.scopes
  regions : a.scopes.regions.val = []
  initial : a.scopes.inferred.entries.val = []

theorem open_graph (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l)
    (stable : inputs = none ∨ Unchanged l) {m why} (ready : Absent.Prepared l policy m why) :
    ∃ a old, Opened l m why a old ∧ Start l a (entry l m why) := by
  cases selected : entry l m why with
  | none =>
    obtain ⟨base,math,outer⟩ := ready.outer
    obtain ⟨s,call,ambient,_⟩ := no_input outer
    have safe : Traversable l.program l.prelude none := ⟨base,math,outer,by simp⟩
    obtain ⟨dir,origins,answers⟩ := queries safe call
    obtain ⟨a,old,opened,eq⟩ := ready.enter (s := s) (by rwa [selected])
    exact ⟨a,old,opened,by
      constructor <;> rw [eq]
      · exact ambient.tables
      · exact dir
      · exact origins
      · exact answers
      · exact ambient.regions
      exact ambient.inferred⟩
  | some i =>
    obtain ⟨root,_,clear⟩ := active_entry.mp selected
    have live : initialFailure l.program l.deferred.policy = none := by
      rw [ready.config]
      exact (source_initial_stop ready.start).symm.trans clear
    obtain ⟨s,call,lookup,regions,initial⟩ := indexed read fit run image stable live
      (local_shape read fit run image (unchanged_local stable))
    obtain ⟨a,old,opened,eq⟩ := ready.enter (s := s) (by rwa [selected,←root])
    refine ⟨a,old,opened,?_⟩
    rw [←root]
    constructor <;> rw [eq]
    · exact lookup.tables
    · exact lookup.directory
    · exact lookup.owners
    · exact lookup.queries
    · exact regions
    exact initial

theorem entered (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l)
    (stable : inputs = none ∨ Unchanged l) (live : Entered l policy) :
    ∃ m a old, Absent.Prepared l policy m none ∧ Opened l m none a old ∧
      katlang_kernel.begin l = .ok (a,old,l.root) ∧ m.failure = none ∧ Start l a l.root := by
  obtain ⟨m,first,_,cancel⟩ := source_meter l.program policy
  have ready : Absent.Prepared l policy m none :=
    ⟨(Idle.settings run).1,live.2.1,first,cancel,live.2.2,
      image.outer read ParserRoom.Meter.parser_storage fit⟩
  obtain ⟨a,old,opened,tables⟩ := open_graph read fit run image stable ready
  have clear := (source_initial_stop first).trans live.1
  have eq : entry l m none = l.root := by simp [entry,clear]
  exact ⟨m,a,old,ready,opened,eq ▸ opened.run,clear,eq ▸ tables⟩

end RustM4.Configured.Unloaded

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel SourceImage

theorem submission_start (t : RustM3.Units) (cap : Usize) (profile : reader.Profile)
    {ops : Slice prelude.Operation} (fit : CallerTables.Fits ops none) (policy : budget.Policy) :
    ∃ d l m why a old, parser.parse t cap profile = .ok d ∧
      acquire t d profile ops policy none = .ok l ∧
      Acquired t d profile ops none l ∧ Absent.Prepared l policy m why ∧
      Opened l m why a old ∧ Unloaded.Start l a (entry l m why) := by
  obtain ⟨d,l,_,read,run,image,_⟩ := submission_walk t cap profile fit policy
  obtain ⟨m,why,ready⟩ := prepare read fit run
  obtain ⟨a,old,opened,result⟩ := Unloaded.open_graph read fit run image (.inl rfl) ready
  exact ⟨d,l,m,why,a,old,read,run,image,ready,opened,result⟩

end RustM4.Configured.Absent
