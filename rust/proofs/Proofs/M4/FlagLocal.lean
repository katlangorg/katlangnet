import Proofs.M4.FlagWork
import Proofs.M4.IdleNames

/-! Initial lookup after a caller-supplied module table can include
pending clauses. Here no imported source has contributed a root.
The seed, propagation and fixed-list scans all run when needed. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

theorem Prefix.before_promotion {g p s xs t ys} (trace : Prefix g p s xs t ys) :
    t.inferred = s.inferred := by
  induction trace with
  | refl => rfl
  | next _ step ih =>
    cases step with
    | shared | present | last | child => exact ih
    | openLevel _ _ registered => exact registered.unchanged.trans ih
    | occurrence _ _ _ _ record => exact record.promoted.trans ih

theorem before_promotion {g p root s} (origin : Completion.ScopeOrigins g p root s) :
    s.inferred.entries.val = [] := by
  obtain ⟨_,_,u,t,_,_,_,empty,_,history,_,_,_,index,_⟩ := origin
  rw [index]
  cases root with
  | none =>
    change t = u at history
    rw [history,empty]
  | some i =>
    obtain ⟨_,_,trace⟩ := history
    rw [trace.before_promotion,empty]

end RustM4.Ownership

namespace RustM4.Configured.Unloaded

open Aeneas.Std katlang_kernel Ownership SourceImage Absent

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {inputs : Option modules.source.Inputs}

theorem local_scopes (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l)
    (localOnly : Local l inputs) (clear : initialFailure l.program policy = none) :
    ∃ s, scope.build l.program l.prelude l.root = .ok s ∧ FirstLookup l s ∧
      s.inferred.entries.val = [] := by
  obtain ⟨_,_,outer⟩ := image.outer read ParserRoom.Meter.parser_storage fit
  have build : ∃ s, scope.build l.program l.prelude l.root = .ok s := by
    cases root : l.root with
    | none =>
      obtain ⟨s,call,_⟩ := no_input outer
      exact ⟨s,call⟩
    | some i =>
      obtain ⟨_,_,_,get⟩ := image.position read root
      obtain ⟨_,room⟩ := space read fit run image localOnly clear
        (local_shape read fit run image localOnly)
      obtain ⟨s,enter,_,_,origins,_⟩ := room.before_inspection outer get
      obtain ⟨prop,found⟩ := Configured.directive (Idle.acquired_catalogue image)
      have safe := (physical read fit run image localOnly).2.1
      have listed := (PropertyOwners.acquisition_positions run).1
      obtain ⟨v,inspect,_⟩ := FixedMiss.inspection room.edges safe listed origins room.stack clear prop.name
      rw [enter]
      by_cases empty : s.regions.val.length = 0
      · exact ⟨s,by simp [inspected,alloc.vec.Vec.is_empty,alloc.vec.Vec.length,empty]⟩
      exact ⟨v,by simp [inspected,alloc.vec.Vec.is_empty,alloc.vec.Vec.length,empty,found,inspect]⟩
  obtain ⟨s,built⟩ := build
  have initial := initial_local read fit run image localOnly clear s built
  exact ⟨s,built,initial,before_promotion initial.owners⟩

theorem local_entry (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l)
    (localOnly : Local l inputs) (live : Entered l policy) :
    ∃ m a old, Absent.Prepared l policy m none ∧ Opened l m none a old ∧
      katlang_kernel.begin l = .ok (a,old,l.root) ∧ m.failure = none ∧
      FirstLookup l a.scopes ∧ a.scopes.inferred.entries.val = [] := by
  obtain ⟨m,first,_,cancel⟩ := source_meter l.program policy
  have ready : Absent.Prepared l policy m none :=
    ⟨(Idle.settings run).1,live.2.1,first,cancel,live.2.2,
      image.outer read ParserRoom.Meter.parser_storage fit⟩
  have clear := (source_initial_stop first).trans live.1
  have eq : entry l m none = l.root := by simp [entry,clear]
  obtain ⟨s,built,look,empty⟩ := local_scopes read fit run image localOnly live.1
  obtain ⟨a,old,opened,same⟩ := ready.enter (s := s) (by rwa [eq])
  exact ⟨m,a,old,ready,opened,eq ▸ opened.run,clear,by rwa [same],by rwa [same]⟩

end RustM4.Configured.Unloaded
