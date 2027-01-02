import Proofs.M4.FlagLocal
import Proofs.M4.SourceLoadedStart

/-! Open an analysis that passed the meter and structural checks.
After a real import, the steps of the same loader run keep every
address readable through the recovery slot. The scope builder can
then inspect pending clauses and return. Without an imported unit,
the local entry already supplies this stage. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel Ownership SourceImage SourceAdmission.SourceBranches

namespace SourceScheduledEntry

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {inputs : Option modules.source.Inputs} {table : modules.source.Inputs}

/-- The analyzed graph includes the recovery slot allocated after loading. -/
theorem imported_readable (one : OneDocument) (live : LiveDeclarations)
    (fit : CallerTables.Fits ops (some table)) (legal : ¬Loading.Over t (some table))
    (read : parser.parse t cap profile = .ok d)
    (run : katlang_kernel.acquire t d profile ops policy (some table) = .ok l)
    (used : ¬Unloaded.NoUnit l.modules) : Absent.Readable l.program := by
  have clean := imported_clean fit read run used
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage⟩ := SourceImage.initial first budget
    (SourceImage.sufficient (allocation_room read) fit)
  obtain ⟨_,_,_,slot,atEnd⟩ := one.recovery live fit legal read clean stage run
  dsimp only at atEnd
  obtain ⟨_,_,_,_,_,path,_⟩ := atEnd
  exact ((Absent.Growth.fresh slot).holds (path.registered.safe path.access)).readable
    (PropertyOwners.acquisition_positions run).1

theorem imported_build (one : OneDocument) (live : LiveDeclarations)
    (fit : CallerTables.Fits ops (some table)) (legal : ¬Loading.Over t (some table))
    (read : parser.parse t cap profile = .ok d)
    (run : katlang_kernel.acquire t d profile ops policy (some table) = .ok l)
    (image : Acquired t d profile ops (some table) l)
    (used : ¬Unloaded.NoUnit l.modules) {i} (root : l.root = some i)
    (clear : Absent.initialFailure l.program policy = none) :
    ∃ s, scope.build l.program l.prelude l.root = .ok s := by
  obtain ⟨_,room⟩ := (one.imported live fit legal read run used).2 policy clear
  obtain ⟨_,_,outer⟩ := image.outer read ParserRoom.Meter.parser_storage fit
  obtain ⟨_,_,_,get⟩ := image.position read root
  obtain ⟨s,enter,_,_,origins,_⟩ := room.before_inspection outer get
  obtain ⟨prop,found⟩ := Configured.directive (Idle.acquired_catalogue image)
  have safe := imported_readable one live fit legal read run used
  have listed := (PropertyOwners.acquisition_positions run).1
  obtain ⟨v,inspect,_⟩ :=
    FixedMiss.inspection room.edges safe listed origins room.stack clear prop.name
  rw [root,enter]
  by_cases empty : s.regions.val.length = 0
  · exact ⟨s,by simp [inspected,alloc.vec.Vec.is_empty,alloc.vec.Vec.length,empty]⟩
  exact ⟨v,by simp [inspected,alloc.vec.Vec.is_empty,alloc.vec.Vec.length,empty,found,inspect]⟩

theorem scopes (one : OneDocument) (live : LiveDeclarations)
    (fit : CallerTables.Fits ops inputs) (legal : ¬Loading.Over t inputs)
    (read : parser.parse t cap profile = .ok d) (root : d.root ≠ none)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l)
    (clear : Absent.initialFailure l.program policy = none) :
    ∃ s, scope.build l.program l.prelude l.root = .ok s ∧ FirstLookup l s ∧
      s.inferred.entries.val = [] := by
  by_cases localOnly : Unloaded.Local l inputs
  · exact Unloaded.local_scopes read fit run image localOnly clear
  cases inputs with
  | none => exact (localOnly (.inl rfl)).elim
  | some table =>
    obtain ⟨i,get⟩ := Option.ne_none_iff_exists'.mp root
    have entry : l.root = some i := by
      obtain ⟨_,_,_,_,_,_,_,_,same,_⟩ := image
      exact same.trans get
    obtain ⟨s,built⟩ := imported_build one live fit legal read run image
      (fun h => localOnly (.inr h)) entry clear
    have initial := one.first_lookup live fit legal read root run image clear s built
    exact ⟨s,built,initial,before_promotion initial.owners⟩

/-- `Opened` covers both report cases. A provisional run starts with an
empty sink and sets the original one aside. -/
theorem opened (one : OneDocument) (live : LiveDeclarations)
    (fit : CallerTables.Fits ops inputs) (legal : ¬Loading.Over t inputs)
    (read : parser.parse t cap profile = .ok d) (root : d.root ≠ none)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l) (active : Entered l policy) :
    ∃ m a old, Absent.Prepared l policy m none ∧ Absent.Opened l m none a old ∧
      katlang_kernel.begin l = .ok (a,old,l.root) ∧ m.failure = none ∧
      FirstLookup l a.scopes ∧ a.scopes.inferred.entries.val = [] := by
  obtain ⟨m,first,_,cancel⟩ := source_meter l.program policy
  have ready : Absent.Prepared l policy m none :=
    ⟨(Idle.settings run).1,active.2.1,first,cancel,active.2.2,
      image.outer read ParserRoom.Meter.parser_storage fit⟩
  have clear := (source_initial_stop first).trans active.1
  have eq : Absent.entry l m none = l.root := by simp [Absent.entry,clear]
  obtain ⟨s,built,look,empty⟩ := scopes one live fit legal read root run image active.1
  obtain ⟨a,old,receipt,same⟩ := ready.enter (s := s) (by rwa [eq])
  exact ⟨m,a,old,ready,receipt,eq ▸ receipt.run,clear,by rwa [same],by rwa [same]⟩

end SourceScheduledEntry

theorem source_scheduled_entry (one : OneDocument) (live : LiveDeclarations) :
    ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs → ¬Loading.Over t inputs →
      ∀ d l i, parser.parse t cap profile = .ok d → d.root = some i →
        acquire t d profile ops policy inputs = .ok l →
        Acquired t d profile ops inputs l → Edges l.program → Entered l policy →
          ∃ a old, katlang_kernel.begin l = .ok (a,old,l.root) ∧
            FirstLookup l a.scopes ∧ a.scopes.inferred.entries.val = [] := by
  intro t cap profile ops policy inputs fit legal d l i read root run image _ active
  obtain ⟨_,a,old,_,_,start,_,look,empty⟩ := SourceScheduledEntry.opened one live fit legal read
    (by simp [root]) run image active
  exact ⟨a,old,start,look,empty⟩

end RustM4.Configured
