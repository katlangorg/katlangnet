import Proofs.M4.SourceAcquiredGraph
import Proofs.M4.SourceRecoveredSpace
import Proofs.M4.ScheduledRoots
import Proofs.M4.BillLookup

/-! Module entry on the production graph. A successful import needs a
clean root, including when its declaration is installed by a cache hit.
A root with errors still runs discovery before skipping every fetch. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage Configured Ownership

variable {t : Slice U16} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
  {ops : Slice prelude.Operation} {table : modules.source.Inputs} {l : Loaded}
  {policy : budget.Policy}

theorem imported_clean (fit : CallerTables.Fits ops (some table))
    (read : parser.parse t cap profile = .ok d)
    (run : katlang_kernel.acquire t d profile ops policy (some table) = .ok l)
    (imported : ¬Unloaded.NoUnit l.modules) : d.diagnostics.errors.val = 0 := by
  by_contra errors
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,p,v,stage,extra⟩ := initial_more (left := Resources.count table.resources.val)
    (ops := ops) first budget (Resources.sufficient (allocation_room read) fit)
  have quiet : SkipsFetch v p d := .inl (fun eq => errors (by rw [eq]; rfl))
  have noneAt := (stage.skipped (extra.room.space.restrict (Nat.le_succ _)).words quiet run).2.2.1
  apply imported
  intro unit source found
  simp [SourceImage.Recorded,noneAt] at found

theorem OneDocument.imported (one : OneDocument) (live : LiveDeclarations)
    (fit : CallerTables.Fits ops (some table)) (legal : ¬Loading.Over t (some table))
    (read : parser.parse t cap profile = .ok d)
    (run : katlang_kernel.acquire t d profile ops policy (some table) = .ok l)
    (used : ¬Unloaded.NoUnit l.modules) :
    Edges l.program ∧ ∀ p, Absent.initialFailure l.program p = none →
      ∃ cost, TraversalSpace l.program cost := by
  have clean := imported_clean fit read run used
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage⟩ := SourceImage.initial first budget
    (SourceImage.sufficient (allocation_room read) fit)
  obtain ⟨_,_,_,slot,atEnd⟩ := one.recovery live fit legal read clean stage run
  dsimp only at atEnd
  obtain ⟨_,_,_,_,_,path,_⟩ := atEnd
  exact path.recovered slot

def BlockedAcquisition : Prop :=
  ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
    ¬Loading.Over t (some table) → ∀ d, parser.parse t cap profile = .ok d →
      d.root ≠ none → d.diagnostics.errors.val ≠ 0 →
        ∃ l, katlang_kernel.acquire t d profile ops policy (some table) = .ok l

theorem OneDocument.start (one : OneDocument) (live : LiveDeclarations)
    (errors : BlockedAcquisition) : ModuleStart where
  acquire t cap profile ops policy table fit legal d read root := by
    by_cases clean : d.diagnostics.errors.val = 0
    · obtain ⟨l,run,_⟩ := one.acquire live fit legal read clean policy
      exact ⟨l,run⟩
    exact errors _ _ _ _ _ _ fit legal _ read root clean
  history t cap profile ops policy table fit legal d l read _ clean run := by
    obtain ⟨_,again,image⟩ := one.acquire live fit legal read clean policy
    cases Result.ok_injective (again.symm.trans run)
    exact image
  imported _ _ _ _ _ _ fit legal _ _ read _ run _ used :=
    (one.imported live fit legal read run used).1

theorem OneDocument.first_lookup (one : OneDocument) (live : LiveDeclarations)
    {t cap profile ops policy inputs d l} (fit : CallerTables.Fits ops inputs)
    (legal : ¬Loading.Over t inputs)
    (read : parser.parse t cap profile = .ok d) (root : d.root ≠ none)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l)
    (clear : Absent.initialFailure l.program policy = none) : InitialEvidence l := by
  by_cases localOnly : Unloaded.Local l inputs
  · exact Unloaded.initial_local read fit run image localOnly clear
  cases inputs with
  | none => exact (localOnly (.inl rfl)).elim
  | some table =>
    have used := fun h => localOnly (.inr h)
    obtain ⟨_,room⟩ := (one.imported live fit legal read run used).2 policy clear
    obtain ⟨_,_,outer⟩ := image.outer read ParserRoom.Meter.parser_storage fit
    obtain ⟨i,get⟩ := Option.ne_none_iff_exists'.mp root
    have entry : l.root = some i := by
      obtain ⟨_,_,_,_,_,_,_,_,same,_⟩ := image
      exact same.trans get
    obtain ⟨_,_,a,hit⟩ := image.position read entry
    obtain ⟨_,before,_,_,_,after⟩ := room.before_inspection outer hit
    intro s built
    rw [entry,before] at built
    obtain ⟨tabs,dir,origins,answers⟩ := after s built
    exact ⟨tabs,dir,by rw [entry]; exact origins,answers⟩

end RustM4.SourceAdmission.SourceBranches
