import Proofs.M4.SourceAcquiredGraph
import Proofs.M4.SourceHolderStart
import Proofs.M4.AcquiredPlacement
import Proofs.M4.SourceTranslatedSites
import Proofs.M4.SourcePreludePlacement

/-! The root stays clear of deconstruction holders through acquisition,
including recovery allocation after loading. The prelude adds no holders. -/

namespace RustM4.SourceAdmission.SourceBranches.Placement

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported
open RustM3.Projection

def Installs : Prop :=
  ∀ {g h ops p}, prelude.install g ops = .ok (p,h) → Suffix g h

theorem acquired_sites (built : Appends) (native : Installs)
    (one : OneDocument) (live : LiveDeclarations)
    {t cap profile ops policy inputs d l} (fit : CallerTables.Fits ops inputs)
    (legal : ¬Loading.Over t inputs)
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (call : katlang_kernel.acquire t d profile ops policy inputs = .ok l) :
    Located l.program l.root := by
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage⟩ := SourceImage.initial first budget
    (SourceImage.sufficient (allocation_room read) fit)
  have old := initial built read stage (native stage.install)
  obtain ⟨root,_,b,slot,prior⟩ := one.recovery live fit legal read clean stage call
  rw [root]
  apply Located.slot _ slot
  cases inputs with
  | none =>
    dsimp only at prior
    rw [prior]
    exact old
  | some table =>
    dsimp only at prior
    obtain ⟨_,_,_,_,_,path,_⟩ := prior
    exact path.located built old

theorem Located.complete {l : Loaded} (placed : Located l.program l.root) :
    Access.Placement.Deconstructions l :=
  ⟨placed.sites.authors,fun i get => (placed.entry i get).2,placed.sites.arms,placed.sites.blocks⟩

theorem installs : Installs := by
  intro g h ops p call
  exact source_prelude_placement call

end RustM4.SourceAdmission.SourceBranches.Placement
