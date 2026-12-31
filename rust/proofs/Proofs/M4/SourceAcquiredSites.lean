import Proofs.M4.SourceAcquiredGraph
import Proofs.M4.SourceHolderStart
import Proofs.M4.AccessByLookup

/-! Follow the graph that actually reaches the scope builder. The
root of a document stays unassigned across both loader exits, and
the deferred recovery allocation is made only after that walk. -/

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

theorem access (lookup : Completion.SourceLookup) (examples : Access.Placement.Witnesses)
    (built : Appends) (native : Installs)
    (data : Expansion.Documents) (live : LiveDeclarations) :
    Completion.AccessConstruction := by
  apply Access.Placement.access_by_lookup lookup examples
  intro t cap profile ops policy inputs fit a id l call root ok load _ _
  by_cases over : Loading.Over t inputs
  · cases (Route.refused_root call over).hidden.symm.trans root
  exact Located.complete (acquired_sites built native data.single live fit over
    (Route.entry call over).1 ok.1 load)

end RustM4.SourceAdmission.SourceBranches.Placement
