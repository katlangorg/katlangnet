import Proofs.M4.SourceLoadedRows
import Proofs.M4.SourceRowAppend
import Proofs.M4.SourceFreeHolder

/-! A freshly installed root was a free scope in the original
document. Its member destinations are already accounted for when
the module is tagged. Subsequent splices change only the references
to the root, never its assignment field. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel Lowering SourceImage SourceImage.Imported
open modules.acquire Configured.Absent

namespace LoadedRows

private theorem root_clear {unit s g h root a left cap profile}
    (put : Placed unit s g h root a left)
    (read : parser.parse (alloc.vec.Vec.deref s.text) cap profile = .ok s.tree)
    (clean : s.tree.diagnostics.errors.val = 0)
    (index : Words.Indexed g.names)
    (fit : Lowering.Budget unit g (alloc.vec.Vec.deref s.text) s.tree) :
    Unassigned h root := by
  obtain ⟨b,get⟩ := Option.isSome_iff_exists.mp (ParserRoom.clean_root read clean)
  have free := (ParserRoom.Shells.links read).2
  obtain ⟨_,atRoot,_,each⟩ := Lowering.root s.tree (r := baseOf unit g) (by
    intro i hit
    have := (free i hit).1
    have := fit.slots.addresses
    unfold Lowering.Room
    omega)
  rw [put.appended.2.2.2] at atRoot
  cases Result.ok_injective atRoot
  obtain ⟨_,same,edge⟩ := each b get
  cases Option.some.inj same
  exact source_free_holder index fit put.appended.1 (free b get) edge

theorem mounts : Mounts := by
  intro unit s g h root a left cap profile put read clean index fit sound prior
  exact ⟨prior.append read index fit sound put.appended.2.2.1 put.appended.1,
    root_clear put read clean index fit⟩

end LoadedRows

theorem Journey.row_bound {o l g n units tasks} (path : Journey 380 o l g n units tasks) :
    Ownership.RowStorage.Separate g := path.separate LoadedRows.mounts

end RustM4.SourceAdmission.SourceBranches
