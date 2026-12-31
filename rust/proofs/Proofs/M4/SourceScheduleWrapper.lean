import Proofs.M4.SourceSchedulePublish
import Proofs.M4.SourceScanZone
import Proofs.M4.AdmissionRecords
import Proofs.M4.SourceCutoff
import Proofs.M4.LayoutRead

/-! Address evidence before admission. Derive the root read and the
member table from completed exposure, without assuming that check_root
returns. Its new expression changes neither the owners nor the slots. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel RustM3.Projection SourceAdmission
  SourceImage.PropertyOwners Host.Storage

variable {l : Loaded} {a : Analysis} {id : graph.Instance}

private theorem stored (pass : passes l = .ok a) (yes : Eligible a) (root : a.root = some id) :
    Access.Layout a.program a.scopes ∧ ∃ b, a.program.bodies.val[id.val]? = some b := by
  have join := Applied.join pass yes
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,proof⟩ := join.route
  obtain ⟨_,_,_,create,_,_,_,rows,_⟩ := proof.actual
  rw [← join.root,root] at rows
  obtain ⟨b,read,_⟩ := Access.stored_head rows
  exact ⟨Access.layout_created create,b,read⟩

theorem prepared (input : Input l) (pass : passes l = .ok a) (yes : Eligible a)
    (root : a.root = some id) (ns : alloc.vec.Vec graph.Expression)
    (g : graph.Graph) (frame : g = {a.program with nodes := ns}) (rest : Remaining g) :
    Listed g ∧ Distinct g ∧ Addressed g g.bodies.val.length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,load,_⟩ := input
  obtain ⟨layout,b,slot⟩ := stored pass yes root
  have stable := Access.Placement.checked pass yes
  have listed : Listed g := by rw [frame]; exact stable.listed (acquired load)
  have read : g.bodies.val[id.val]? = some b := by rw [frame]; exact slot
  have groups := (rest.bodies _ (List.mem_of_getElem? read)).2.2.1
  have once := Clauses.SourceFields.distinct load stable
  refine ⟨listed,by rw [frame]; exact once,
    Nat.zero_lt_of_lt groups,?_,by simp [listed.1],rest.room,le_rfl,rest.bodies,
    by rw [frame]; exact layout.members,rest.terms,rest.rows,rest.chains,rest.patterns⟩
  intro x mem key atKey
  obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  obtain ⟨k,rfl⟩ := Lowering.address (lt.trans_le g.bodies.property)
  obtain ⟨_,prop,_⟩ := listed.2 k x get key atKey
  exact (List.getElem?_eq_some_iff.mp prop).choose

end RustM4.Configured.Schedule
