import Proofs.M4.SourceScanPlan
import Proofs.M4.SourceWrittenPaths

/-! Discharge the source owner's visit in both real scans using
only a raw path for each declaring scope. The path is transported
before changing the module tag or installing native members. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Discovery SourceImage.Imported
open modules.acquire

theorem LiveDeclarations.owners (live : LiveDeclarations) : LinkedOwners := by
  intro t cap profile d read clean unit g h index fit call linked root atRoot n m fresh _ _ held
  obtain ⟨p,_,_,_,_,get,_⟩ := held
  obtain ⟨i,s,a,rawAt,edge,hit,kind,listed⟩ := source_member_owner index fit call m p fresh get
  have declared : s.declarations.val ≠ [] := by
    have members := linked.members _ _ rawAt _ _ edge hit
    intro blank
    rw [blank] at members
    have none : a.properties.val = [] := by
      generalize a.properties.val = ms at members ⊢
      cases members
      rfl
    exact List.ne_nil_of_mem listed none
  obtain ⟨k,whereAt,reach⟩ := (live t cap profile d read clean i s rawAt declared).translate
    read index fit call linked atRoot
  cases k with
  | row | rest => simp [SourceFormJobs.placed] at whereAt
  | body j =>
    change Lowering.Edge (Lowering.baseOf unit g).bodies i j at whereAt
    unfold Lowering.Edge at whereAt edge
    have eq : j = p.owner := UScalar.eq_of_val_eq (whereAt.trans edge.symm)
    subst j
    exact ⟨p.owner,a,reach,hit,kind,listed⟩

theorem walk_at_declarations (one : OneDocument) (live : LiveDeclarations) : WalkPlan 380 :=
  walk_from_scans one.root (root_linked one.root live.owners native_excluded collect_holders)
    (child_linked live.owners collect_holders) one.children

theorem supplied_at_declarations (one : OneDocument) (live : LiveDeclarations) : Supplied :=
  supplied_of_plan allocation_rate region_rate Imported.narrow one.root
    (walk_at_declarations one live)

end RustM4.SourceAdmission.SourceBranches
