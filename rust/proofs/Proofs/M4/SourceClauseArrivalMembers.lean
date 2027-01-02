import Proofs.M4.SourceClauseArrivalTrail
import Proofs.M4.SourceLoadedCount
import Proofs.M4.SourceSheetSpace

/-! The exact property count remains valid despite sharing module roots.
The charge for a fresh file also bounds its new declarations. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel Ownership SourceEntering
open SourceAdmission SourceAdmission.SourceBranches

variable {source a g h : graph.Graph} {p : Nat}

theorem Trail.distributed (trail : Trail source a g p) : Distributed g := by
  induction trail with
  | @start base item n x _ first _ get _ =>
    change total propertyCount (RustM3.write base.bodies item.body
      {x with pending := false}).val = base.members.val.length
    rw [RustM3.write_val,← show total propertyCount base.bodies.val =
      base.members.val.length from first.distributed]
    exact Nat.add_right_cancel (change_total propertyCount get {x with pending := false})
  | words _ _ ih | spend _ _ ih => exact ih
  | mark _ edit ih =>
    exact (prior% SourceLoadedCount SourceAdmission.SourceBranches.LoadedCount.mark) ih edit
  | splice _ _ _ edit ih =>
    exact (prior% SourceLoadedCount SourceAdmission.SourceBranches.LoadedCount.splice) ih edit
  | append _ _ _ read _ index fit call _ _ ih =>
    exact (prior% SourceLoadedCount SourceAdmission.SourceBranches.LoadedCount.append)
      read ih index fit call

open Lowering ParserRoom RustM2 in
private theorem append_members {t cap profile d unit} (read : parser.parse t cap profile = .ok d)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (run : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) :
    h.members.val.length ≤ g.members.val.length + 380 * t.val.length + 296 := by
  obtain ⟨_,_,_,_,_,_,_,_,same,_,_,_,_,pass⟩ := initial_keep index fit.tables fit.slots
  rw [pass] at run
  obtain ⟨_,decls,run⟩ := returned run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have rest : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have bound := (prior% SourceSheetSpace Sheet.SourceSheetSpace.owners) rest
    (by simp [enumerated]) decls
  have added := (prior% SourceSheetSpace Sheet.SourceSheetSpace.Added.members) bound
  rw [same] at added
  have paid := (Meter.covers read).trans (Meter.narrow_cells read)
  unfold allocationCount at paid
  omega

theorem Trail.properties (trail : Trail source a g p) :
    total propertyCount g.bodies.val + p ≤ 3422632304 := by
  rw [show total propertyCount g.bodies.val = g.members.val.length from trail.distributed]
  induction trail with
  | start first _ _ small => exact Nat.add_le_add first.props small
  | spend _ _ ih => omega
  | words _ _ ih => exact ih
  | mark _ edit ih =>
    obtain ⟨_,_,_,rfl,_⟩ := edit
    exact ih
  | @splice _ _ _ _ x _ _ _ edit ih =>
    cases sel : x.holder with
    | none =>
      rw [sel] at edit
      obtain ⟨_,_,_,rfl,_⟩ := edit
      exact ih
    | some m =>
      rw [sel] at edit
      obtain ⟨_,_,_,rfl,set⟩ := edit
      simpa only [set,List.length_set] using ih
  | append _ _ _ read _ index fit call _ _ ih =>
    have := append_members read index fit call
    omega

end RustM4.Configured.SourceClauseArrival
