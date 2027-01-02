import Proofs.M4.SourceClauseArrivalLoad
import Proofs.M4.SourceJoinLimit

/-! Charge the admitted graph from its actual validation, then count
only what each parse and lowering can add. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel HostRules Clauses SourceAdmission SourceEntering
open SourceAdmission.SourceBranches Lowering

local infixl:65 (priority := high) " + " => HAdd.hAdd

theorem accepted_size {t cap profile ops policy table} {a : Analysis}
    (call : with_modules t cap profile ops policy (some table) = .ok a)
    (admitted : a.admission = some .Admitted) :
    nodeUnits a.program ≤ 33554432 ∧ linkUnits a.program ≤ 134217728 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,check⟩ := Access.source_entry call admitted
  obtain ⟨_,_,_,valid⟩ := admitted_validation check
  exact SourceMeter.admitted_size valid

variable {source a g h : graph.Graph} {p : Nat}

/-- A rate solely for the parser's raw tables on a narrow platform.
The standard rate of 380 already suffices on a wide platform. -/
def NarrowParse : Prop :=
  Usize.max = 4294967295 → ∀ t cap profile d, parser.parse t cap profile = .ok d →
    d.diagnostics.errors.val = 0 → Absent.volume d.tree ≤ 227 * t.val.length + 179

private theorem append_nodes {t d unit}
    (stay : SourceImage.Preserved g h)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) :
    h.nodes.val.length ≤ g.nodes.val.length + Absent.volume d.tree := by
  have longer : g.bodies.val.length ≤ h.bodies.val.length :=
    (prior% SourceEnteringRested Configured.SourceEntering.longer) fun i x get =>
      ⟨x,stay.2.2.1 i x get⟩
  obtain ⟨_,_,_,_,_,_,len,_,_,_,_,_,sizes,run⟩ := initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,members,done⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have rest : RustM2.Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have growth := Absent.Growth.owners rest (by simp [enumerated]) members
  have bound := growth.fits
  have := sizes.nodes
  unfold Absent.volume
  unfold Absent.size at bound
  omega

private theorem Trail.nodes_paid (trail : Trail source a g p)
    (rate : ∀ t cap profile d, parser.parse t cap profile = .ok d →
      d.diagnostics.errors.val = 0 → Absent.volume d.tree ≤ 227 * t.val.length + 179) :
    380 * g.nodes.val.length + 227 * p ≤ 380 * a.nodes.val.length + 800123645520 := by
  induction trail with
  | @start base _ _ _ p first _ _ small =>
    change 380 * base.nodes.val.length + 227 * p ≤ _
    have := first.nodes
    omega
  | spend _ _ ih => omega
  | words _ _ ih => exact ih
  | mark _ edit ih =>
    obtain ⟨_,_,_,rfl,_⟩ := edit
    exact ih
  | @splice _ _ _ _ x _ _ _ edit ih =>
    cases sel : x.holder with
    | none =>
      rw [sel] at edit
      obtain ⟨_,_,_,rfl,set⟩ := edit
      simpa only [set,List.length_set] using ih
    | some m =>
      rw [sel] at edit
      obtain ⟨_,_,_,rfl,_⟩ := edit
      exact ih
  | append _ _ _ read clean index fit call keep _ ih =>
    have := append_nodes keep index fit call
    have := rate _ _ _ _ read clean
    omega

private theorem Trail.nodes_wide (trail : Trail source a g p) (admitted : nodeUnits a ≤ 33554432)
    (wide : Usize.max ≠ 4294967295) : 2 * g.nodes.val.length ≤ Usize.max := by
  have := SourceScheduledRewriting.wide_max wide
  have := trail.size
  unfold nodeUnits at admitted
  unfold Absent.size at *
  omega

theorem Trail.nodes (trail : Trail source a g p) (admitted : nodeUnits a ≤ 33554432)
    (price : NarrowParse) : 2 * g.nodes.val.length ≤ Usize.max := by
  by_cases narrow : Usize.max = 4294967295
  · have := trail.nodes_paid (price narrow)
    unfold nodeUnits at admitted
    omega
  exact trail.nodes_wide admitted narrow

end RustM4.Configured.SourceClauseArrival
