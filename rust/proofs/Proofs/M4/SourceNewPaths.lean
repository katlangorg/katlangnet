import Proofs.M4.SourceRegistered
import Proofs.M4.SourceFreshNodes
import Proofs.M4.SourceFreshBodies

/-! A scan starts at a newly installed root and does not leave
its own document. The two lower bounds concern physical addresses,
including the addresses of projection helpers. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery

variable {g h : graph.Graph} {unit : graph.Unit} {t : Slice U16} {cap : Usize}
  {profile : reader.Profile} {d : raw.Document} {root : graph.Instance}

theorem fresh_paths (read : parser.parse t cap profile = .ok d)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (empty : Ownership.containsRows g 0#usize [])
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h))
    (fresh : g.bodies.val.length ≤ root.val) :
    ∀ j, Needed h root j → Since g j := by
  intro j visit
  induction visit with
  | start => exact fresh
  | @next record child written _ edge ih =>
    cases written with
    | body get => exact source_fresh_bodies read index fit empty call _ _ ih get _ edge
    | @row n e es get children =>
      have head : (expression n es e.term).head = .row n := by cases e.term <;> rfl
      rw [head] at ih
      exact source_fresh_nodes read index fit call n e es ih get children _ edge

end RustM4.SourceAdmission.SourceBranches
