import Proofs.M4.SourceReasonClock
import Proofs.M4.FirstNotices

/-! A closed body can have more occurrences to visit after its evidence
meter stops. A later use must preserve the first failure and cannot
reserve a name or issue an undeclared-name report. -/

namespace RustM4.Configured.EvidenceClock

open Aeneas.Std katlang_kernel «structure» gain FirstUse

variable {g : graph.Graph} {s : scope.Scopes} {f : Facts} {m : overlay.Map}
  {x y : Gains} {site : graph.Instance} {word : graph.Name}
  {answer : Bool} {edge : Option graph.Node} {stop : budget.Stop}

private theorem unchanged {p q : Bool} (h : (Result.ok (p,x)) = .ok (q,y))
    (off : x.uses.meter.failure = some stop) : y.uses.meter.failure = some stop := by
  rw [← (Prod.mk.inj (Result.ok_injective h)).2]
  exact off

/-- Only the marker check can update the evidence in a dot fallback.
Even that check preserves the earlier stop. -/
theorem source_miss_off
    (call : x.certain_miss g s f site edge = .ok (answer,y))
    (off : x.uses.meter.failure = some stop) : y.uses.meter.failure = some stop := by
  unfold Gains.certain_miss at call
  cases edge
  · exact unchanged call off
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · exact unchanged call off
  iterate 2 obtain ⟨_,_,call⟩ := returned call
  split at call <;> try exact unchanged call off
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  split at call
  · iterate 3 obtain ⟨_,_,call⟩ := returned call
    split at call
    · obtain ⟨_,_,call⟩ := returned call
      split at call
      · exact unchanged call off
      · exact source_marker_off call off
    · iterate 2 obtain ⟨_,_,call⟩ := returned call
      exact unchanged call off
  · exact unchanged call off

theorem source_gate_off
    (gate : Gate g s f m site word edge x answer y)
    (off : x.uses.meter.failure = some stop) :
    answer = false ∧ y.uses.meter.failure = some stop := by
  cases gate with
  | inactive => exact ⟨rfl,off⟩
  | provisional _ miss => exact ⟨rfl,source_miss_off miss off⟩
  | lookup _ miss call =>
    have kept := source_miss_off miss off
    rw [FixedMiss.stopped _ (by rw [kept]; simp)] at call
    cases Result.ok_injective call
    exact ⟨rfl,kept⟩

theorem source_gate_complete (gate : Gate g s f m site word edge x true y) :
    x.uses.meter.failure = none ∧ y.uses.meter.failure = none := by
  have clear : x.uses.meter.failure = none := by
    cases off : x.uses.meter.failure with
    | none => rfl
    | some _ => cases (source_gate_off gate off).1
  cases gate with
  | lookup _ _ hit => exact ⟨clear,(source_evidence_settled hit).2⟩

/-- No remaining occurrence may extend the ordered report trace. This
covers stale positive evidence, repeated names and dot fallbacks. -/
theorem source_order_off {ns seen xs}
    (order : Order g s f m site ns x seen xs y)
    (off : x.uses.meter.failure = some stop) :
    xs = [] ∧ y.uses.meter.failure = some stop := by
  induction order with
  | done => exact ⟨rfl,off⟩
  | skip _ _ ih => exact ih off
  | repeated _ _ _ ih => exact ih off
  | wait _ _ gate _ ih => exact ih (source_gate_off gate off).2
  | first _ _ gate _ _ => cases (source_gate_off gate off).1

/-- The production closed-body pass returns the original sink when
entered after exhaustion. No hypothesis about remaining capacity or
the number of detected occurrences is needed. -/
theorem source_closed_off {prior after : reports.Reports}
    (call : reports.detection.closed g s f m site prior x = .ok (after,y))
    (off : x.uses.meter.failure = some stop) :
    after = prior ∧ y.uses.meter.failure = some stop := by
  obtain ⟨_,_,_,order,_,run⟩ := history call
  obtain ⟨rfl,kept⟩ := source_order_off order off
  rw [replay] at run
  exact ⟨(Prod.mk.inj (Result.ok_injective run)).1.symm,kept⟩

end RustM4.Configured.EvidenceClock
