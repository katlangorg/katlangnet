import Proofs.M4.SearchOffers

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure»

variable {f : Facts} {s : scope.Scopes} {n : graph.Name}
variable {receiver : Namespace} {r : Route}

theorem alternative (f : Facts) (n : graph.Name) (gap : Miss) :
    queries.Facts.miss_route f n gap = .ok (fallback f.prelude n gap) := by
  simp only [queries.Facts.miss_route,Facts.intrinsic,fallback]
  split_ifs <;> simp

theorem Dotted.run (index : Aligned s.properties) (branches : Aligned f.branch_names)
    (step : Dotted f s n receiver r) : queries.Facts.dot f s receiver n = .ok r := by
  cases step with
  | hold | stop => rfl
  | live | value => exact alternative f n _
  | declared hit => simp [queries.Facts.dot,property index hit]
  | @branch i no present =>
    obtain ⟨_,read,known⟩ := indexed branches i n
    rw [(known ()).mpr present] at read
    simp [queries.Facts.dot,miss index no,Facts.branch_member,read]
  | missing no absent =>
    simp [queries.Facts.dot,miss index no,Facts.branch_member,searchable branches _ _ _ absent]
    exact alternative f n _

theorem Dotted.total (index : Aligned s.properties) (branches : Aligned f.branch_names)
    (n : graph.Name) (receiver : Namespace) : ∃ r, Dotted f s n receiver r := by
  cases receiver with
  | Pending => exact ⟨_,.hold⟩
  | Failure => exact ⟨_,.stop⟩
  | Runtime x => exact ⟨_,.live x⟩
  | Value => exact ⟨_,.value⟩
  | Known id =>
    obtain ⟨o,_,known⟩ := indexed index id n
    cases o with
    | some m => exact ⟨_,.declared ((known m).mp rfl)⟩
    | none =>
      obtain ⟨o,_,absent⟩ := indexed branches id n
      cases o with
      | none => exact ⟨_,.missing known absent⟩
      | some x => exact ⟨_,.branch known ((absent ()).mp rfl)⟩

theorem dot (index : Aligned s.properties) (branches : Aligned f.branch_names)
    (n : graph.Name) (receiver : Namespace) (r : Route) :
    queries.Facts.dot f s receiver n = .ok r ↔ Dotted f s n receiver r := by
  obtain ⟨_,plan⟩ := Dotted.total index branches n receiver
  constructor
  · intro test
    rw [plan.run index branches] at test
    cases Result.ok_injective test
    exact plan
  exact Dotted.run index branches

end RustM4.Lookup
