import Proofs.M4.SourceScheduledSettlementReads

/-! Whether a read takes part in the vote for its name. The guard of a
fallback reference is a stored expression, so both references are read and
the rest is a choice between constants. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership

variable {g : graph.Graph} {f : «structure».Facts}

private theorem pair_runs {α β γ : Type} {next : α → β → Result γ} {x : α × β} {P : WP.Post γ}
    (h : ∀ a b, WP.spec (next a b) P) : WP.spec (uncurry next x) P := by
  cases x
  exact h _ _

private theorem truly {α : Type} {m : Result α} {P : WP.Post α} (h : WP.spec m P) :
    m ⦃ _x => True ⦄ := by
  obtain ⟨_,run,_⟩ := finishes h
  exact returns run trivial

private theorem names_known (f : «structure».Facts) (word : graph.Name) :
    «structure».Facts.intrinsic f word ⦃ _o => True ⦄ := by
  unfold «structure».Facts.intrinsic
  dsimp only
  repeat' first
    | with_reducible exact returns rfl trivial
    | split

/-- Whether one read takes part in its vote. The guard is read only when
there is one, and every other step is a choice between constants. -/
theorem participates_runs (h : Held g f) {i : graph.Instance} {n : graph.Node}
    (at_ : Written g n) {o : Option graph.Node} (guard : ∀ m, o = some m → Written g m) :
    «structure».inputs.participates f g i n o ⦃ _v => True ⦄ := by
  unfold «structure».inputs.participates
  refine via _ (reference_runs h at_) (fun r _ => ?_)
  repeat' first
    | with_reducible exact returns rfl trivial
    | with_reducible exact truly (expr_runs (guard _ rfl))
    | with_reducible exact truly (reference_runs h (guard _ rfl))
    | with_reducible refine via (fun _ => True) ?_ (fun _ _ => ?_)
    | with_reducible refine pair_runs fun _ _ => ?_
    | exact truly (names_known f _)
    | dsimp only
    | split

end RustM4.Configured.SourceScheduledSettlement
