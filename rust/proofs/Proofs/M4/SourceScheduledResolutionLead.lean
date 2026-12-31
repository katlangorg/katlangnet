import Proofs.M4.SourceScheduledResolutionParts
import Proofs.M4.SourceScheduledSettlementInputs

/-! Ordering the inputs of a body looks at the callee of a call and at the
stored fallback of a dot. Every such answer is a stored expression again. -/

namespace RustM4.Configured.SourceScheduledResolution

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open katlang_kernel.«structure»

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {d : Nat} {n : graph.Node}

theorem pair_runs {α β γ : Type} {next : α → β → Result γ} {x : α × β} {P : WP.Post γ}
    (h : ∀ a b, WP.spec (next a b) P) : WP.spec (uncurry next x) P := by
  cases x
  exact h _ _

theorem truly {α : Type} {m : Result α} {P : WP.Post α} (h : WP.spec m P) :
    m ⦃ _x => True ⦄ := by
  obtain ⟨_,run,_⟩ := finishes h
  exact returns run trivial

/-- A total result and a fact about every returned value. -/
theorem both {α : Type} {m : Result α} {P Q : α → Prop} (h : WP.spec m P)
    (k : ∀ x, m = .ok x → Q x) : WP.spec m (fun x => P x ∧ Q x) := by
  obtain ⟨x,run,ok⟩ := finishes h
  exact returns run ⟨ok,k x run⟩

/-- Settle a choice between constants. -/
scoped macro "choices" : tactic => `(tactic| repeat' first
  | with_reducible exact returns rfl trivial
  | with_reducible refine via (fun _ => True) ?_ (fun _ _ => ?_)
  | with_reducible refine pair_runs fun _ _ => ?_
  | dsimp only
  | split)

theorem intrinsic_runs (f : «structure».Facts) (word : graph.Name) :
    «structure».Facts.intrinsic f word ⦃ _o => True ⦄ := by
  unfold «structure».Facts.intrinsic
  choices

/-- Skipping marks stays among the stored expressions. -/
theorem plain_whole (h : Whole g n) : plain g n ⦃ m => Whole g m ⦄ := by
  unfold plain
  induction h with
  | @intro n e es read parts written below ih =>
    have whole : Whole g n := .intro read parts written below
    rw [plain_loop.eq_def,(Admit.expr_iff ..).mpr read,bind_ok]
    cases term : e.term
    case Grace m a b =>
      have known := parts
      rw [term] at known
      cases Option.some.inj known
      exact ih _ List.mem_cons_self
    all_goals exact returns rfl whole

theorem callee_runs (q : Ground g s d) (h : Held g f) (w : Whole g n) :
    order.Facts.callee_structure f g n ⦃ v => Spaced g v ⦄ := by
  unfold order.Facts.callee_structure
  refine via _ (expr_runs w.written) (fun e _ => ?_)
  refine via (fun _ : Bool => True) (by choices) (fun b _ => ?_)
  cases b
  · refine via _ (reference_runs h w.written) (fun r refs => ?_)
    exact returns rfl refs.2.receiver
  · refine via _ (reference_runs h w.written) (fun r refs => ?_)
    have known := refs.2.route
    cases eq : r.route <;> rw [eq] at known <;> try exact returns rfl trivial
    dsimp only
    refine via _ (property_runs q known) (fun p body => ?_)
    refine via _ (summary_runs h body) (fun x sums => ?_)
    exact returns rfl sums.2.surface

theorem invoked_runs (h : Held g f) (w : Whole g n) :
    order.Facts.invoked f g n ⦃ o => ∀ m, o = some m → Whole g m ⦄ := by
  unfold order.Facts.invoked
  refine via _ (plain_whole w) (fun m whole => ?_)
  refine via _ (expr_runs whole.written) (fun e ok => ?_)
  obtain ⟨read,_⟩ := ok
  cases term : e.term
  case Call c r =>
    dsimp only
    refine via _ (plain_whole (whole.function read term)) (fun k call => ?_)
    refine via _ (expr_runs call.written) (fun e1 _ => ?_)
    refine via (fun _ : Bool => True) (by choices) (fun b _ => ?_)
    split
    · refine returns rfl fun x hit => ?_
      cases hit
      exact call
    · exact returns rfl (by simp)
  case Dot m k x o c =>
    dsimp only
    refine via _ (reference_runs h whole.written) (fun r _ => ?_)
    cases r.route <;> try exact returns rfl (by simp)
    · dsimp only
      split
      · refine returns rfl fun x hit => ?_
        cases hit
        exact whole
      · exact returns rfl (by simp)
    · dsimp only
      split
      · exact returns rfl (by simp)
      · refine via _ (plain_whole (whole.receiver read term).2) (fun k call => ?_)
        refine returns rfl fun x hit => ?_
        cases hit
        exact call
  all_goals exact returns rfl (by simp)

theorem structure_runs (q : Ground g s d) (h : Held g f) (w : Whole g n) :
    order.Facts.call_structure f g n ⦃ v => Spaced g v ⦄ := by
  unfold order.Facts.call_structure
  refine via _ (invoked_runs h w) (fun o ok => ?_)
  cases o with
  | none => exact returns rfl trivial
  | some m => exact callee_runs q h (ok m rfl)

theorem unsure_runs (q : Ground g s d) (h : Held g f) (w : Whole g n) :
    order.Facts.unsure f g s n ⦃ _b => True ⦄ := by
  unfold order.Facts.unsure
  refine via _ (expr_runs w.written) (fun e ok => ?_)
  obtain ⟨read,_⟩ := ok
  cases term : e.term
  case Dot m k x o c =>
    dsimp only
    refine via _ (intrinsic_runs f k) (fun known _ => ?_)
    split
    · exact returns rfl trivial
    refine via _ (truly (site_reads s n)) (fun site _ => ?_)
    refine via (fun _ : Bool => True) (by choices) (fun b _ => ?_)
    split
    · refine via _ (plain_whole (w.receiver read term).1) (fun call ok => ?_)
      have shape := truly (structure_runs q h ok)
      have first := truly (reference_runs h w.written)
      have second := truly (reference_runs h ok.written)
      refine via _ (truly (expr_runs ok.written)) (fun e1 _ => ?_)
      repeat' first
        | with_reducible exact returns rfl trivial
        | with_reducible exact shape
        | with_reducible exact first
        | with_reducible exact second
        | with_reducible refine via (fun _ => True) ?_ (fun _ _ => ?_)
        | split
    · exact returns rfl trivial
  all_goals exact returns rfl trivial

end RustM4.Configured.SourceScheduledResolution
