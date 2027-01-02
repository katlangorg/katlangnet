import Proofs.M4.SourceFinalSurveyRuns
import Proofs.M4.SourceFinalPlansReplay
import Proofs.M4.SourceFinalSurveyShape
import Proofs.M4.SourceFinalSurveyGrowth
import Proofs.M4.SourceFinalSurveyClosing
import Proofs.M4.SourceFinalPlansFinished

/-! Isolate the production replay and bundle writer. The replay can replace
existing answers, but cannot renumber equations. Closing, sealing and
marking use the same checked transition on both paths through replay. -/

namespace RustM4.Configured.SourceFinalSurvey

open Aeneas.Std katlang_kernel RustM2
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root
open SourceChoosing (Adds)

variable {a b : Analysis} {g h : graph.Graph} {s : scope.Scopes} {t : overlay.Map}
  {c d : signature.Selection} {m u : budget.Meter}

private theorem classified (absent : signature.Answer) : ∀ it y vs ws flag,
    Returns (fun p => p.1 = y) (signature.replay.resolve_loop0 it y vs ws flag absent) := by
  apply signature.replay.resolve_loop0.fixpoint_induct absent
    (motive := fun loop => ∀ it y vs ws flag, Returns (fun p => p.1 = y) (loop it y vs ws flag))
  · frame_admissible
  · intro loop ih it y vs ws flag v run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some item =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨z,_⟩,phase,run⟩ := returned run
      have same : y = z := by
        split at phase
        · obtain ⟨_,_,phase⟩ := returned phase
          exact (Prod.mk.inj (Result.ok_injective phase)).1
        exact (Prod.mk.inj (Result.ok_injective phase)).1
      subst z
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact ih _ _ _ _ _ v run

/-- Every saved answer supplies a finite walk for the closed-list gate. -/
private def Walks (g : graph.Graph) (xs : alloc.vec.Vec (Option signature.Answer)) : Prop :=
  ∀ a, some a ∈ xs.val → ∃ ps, Roles.Group g a.patterns ps

private theorem walks_of {r} (call : signature.replay.Replay.publish r g c m = .ok (d,u))
    (old : Walks g c.answers) : Walks g d.answers := by
  let P := fun o : Option signature.Answer => ∀ a, o = some a → ∃ xs, Roles.Group g a.patterns xs
  have keep : ∀ o ∈ c.answers.val, P o := by
    rintro _ mem a rfl
    exact old a mem
  have step : ∀ a b, P (some a) → signature.shapes.same g a b = .ok true → P (some b) := by
    rintro a b prior same _ rfl
    obtain ⟨_,walk⟩ := prior a rfl
    obtain ⟨xs,found,_⟩ := same_group walk same
    exact ⟨xs,found⟩
  exact fun a hit => (SourceFinalPlans.publication call).1.preserve P keep step _ hit a rfl

private structure Remains (h : graph.Graph) (c d : signature.Selection) : Prop where
  system : d.system = c.system
  walks : Walks h c.answers → Walks h d.answers

private theorem replay_fields {lifted}
    (call : signature.replay.resolve g s t c m = .ok (lifted,h,d,u)) :
    Remains h c d := by
  unfold signature.replay.resolve at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨y,_,_,_⟩,first,call⟩ := returned call
  have same : y = c.system := classified _ _ _ _ _ _ _ first
  subst y
  simp only [uncurry_apply_pair] at call
  split at call
  swap
  · cases Result.ok_injective call
    exact ⟨rfl,id⟩
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  split at call
  · obtain ⟨⟨_,_⟩,write,call⟩ := returned call
    have frame := (SourceFinalPlans.publication write).1.frame
    cases Result.ok_injective call
    exact ⟨congrArg signature.Selection.system frame,walks_of write⟩
  cases Result.ok_injective call
  exact ⟨rfl,id⟩

open SourceSealing

private theorem Remains.heads (same : Remains h c d) (keep : Adds g h) (base : Heads c g) :
    Heads d h := by
  have before := base.after (extended keep).stable keep.patterns
  refine ⟨?_,?_,?_,?_,same.walks before.answers⟩
  · rw [same.system]; exact before.signatures
  · rw [same.system]; exact before.equations
  · rw [same.system]; exact before.external
  · rw [same.system]; exact before.own

/-- Only the graph extension is needed to transfer query bounds across a
lift. The comparison itself checks the walks of newly published answers. -/
theorem Run.replayed_heads (x : Run b) {lifted}
    (call : signature.replay.resolve x.ready b.scopes x.map x.choice x.clock = .ok (lifted,h,c,m)) : Heads c h := by
  exact (replay_fields call).heads (resolved_adds call) x.selected.2

private theorem phases (x : Run b) :
    ∃ lifted c m d u,
      signature.replay.resolve x.ready b.scopes x.map x.choice x.clock = .ok (lifted,x.picked,c,m) ∧
      sealing c x.picked b.scopes b.facts x.map m = .ok (d,u) ∧
      b.selection = {d with bundles := b.selection.bundles, finished := true} := by
  have call := x.prepare
  unfold signature.prepare_rewrite at call
  obtain ⟨⟨lifted,h,c1,m1⟩,one,call⟩ := returned call
  obtain ⟨⟨c2,m2⟩,two,call⟩ := returned call
  obtain ⟨⟨c3,m3⟩,three,call⟩ := returned call
  obtain ⟨⟨c4,m4⟩,four,call⟩ := returned call
  have close : sealing c1 h b.scopes b.facts x.map m1 = .ok (c4,m4) := by
    unfold sealing
    simp only [two,bind_ok,uncurry_apply_pair,three,four]
  have rest : h = x.picked ∧ x.finished = {c4 with bundles := x.finished.bundles} := by
    simp only [uncurry_apply_pair] at call
    split at call
    · split at call
      · obtain ⟨⟨_,_⟩,arrange,call⟩ := returned call
        cases Result.ok_injective call
        exact ⟨rfl,SourceFinalPlans.arrange_same arrange⟩
      cases Result.ok_injective call
      exact ⟨rfl,rfl⟩
    cases Result.ok_injective call
    exact ⟨rfl,rfl⟩
  obtain ⟨rfl,frame⟩ := rest
  refine ⟨_,_,_,_,_,one,close,?_⟩
  rw [x.result,frame]

/-- The selected prefix survives preparation, and the final selection can
be queried on the prepared graph even when replay has lifted a list. -/
theorem Run.tables (x : Run b) :
    Adds x.detected x.picked ∧ Heads b.selection x.picked := by
  obtain ⟨_,_,_,_,_,resolve,close,finish⟩ := phases x
  have known := sealing_heads close (x.replayed_heads resolve)
  refine ⟨x.selected.1.trans (resolved_adds resolve),?_⟩
  rw [finish]
  exact ⟨known.signatures,known.equations,known.external,known.own,known.answers⟩

end RustM4.Configured.SourceFinalSurvey
