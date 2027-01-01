import Proofs.M4.SourceFinalSurveyRuns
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

private def Published (g : graph.Graph) (c d : signature.Selection) : Prop :=
  d = {c with answers := d.answers} ∧
  (Walks g c.answers → Walks g d.answers)

private theorem published_loop (g) : ∀ it c, Returns (Published g c)
    (signature.replay.Replay.publish_loop it g c) := by
  apply signature.replay.Replay.publish_loop.fixpoint_induct g
    (motive := fun loop => ∀ it c, Returns (Published g c) (loop it c))
  · frame_admissible
  · intro loop ih it c out run
    obtain ⟨⟨o,it1⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact ⟨rfl,id⟩
    | some item =>
      obtain ⟨⟨v,back⟩,one,run⟩ := returned run
      obtain ⟨⟨o,fill⟩,two,run⟩ := returned run
      have slot : c.answers.val[item.1.val]? = o ∧
          ∀ x, (back (fill x)).val = c.answers.val.set_opt item.1.val x := by
        cases Result.ok_injective one
        cases Result.ok_injective ((RustM3.update c.answers item.1).symm.trans two)
        exact ⟨rfl,fun x => Slice.set_opt_val_eq _ _ x⟩
      have next : ∀ x, loop it1 {c with answers := back (fill x)} = .ok out →
          (∀ a, x = some (some a) → Walks g c.answers → ∃ ps, Roles.Group g a.patterns ps) →
          Published g c out := by
        intro x call valid
        obtain ⟨eq,walks⟩ := ih _ _ _ call
        refine ⟨eq,fun old => walks ?_⟩
        intro a hit
        change some a ∈ (back (fill x)).val at hit
        rw [slot.2] at hit
        cases x with
        | none => rw [SourceLocating.unset] at hit; exact old a hit
        | some z =>
          have changeAt := RustM3.write_val c.answers item.1 z
          change (c.answers.slice.set_opt item.1 (some z)).val = _ at changeAt
          rw [Slice.set_opt_val_eq] at changeAt
          rw [← show c.answers.slice.val = c.answers.val from rfl,changeAt] at hit
          rcases List.mem_or_eq_of_mem_set hit with mem | rfl
          · exact old a mem
          · exact valid a rfl old
      have keep : ∀ a, o = some (some a) → Walks g c.answers → ∃ ps, Roles.Group g a.patterns ps :=
        fun a here old => old a (List.mem_of_getElem? (slot.1.trans here))
      rcases o with _|(_|answer)
      · exact next _ run keep
      · exact next _ run keep
      · obtain ⟨b,compare,run⟩ := returned run
        obtain ⟨_,check,run⟩ := returned run
        cases b with
        | false => simp [massert] at check
        | true =>
          simp only [massert,ite_true,bind_ok] at run
          split at run
          · apply next _ run
            intro a eq old
            cases eq
            obtain ⟨_,walk⟩ := keep _ rfl old
            obtain ⟨ys,path,_⟩ := same_group walk compare
            exact ⟨ys,path⟩
          exact next _ run keep

private theorem published {r} (call : signature.replay.Replay.publish r g c = .ok d) :
    Published g c d := by
  unfold signature.replay.Replay.publish at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact published_loop _ _ _ _ call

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
  · obtain ⟨_,write,call⟩ := returned call
    obtain ⟨frame,walks⟩ := published write
    cases Result.ok_injective call
    exact ⟨by rw [frame],walks⟩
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
