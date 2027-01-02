import Proofs.M4.SourceClauseArrivalRecheck

/-! The list created to supply a spread receiver can copy many rows.
It is immediately spent on the call. Its length contributes nothing to a
later visit to a body. The same applies to the temporary singleton rows. -/

namespace RustM4.Configured.SourceClauseArrival.Buffers

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open SourceAdmission.SourceBranches.Expansion.ParserJobs
open SourceOwnedList (fields stored buffers Owned Spare Fresh Rests State Outputs Based encloses
  Ready plain done refused then_known then_skip then_scope then_drop)
open ParserRoom.Meter (width reserve)

variable {u : Nat} {a b c : raw.Tree} {s : parser.Stack} {p : Parser} {hs ks : List raw.Bundle}
  {xs : List Action} {k : raw.Bundle}

structure Elsewhere (k : raw.Bundle) (a b : raw.Tree) : Prop extends SourceOwnedList.Edit a b where
  other : ∀ i, k.val ≠ i → b.bundles.val[i]? = a.bundles.val[i]?

theorem Elsewhere.trans (ab : Elsewhere k a b) (bc : Elsewhere k b c) : Elsewhere k a c :=
  ⟨ab.toEdit.trans bc.toEdit,fun i ne => (bc.other i ne).trans (ab.other i ne)⟩

theorem Elsewhere.refl (k a) : Elsewhere k a a := ⟨.refl _,fun _ _ => rfl⟩

theorem put {n} : Returns (Elsewhere k a) (raw.Tree.put a k n) :=
  fun _ call => ⟨SourceOwnedList.put _ call,(ParserRoom.Blocks.put call).other⟩

private theorem extended (dst src n) :
    ∀ a i, Returns (Elsewhere dst a) (raw.Tree.extend_loop a dst src n i) := by
  apply raw.Tree.extend_loop.fixpoint_induct dst src n
    (motive := fun loop => ∀ a i, Returns (Elsewhere dst a) (loop a i))
  · frame_admissible
  intro loop ih a i
  dsimp only
  split
  · refine then_skip fun o => then_known (Q := Elsewhere dst a) ?_ fun t step => ?_
    · cases o
      · exact done (.refl _ a)
      exact put
    exact then_skip fun j r call => step.trans (ih t j r call)
  exact done (.refl _ a)

theorem extend {dst src} : Returns (Elsewhere dst a) (raw.Tree.extend a dst src) := by
  unfold raw.Tree.extend
  exact then_skip fun _ => extended _ _ _ _ _

theorem Held.release (h : Held u a s (k :: ks) xs) (move : Elsewhere k a b) :
    Held u b s ks xs ∧ Spare b ks xs k := by
  obtain ⟨post,spare⟩ := (h.owned.edit move.toEdit).spend
  refine ⟨⟨h.frames,post,?_⟩,spare⟩
  have keep : stored b = stored a := congrArg List.flatten move.bodies
  have other : reserve b (ids a ks xs) = reserve a (ids a ks xs) := by
    apply ParserRoom.Meter.widths
    intro i hit
    exact move.other i fun eq => (List.nodup_cons.mp (unique h.owned)).1 (by subst i; exact hit)
  unfold bill ids
  rw [keep]
  exact other.le.trans h.spend.1.limit

theorem Held.write {n} (h : Held u a s ks xs) (call : raw.Tree.put a k n = .ok b) :
    Held (u+1) b s ks xs := by
  have edit := SourceOwnedList.put _ call
  refine ⟨h.frames,h.owned.edit edit,?_⟩
  have keep : stored b = stored a := congrArg List.flatten edit.bodies
  unfold bill ids
  rw [keep]
  exact (ParserRoom.Meter.limited (ParserRoom.Blocks.put call) (unique h.owned)).trans
    (Nat.add_le_add_right h.limit _)

private theorem sole {k} (h : Spare a ks xs k) : ∀ j, some k = some j → Spare a ks xs j :=
  fun _ eq => Option.some.inj eq ▸ h

theorem complete_call {supply args opening} (h : Held u p.tree p.stack ks xs)
    (spare : ∀ k, args = some k → Spare p.tree ks xs k) :
    Leaves u ks (expression.Parser.complete_call p supply args opening) := by
  rw [expression.Parser.complete_call.eq_def]
  cases supply with
  | Call =>
    cases args with
    | none => exact SourceOwnedList.refused
    | some k => exact then_skip fun _ => chained h (spare k rfl).ready
  | Member => exact then_skip fun _ => chained h spare
  | SpreadReceiver =>
    refine then_bundle h fun k _ h => then_known put fun b first =>
      then_known (Q := Elsewhere k b) ?_ fun _ ext => ?_
    · cases args
      · exact done (Elsewhere.refl _ _)
      exact extend
    obtain ⟨after,spare⟩ := h.release (first.trans ext)
    exact then_skip fun _ => chained after spare.ready

/-- Arguments either reuse the output of the closed body or wrap the whole
body as one new row. -/
theorem close_body {what i pos} (h : Held u p.tree p.stack ks xs)
    (out : ∀ k, Outputs p.tree i k → Spare p.tree ks xs k) :
    Leaves u ks (expression.Parser.close_body p what i pos) := by
  rw [expression.Parser.close_body.eq_def]
  refine then_drop fun _ _ => then_skip fun _ => then_skip fun _ => then_skip fun _ => ?_
  cases what with
  | Group => exact then_known (group h out) fun ⟨_,_⟩ next => done ⟨_,next⟩
  | Block => exact yield_node h (plain rfl)
  | Arguments =>
    refine then_skip fun _ => ?_
    refine then_spare (s := p.stack) (ks := ks) (xs := xs) ?_ fun _ _ h spare =>
      complete_call h (sole spare)
    split
    · exact then_emit h (plain rfl) fun _ _ h => then_bundle h fun _ _ h =>
        then_known put fun _ step => done (h.release step)
    exact then_scope fun _ body => done ⟨h,out _ body⟩
  | Trailing =>
    exact then_emit h (plain rfl) fun _ _ h => then_bundle h fun _ _ h => then_known put
      fun _ step => complete_call (h.release step).1 (sole (h.release step).2)

theorem retired {n pos} : Stays u (expression.Parser.retired p n pos) p.tree p.stack := by
  intro hs xs h
  unfold expression.Parser.retired
  exact then_skip fun _ => then_skip fun _ => then_skip fun _ => then_skip fun _ =>
    then_bundle h fun _ _ h => then_known put fun _ step => then_skip fun _ =>
      chained (h.release step).1 (h.release step).2.ready

run_cmd do
  Lean.Elab.Command.liftCoreM do
    checkRule 64 (Lean.mkPrivateNameCore `Proofs.M4.SourceOwnedListExpressions
      `RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedList.postfix_step)

end RustM4.Configured.SourceClauseArrival.Buffers
