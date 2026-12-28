import Proofs.M4.RootEdges
import Proofs.M4.RootOrder
import Proofs.M4.RootNew
import Proofs.M4.RootInitial
import Proofs.M4.RootRest

/-! The collector assigns a port to each occurrence of a root row.
Settling the work queue changes need sets but keeps these ports and
their order, even when two rows use the same expression. -/

namespace RustM4.Access.Root

open Aeneas.Std katlang_kernel

private theorem propagate_rows (root : graph.Instance) (k : Slot) (n : exposure.Need) :
    ∀ (x : Flow) i, Returns (fun y : Flow => y.row_slots = x.row_slots)
      (exposure.settle.Flow.propagate_loop x k n i) := by
  apply exposure.settle.Flow.propagate_loop.fixpoint_induct k n
    (motive := fun loop => ∀ (x : Flow) i, Returns (fun y : Flow => y.row_slots = x.row_slots)
      (loop x i))
  · frame_admissible
  · intro loop ih x i y run
    dsimp only at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some j =>
      obtain ⟨⟨paid,m⟩,_,run⟩ := returned run
      cases paid with
      | false => cases Result.ok_injective run; rfl
      | true =>
        obtain ⟨u,put,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        exact (ih u _ y run).trans (included root _ j n put).1.2.1

private theorem settled_rows (root : graph.Instance) :
    ∀ x : Flow, Returns (fun a => a.2.2.2.1 = x.row_slots)
      (exposure.settle.Flow.solve_loop x) := by
  apply exposure.settle.Flow.solve_loop.fixpoint_induct
    (motive := fun loop => ∀ x : Flow, Returns (fun a => a.2.2.2.1 = x.row_slots) (loop x))
  · frame_admissible
  · intro loop ih x out run
    dsimp only at run
    obtain ⟨⟨o,w⟩,_,run⟩ := returned run
    rcases o with _|⟨slot,need⟩
    · cases Result.ok_injective run; rfl
    obtain ⟨⟨paid,m⟩,_,run⟩ := returned run
    cases paid with
    | false => cases Result.ok_injective run; rfl
    | true =>
      obtain ⟨y,step,run⟩ := returned run
      unfold exposure.settle.Flow.propagate at step
      have kept := propagate_rows root slot need _ _ y step
      exact (ih y out run).trans kept

private theorem retention (root : graph.Instance) {x y : Flow}
    (run : exposure.settle.Flow.solve x = .ok y) : y.row_slots = x.row_slots := by
  unfold exposure.settle.Flow.solve at run
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_⟩,step,run⟩ := returned run
  cases Result.ok_injective run
  exact settled_rows root x _ step

theorem row_positions {g : graph.Graph} {s : scope.Scopes} {facts : «structure».Facts}
    {map : overlay.Map} {id : graph.Instance} {a : graph.Algorithm}
    {m : budget.Meter} {new start final : Flow}
    (entry : Ownership.Starts s id)
    (created : exposure.Flow.new g s m = .ok new)
    (collect : exposure.collect.Flow.collect new g s facts map (some id) = .ok start)
    (settled : exposure.settle.Flow.solve start = .ok final)
    (clear : final.clock.failure = none)
    (stored : g.bodies.val[id.val]? = some a) (inferred : a.kind = .Inferred) :
    ∃ v, g.rows.val[a.output.val]? = some v ∧
      List.Forall₂ (Scans g s facts map id) v.val final.row_slots.val ∧ final.row_slots.val.Nodup := by
  obtain ⟨_,init,_,_,_,_,clean⟩ := setup_slots (layout_created created) m (capacity created)
  cases Result.ok_injective (init.symm.trans created)
  obtain ⟨_,survey⟩ := collected (traverse id g s facts map entry.head entry.level) clean.rows
    (clear_before_solve settled clear) stored inferred collect
  obtain ⟨v,get,actual⟩ := survey.called
  rw [retention id settled]
  exact ⟨v,get,actual,survey.unique⟩

end RustM4.Access.Root
