import Proofs.M4.RankOrder
import Proofs.M4.Settle
import Proofs.M4.QueueCharges

namespace RustM4.Access.Root

open Aeneas.Std katlang_kernel Ownership

theorem initialized {g : graph.Graph} {s : scope.Scopes} {m : budget.Meter} {f : Flow}
    (created : exposure.Flow.new g s m = .ok f)
    (forest : Forest (physical g s)) :
    f.row_slots.val = [] ∧ Filed f [] ∧ f.levels.links.val.length = g.bodies.val.length ∧
      Planned g.bodies.val.length f ∧ ∃ paths, Tree f.levels paths := by
  obtain ⟨_,order⟩ := ranking created forest
  obtain ⟨_,paths,init,_,_,length,tree,plan,unused⟩ :=
    setup (layout_created created) order m (capacity created)
  cases Result.ok_injective (init.symm.trans created)
  have book := Collecting.initial plan length tree unused
  exact ⟨unused.rows,book.filed,length,plan,paths,tree⟩

/-- If the final meter is clear, the meter could not have stopped
before propagation. The empty queue takes no step. A nonempty one
checks the clock before the first transfer. -/
theorem clear_before_solve {x y : Flow} (done : exposure.settle.Flow.solve x = .ok y)
    (clear : y.clock.failure = none) : x.clock.failure = none := by
  by_contra stopped
  unfold exposure.settle.Flow.solve at done
  obtain ⟨p,loop,done⟩ := returned done
  rw [exposure.settle.Flow.solve_loop] at loop
  obtain ⟨⟨o,w⟩,_,loop⟩ := returned loop
  rcases o with _|⟨slot,need⟩
  · cases Result.ok_injective loop
    cases Result.ok_injective done
    exact stopped clear
  · obtain ⟨⟨b,t⟩,charged,loop⟩ := returned loop
    obtain ⟨rfl,same⟩ := ceases stopped charged
    cases Result.ok_injective loop
    cases Result.ok_injective done
    exact stopped (same.symm.trans clear)

end RustM4.Access.Root
