import Proofs.M4.SourceReplayingOperation
import Proofs.M4.SourceRootingPlaces
import Proofs.M4.SourceRootingDirectory
import Proofs.M4.SourceRootingMembers
import Proofs.M4.SourceRootingProviders
import Proofs.M4.SourceRootingRoots
import Proofs.M4.SourceRootingOrigins
import Proofs.M4.SourceRootingChanges
import Proofs.M4.SourceRootingCopies
import Proofs.M4.SourceRootingSeal

/-! The groups of a replay can be sealed. The first operation of a selection starts with a new directory and
without cycles. A later operation keeps the recorded cycles and takes a new directory. -/

namespace RustM4.Configured.SourceRooting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing SourceReplaying

variable {g : graph.Graph} {ns : List Nat} {m : budget.Meter} {v : alloc.vec.Vec signature.origins.Cycle} {E : Nat}

/-- **A new directory serves the cycles of earlier operations.** Their roots are stored parameters, and their number
leaves room for the work that is left. -/
theorem source_directory_starts (roots : Recorded ns v) (room : v.val.length + (m.max_work.val - m.work.val) ≤ E) :
    signature.origins.Directory.new ⦃ i => Rooted E ns g m i v ⦄ := by
  unfold signature.origins.Directory.new
  refine WP.spec_bind (Pool.fresh (· < g.patterns.val.length) (List.range g.patterns.val.length) fun _ => List.mem_range.mpr) ?_
  intro a pool
  obtain ⟨b,run,table,blank,bare⟩ := Ownership.empty signature.origins.Address
  rw [run,bind_ok]
  rw [List.length_range] at pool
  exact returns rfl ⟨⟨⟨_,pool⟩,table,by simp [blank],fun x n y hit => nomatch (bare x n y).mpr hit⟩,roots,by omega,fun _ => room⟩

/-- **The recursive groups of a replay are sealed.** -/
theorem source_grouping : Grouping := by
  intro g s f t R y L M N H P E B ns _ _ fit scale _
  refine ⟨Rooted E ns,fun cs => source_groups_sealed fit scale scale.table,fun m v bare work => ?_⟩
  exact source_directory_starts (by simp [Recorded,bare]) (by rw [bare,List.length_nil]; omega)

end RustM4.Configured.SourceRooting
