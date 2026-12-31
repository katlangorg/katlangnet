import Proofs.M4.SourceScheduledRewritingState
import Proofs.M4.SourceScheduledRewritingGrow
import Proofs.M4.SourceScheduledRewritingChildren
import Proofs.M4.SourceScheduledRewritingDetect
import Proofs.M4.SourceScheduledRewritingLevels
import Proofs.M4.SourceScheduledRewritingHoused
import Proofs.M4.SourceScheduledRewritingVolume
import Proofs.M4.SourceScheduledRewritingTraced
import Proofs.M4.SourceScheduledRewritingUnnamed
import Proofs.M4.SourceScheduledRewritingRounds
import Proofs.M4.SourceScheduledRewritingEnded
import Proofs.M4.SourceScheduledRewritingDetection
import Proofs.M4.SourceScheduledRewritingBuild
import Proofs.M4.SourceScheduledRewritingTables
import Proofs.M4.SourceScheduledRewritingWalks
import Proofs.M4.SourceScheduledRewritingForward
import Proofs.M4.SourceScheduledRewritingCalls
import Proofs.M4.SourceScheduledRewritingOccur
import Proofs.M4.SourceScheduledRewritingBodies
import Proofs.M4.SourceScheduledRewritingCarry
import Proofs.M4.SourceScheduledRewritingAlias
import Proofs.M4.SourceScheduledRewritingPrepared
import Proofs.M4.SourceScheduledRewritingFalling
import Proofs.M4.SourceScheduledRewritingRewritten

/-! Detection and rewriting inside the resolution of an admitted program.

A detection adds at most two expressions for each recorded one. A rewrite
starts from that program and from a finished selection. On 64 bit its new
expressions, rows, chains and stored names stay far below the address space,
so both passes return for every meter. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel SourceAdmission.SourceBranches SourceScheduledRewriting
open SourceScheduledResolution (NarrowRoom FallbackRoom)

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
  {k : «structure».solve.Layers} {m n z : budget.Meter} {g h p : graph.Graph} {t u : overlay.Map}
  {c : signature.Selection} {r : rewrite.Rewrites}

/-- The detection returns after every clean settlement. -/
theorem source_scheduled_detection (narrow : NarrowRoom) (few : FallbackRoom) :
    Schedule.Detection := detection_of narrow few

/-- What the detection leaves behind. -/
theorem source_detected_state (narrow : NarrowRoom) (few : FallbackRoom)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) : Detected a s g t :=
  detected_of narrow few state clean

/-- The rewrite of the bodies that a selection orders, for every meter. The
recovery of a stopped selection makes the same call once more. -/
theorem source_prepared_rewrite (wide : Usize.max ≠ 4294967295)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) (more : Extended g h)
    (choice : Elected h c) (listed : ∀ i ∈ c.system.order.val, i ∈ s.order.val) (n : budget.Meter)
    (e : rewrite.Rewrites) (new : rewrite.Rewrites.empty = .ok e) :
    ∃ p u z r, rewrite.prepared h t s f c n e = .ok (p,u,z,r) ∧ Applied h t r p u :=
  prepared_of wide state clean more choice listed n e new

/-- The rewrite returns after every selection. -/
theorem source_scheduled_rewriting (wide : Usize.max ≠ 4294967295) (elect : Elections) :
    Schedule.Rewriting := rewriting_of wide elect

/-- What the rewrite leaves behind. -/
theorem source_rewritten_state (wide : Usize.max ≠ 4294967295) (elect : Elections)
    (state : Schedule.Rewrote l a s f k m g t h c n r p u z) (clean : m.failure = none) :
    Applied h t r p u := rewritten_of wide elect state clean

end RustM4.Configured
