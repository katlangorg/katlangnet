import Proofs.M4.PortTargets

namespace RustM4.Access.Ports

open Aeneas.Std katlang_kernel Root

variable {g : graph.Graph} {x : Flow} {site : graph.Instance}
  (s : scope.Scopes) (facts : «structure».Facts) (map : overlay.Map)

private theorem consult {n : graph.Node} {tail : Flow → Result Flow}
    (after : ∀ a, Checks g site a (tail a)) :
    Checks g site x (do
      let p ← exposure.Flow.place x site
      let a ← exposure.paths.Flow.trail x g s facts map site p.consult n .Open
      tail a) := by
  intro z call safe valid
  obtain ⟨p,read,call⟩ := returned call
  obtain ⟨a,step,call⟩ := returned call
  have move := Ports.trail g s facts map x site p.consult n .Open a step safe (place safe read).1
  exact move.thenDo (after a z call move.safe (move.keep valid))

set_option maxHeartbeats 1300000 in
theorem providers (atSite : site.val < g.bodies.val.length) :
    ∀ it x, Checks g site x (exposure.paths.Flow.opens_loop0 it x g s facts map site) := by
  apply exposure.paths.Flow.opens_loop0.fixpoint_induct g s facts map site
    (motive := fun loop => ∀ it x, Checks g site x (loop it x))
  · frame_admissible
  · intro loop ih it x
    dsimp only
    repeat' first
      | apply ih
      | apply Ports.refused s facts atSite
      | (apply consult s facts map; intro)
      | apply Ports.trail
      | check_step

theorem opens (atSite : site.val < g.bodies.val.length) :
    Checks g site x (exposure.paths.Flow.opens x g s facts map site) := by
  unfold exposure.paths.Flow.opens
  repeat' first | apply Ports.providers s facts map atSite | check_step

end RustM4.Access.Ports
