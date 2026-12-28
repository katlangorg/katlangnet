import Proofs.M4.PortRefused
import Proofs.M4.PortExpressions

namespace RustM4.Access.Ports

open Aeneas.Std katlang_kernel Root

variable {g : graph.Graph} {x : Flow} {site : graph.Instance}
  (s : scope.Scopes) (facts : «structure».Facts)

set_option maxHeartbeats 1500000 in
theorem targets (atSite : site.val < g.bodies.val.length) :
    ∀ w x, Scans g x w (exposure.refused.Flow.refused_loop w x g s facts site) := by
  apply exposure.refused.Flow.refused_loop.fixpoint_induct g s facts site
    (motive := fun loop => ∀ w x, Scans g x w (loop w x))
  · frame_admissible
  · intro step ih work f y call safe ready
    dsimp only at call
    obtain ⟨⟨o,w⟩,pop,call⟩ := returned call
    rcases o with _|⟨n,k⟩
    · cases Result.ok_injective call
      exact same safe rfl rfl rfl
    obtain ⟨valid,rest⟩ := ready.pop pop
    obtain ⟨⟨b,m⟩,_,call⟩ := returned call
    let x := {f with clock := m}
    have charge : Progress g f x := same safe rfl rfl rfl
    cases b with
    | false => cases Result.ok_injective call; exact charge
    | true =>
      apply charge.thenDo
      obtain ⟨e,_,call⟩ := returned call
      have inside := charge.keep valid
      have next := rest.move charge
      cases term : e.term <;> rw [term] at call
      all_goals try first
        | exact nested ih charge.safe inside next (Ports.descend atSite _) call
        | exact continued ih charge.safe inside next (Ports.written g s facts x (site,k) _) call
        | exact continued ih charge.safe inside next (Ports.byName g s facts x (site,k) _) call
        | exact ih w x y call charge.safe next
      obtain ⟨⟨a,u⟩,rows,call⟩ := returned call
      have validRows : Progress g x a ∧ Ready a u := by
        split at rows
        · cases Result.ok_injective rows
          exact ⟨same charge.safe rfl rfl rfl,next⟩
        · exact Ports.bundle atSite _ (a,u) rows charge.safe inside next
      obtain ⟨move,after⟩ := validRows
      obtain ⟨⟨head,steps⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨b,_,call⟩ := returned call
      obtain ⟨v,push,call⟩ := returned call
      have sent : Ready a v := by
        split at push
        · cases Result.ok_injective push; exact after
        · exact after.push (move.keep inside) push
      exact move.thenDo (continued ih move.safe (move.keep inside) sent
        (Ports.steps g s facts a (site,k) head steps) call)

theorem refused (atSite : site.val < g.bodies.val.length) (n : graph.Node) :
    Checks g site x (exposure.refused.Flow.refused x g s facts site n) := by
  intro y call safe valid
  unfold exposure.refused.Flow.refused at call
  obtain ⟨w,init,call⟩ := returned call
  obtain ⟨u,push,call⟩ := returned call
  exact targets s facts atSite u x y call safe ((Ready.start init).push valid push)

end RustM4.Access.Ports
