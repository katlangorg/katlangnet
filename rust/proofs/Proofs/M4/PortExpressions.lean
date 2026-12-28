import Proofs.M4.PortBundle
import Proofs.M4.PortPaths

namespace RustM4.Access.Ports

open Aeneas.Std katlang_kernel Root

abbrev Scans (g : graph.Graph) (x : Flow) (w : Work) (r : Result Flow) :=
  Returns (fun y => Safe g x → Ready x w → Progress g x y) r

abbrev Walks (g : graph.Graph) (loop : Work → Flow → Result Flow) :=
  ∀ w x, Scans g x w (loop w x)

variable {g : graph.Graph} {x z : Flow} {w : Work} {k : Slot} {site : graph.Instance}
  {loop : Work → Flow → Result Flow}

theorem nested (ih : Walks g loop) (s : Safe g x) (inside : Inside x k) (ready : Ready x w)
    {m : Result (Flow × Work)} (step : Sends g x k w m)
    (call : (do
      let (y,u) ← m
      loop u y) = .ok z) : Progress g x z := by
  obtain ⟨⟨y,u⟩,run,call⟩ := returned call
  obtain ⟨move,now⟩ := step _ run s inside ready
  exact move.thenDo (ih u y z call move.safe now)

theorem continued (ih : Walks g loop) (s : Safe g x) (inside : Inside x k) (ready : Ready x w)
    {m : Result Flow} (read : Checks g k x m)
    (call : (do
      let y ← m
      loop w y) = .ok z) : Progress g x z := by
  obtain ⟨y,step,call⟩ := returned call
  have move := read y step s inside
  exact move.thenDo (ih w y z call move.safe (ready.move move))

theorem optional_push {n : graph.Node} {u : Work} {b : Bool} (ready : Ready x w)
    (valid : Inside x k)
    (call : (if b then walk.Pending.push w (n,k) else .ok w) = .ok u) :
    Ready x u := by
  split at call
  · exact ready.push valid call
  cases Result.ok_injective call
  exact ready

variable (s : scope.Scopes) (facts : «structure».Facts) (map : overlay.Map)

private theorem route (b : Bool) (x : Flow) (w : Work) (k : Slot) (site : graph.Instance)
    (n receiver fallback : graph.Node) (r : «structure».Route) :
    Sends g x k w (if b then do
      let y ← exposure.paths.Flow.path x g s facts map (site,k) n
      .ok (y,w)
    else do
      let u ← walk.Pending.push w (receiver,k)
      let used ← exposure.collect.reads_fallback r
      let v ← if used then walk.Pending.push u (fallback,k) else .ok u
      .ok (x,v)) := by
  intro p call safe valid ready
  split at call
  · obtain ⟨y,step,call⟩ := returned call
    cases Result.ok_injective call
    have move := Ports.path g s facts map x (site,k) n y step safe valid
    exact ⟨move,ready.move move⟩
  obtain ⟨u,push,call⟩ := returned call
  obtain ⟨used,_,call⟩ := returned call
  obtain ⟨v,push',call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨same safe rfl rfl rfl,optional_push (ready.push valid push) valid push'⟩

set_option maxHeartbeats 1500000 in
theorem expressions (atSite : site.val < g.bodies.val.length) :
    ∀ w x, Scans g x w (exposure.collect.Flow.expression_loop w x g s facts map site) := by
  apply exposure.collect.Flow.expression_loop.fixpoint_induct g s facts map site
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
        | exact continued ih charge.safe inside next (Ports.parameter g s x site k _) call
      · obtain ⟨r,_,call⟩ := returned call
        cases r
        all_goals first
          | exact continued ih charge.safe inside next (Ports.reading x g _ k) call
          | exact continued ih charge.safe inside next (Ports.opened_name g s x site k _) call
      · obtain ⟨p,_,call⟩ := returned call
        obtain ⟨taken,_,call⟩ := returned call
        obtain ⟨⟨a,u⟩,routed,call⟩ := returned call
        obtain ⟨move,after⟩ := route (g := g) s facts map taken x w k site n _ _ p.route
          (a,u) routed charge.safe inside next
        apply move.thenDo
        split at call
        · exact ih u a y call move.safe after
        · exact nested ih move.safe (move.keep inside) after (Ports.bundle atSite _) call

theorem expression (atSite : site.val < g.bodies.val.length) (n : graph.Node) :
    Checks g k x (exposure.collect.Flow.expression x g s facts map (site,k) n) := by
  intro y call safe valid
  unfold exposure.collect.Flow.expression at call
  obtain ⟨w,init,call⟩ := returned call
  obtain ⟨u,push,call⟩ := returned call
  exact expressions s facts map atSite u x y call safe ((Ready.start init).push valid push)

end RustM4.Access.Ports
