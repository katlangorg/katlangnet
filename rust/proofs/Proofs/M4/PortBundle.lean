import Proofs.M4.PortChildren

namespace RustM4.Access.Ports

open Aeneas.Std katlang_kernel Root

abbrev Sends (g : graph.Graph) (x : Flow) (k : Slot) (w : Work) (r : Result (Flow × Work)) :=
  Returns (fun p => Safe g x → Inside x k → Ready x w → Progress g x p.1 ∧ Ready p.1 p.2) r

variable {g : graph.Graph} {x : Flow} {k : Slot} {w : Work} {site : graph.Instance}

theorem bundle (valid : site.val < g.bodies.val.length) (b : graph.Rows) :
    Sends g x k w (exposure.collect.Flow.bundle x g site k b w) := by
  intro p call safe inside ready
  unfold exposure.collect.Flow.bundle at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨empty,_,call⟩ := returned call
  cases empty with
  | true =>
    cases Result.ok_injective call
    exact ⟨same safe rfl rfl rfl,ready⟩
  | false =>
    obtain ⟨o,_,call⟩ := returned call
    cases o with
    | none =>
      obtain ⟨⟨j,y⟩,create,call⟩ := returned call
      obtain ⟨⟨_,index⟩,_,call⟩ := returned call
      obtain ⟨t,edge,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨it,_,call⟩ := returned call
      obtain ⟨v,push,call⟩ := returned call
      cases Result.ok_injective call
      obtain ⟨new,loc⟩ := allocate safe (by
        change site.val < x.levels.links.val.length
        rwa [safe.length]) create
      have edit : Progress g y {y with bundles := index} := same new.safe rfl rfl rfl
      have add := edgeTo g _ j k t edge edit.safe (new.keep inside)
      have done := new.thenDo (edit.thenDo add)
      exact ⟨done,push_many _ j it _ v push (ready.move done) (add.keep loc)⟩
    | some j =>
      obtain ⟨⟨fresh,index⟩,_,call⟩ := returned call
      have edit : Progress g x {x with joined := index} := same safe rfl rfl rfl
      cases fresh with
      | false =>
        cases Result.ok_injective call
        exact ⟨edit,ready⟩
      | true =>
        obtain ⟨t,edge,call⟩ := returned call
        cases Result.ok_injective call
        have add := edit.thenDo (edgeTo g _ j k t edge edit.safe inside)
        exact ⟨add,ready.move add⟩

private theorem listed {m : Result Work} (children : CarriesWork x k w m) :
    Sends g x k w (do
      let u ← m
      .ok (x,u)) := by
  intro p call safe inside ready
  obtain ⟨u,walk,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨same safe rfl rfl rfl,children u walk ready inside⟩

private theorem supplied (valid : site.val < g.bodies.val.length) (n : graph.Node) (b : graph.Rows) :
    Sends g x k w (do
      let u ← walk.Pending.push w (n,k)
      exposure.collect.Flow.bundle x g site k b u) := by
  intro p call safe inside ready
  obtain ⟨u,push,call⟩ := returned call
  exact Ports.bundle valid b p call safe inside (ready.push inside push)

set_option maxHeartbeats 950000 in
theorem descend (valid : site.val < g.bodies.val.length) (term : graph.Term) :
    Sends g x k w (exposure.collect.Flow.descend x g site k term w) := by
  unfold exposure.collect.Flow.descend
  cases term
  all_goals first
    | apply Ports.bundle valid
    | apply supplied valid
    | (apply listed; first
      | apply children0
      | apply children1
      | apply children2
      | apply children3
      | apply children4
      | apply children5
      | apply children6
      | apply children7
      | apply children8
      | apply children9
      | apply children10
      | apply children11
      | apply children12)
    | (intro p call safe inside ready
       obtain ⟨y,edge,call⟩ := returned call
       cases Result.ok_injective call
       have step := edgeTo g _ _ k y edge safe inside
       exact ⟨step,ready.move step⟩)

end RustM4.Access.Ports
