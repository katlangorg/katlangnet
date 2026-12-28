import Proofs.M4.HostPrivate

namespace RustM4.Host.Storage

open Aeneas.Std katlang_kernel Structural RustM2

variable {g : graph.Graph} {p : Part} {n : Nat}

variable {u : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph}

theorem property {x m} (add : graph.Graph.declare g x = .ok (m,u))
    (prior : Owned g) : Owned u := by
  rw [graph.Graph.declare] at add
  obtain ⟨z,append,add⟩ := returned add
  obtain ⟨⟨b,fn⟩,edit,add⟩ := returned add
  obtain ⟨xs,more,add⟩ := returned add
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective add)
  have size : z.val.length = g.members.val.length + 1 := by simp [pushedAny append]
  apply edited_body edit {b with properties := xs}
  · refine ⟨prior.1,fun a mem => ⟨(prior.2 _ mem).1,?_⟩⟩
    intro k hit
    have := (prior.2 _ mem).2 _ hit
    change k.val < z.val.length
    omega
  intro valid
  refine ⟨valid.1,?_⟩
  intro k hit
  change k ∈ xs.val at hit
  rw [pushedAny more,List.mem_append,List.mem_singleton] at hit
  rcases hit with old|rfl
  · exact valid.2 k old
  change (alloc.vec.Vec.len g.members).val < z.val.length
  simp [size]

theorem fields {xs it access owner after} (tail : Rest it xs)
    (step : host.declare_loop it g access owner = .ok (u,after))
    (prior : Owned g) : Owned u := by
  induction xs generalizing it g access with
  | nil =>
    rw [host.declare_loop,exhausted tail,bind_ok] at step
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective step)
    exact prior
  | cons p ps ih =>
    obtain ⟨j,get,rest⟩ := more tail
    rw [host.declare_loop,get,bind_ok] at step
    obtain ⟨_,_,step⟩ := returned step
    obtain ⟨⟨_,_⟩,add,step⟩ := returned step
    obtain ⟨_,_,step⟩ := returned step
    obtain ⟨_,_,step⟩ := returned step
    exact ih rest step (property add prior)

theorem own {acc owner l after}
    (step : host.declare g acc owner l = .ok (u,after))
    (prior : Owned g) : Owned u := by
  rw [host.declare] at step
  obtain ⟨⟨b,_⟩,opens,step⟩ := returned step
  obtain ⟨⟨d,_⟩,parent,step⟩ := returned step
  simp only [core.slice.Slice.iter,bind_ok] at step
  have one := edited_body opens {b with opens := l.opens} prior id
  have two := edited_body parent {d with parent := l.parent} one id
  exact fields (rest_start _) step two

end RustM4.Host.Storage
