import Proofs.M4.HostDeclare

namespace RustM4.Host.Storage

open Aeneas.Std katlang_kernel Structural RustM2

variable {g : graph.Graph} {p : Part} {n : Nat}

variable {u : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph}

theorem branch_list {it xs} (tail : Rest it xs)
    (h : host.Submission.algorithm_loop it g i = .ok u)
    (prior : Owned g) : Owned u := by
  induction xs generalizing it g with
  | nil =>
    rw [host.Submission.algorithm_loop,exhausted tail,bind_ok] at h
    cases Result.ok_injective h
    exact prior
  | cons x xs ih =>
    obtain ⟨j,get,rest⟩ := more tail
    rw [host.Submission.algorithm_loop,get,bind_ok] at h
    obtain ⟨⟨b,_⟩,edit,h⟩ := returned h
    obtain ⟨v,_,h⟩ := returned h
    exact ih rest h (edited_body edit {b with arms := v} prior id)

theorem made {s decl id' b} (h : host.Submission.algorithm s decl = .ok (id',b))
    (prior : Owned s.arena) : Owned b.arena := by
  rw [host.Submission.algorithm] at h
  obtain ⟨⟨body,_⟩,_,h⟩ := returned h
  obtain ⟨⟨_,_⟩,slot,h⟩ := returned h
  obtain ⟨⟨x,_⟩,e₁,h⟩ := returned h
  obtain ⟨⟨y,k⟩,e₂,h⟩ := returned h
  have one := edited_body e₁ {x with identity := decl.identity} (append_body prior slot) id
  have two := edited_body e₂ {y with written := decl.identity} one id
  cases body with
  | User params explicit out =>
    dsimp only at h
    obtain ⟨⟨z,_⟩,e₃,h⟩ := returned h
    obtain ⟨⟨r,_⟩,e₄,h⟩ := returned h
    obtain ⟨⟨_,_⟩,add,h⟩ := returned h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have three := edited_body e₃ {z with parameters := params} two id
    exact own add (edited_body e₄ {r with output := out} three id)
  | Alias target ref =>
    dsimp only at h
    obtain ⟨⟨z,_⟩,e₃,h⟩ := returned h
    obtain ⟨⟨_,_⟩,add,h⟩ := returned h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact own add (edited_body e₃ {z with kind := .Alias target ref false} two id)
  | Conditional arms =>
    dsimp only at h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨⟨g,_⟩,same,h⟩ := returned h
    have old : Owned g := by
      split at same <;> obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective same) <;> exact two
    obtain ⟨⟨z,_⟩,e₃,h⟩ := returned h
    simp only [core.slice.Slice.iter,bind_ok] at h
    obtain ⟨_,listed,h⟩ := returned h
    obtain ⟨⟨_,_⟩,add,h⟩ := returned h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have family := edited_body e₃ {z with kind := .Family} old id
    exact own add (branch_list (rest_start _) listed family)

end RustM4.Host.Storage
