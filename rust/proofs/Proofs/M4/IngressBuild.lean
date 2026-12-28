import Proofs.M4.IngressVisit
import Proofs.M4.Unbound
import Proofs.M4.Priority

/-! The first scheduled entry is the root. Only the two prelude
registrations precede it. Neither can have filled its slot. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel Enrollment

variable {g : graph.Graph} {root : graph.Instance} {p : prelude.Prelude}
  {s t : scope.Scopes}

private theorem first_entry {w : walk.Pending scope.Task} (nil : Stack w [])
    (index : Aligned s.captures) (empty : s.order.val = [])
    (blank : root.val < g.bodies.val.length →
      ∃ l, s.levels.val[root.val]? = some l ∧ l.ingress = none)
    (built : (do
      let x ← scope.Builder.begin ⟨s,w,p⟩ g root p.owner .Root
      scope.Builder.run x g) = Result.ok t) :
    RootIndex t root := by
  obtain ⟨x,beginAt,run⟩ := returned built
  unfold scope.Builder.begin at beginAt
  obtain ⟨a,get,beginAt⟩ := returned beginAt
  have within := (List.getElem?_eq_some_iff.mp ((Admit.body_iff ..).mp get)).choose
  let e : scope.Entry := ⟨root,p.owner,.Root,a.parameters⟩
  obtain ⟨v,push,one⟩ := Stack.push nil (.Enter e) (by have := RustM2.room; simp; omega)
  obtain ⟨u,pop,_⟩ := Stack.pop one
  simp only [show walk.Pending.push w (.Enter ⟨root,p.owner,.Root,a.parameters⟩) =
      Result.ok v from push,bind_ok] at beginAt
  cases Result.ok_injective beginAt
  unfold scope.Builder.run at run
  obtain ⟨⟨q,r⟩,loop,rest⟩ := returned run
  rw [scope.Builder.run_loop] at loop
  simp only [pop,bind_ok,uncurry_apply_pair] at loop
  obtain ⟨y,step,loop⟩ := returned loop
  have prior : Entering s root e := .inr ⟨index,empty,rfl,rfl,blank within⟩
  have head := Enrollment.entered (e := e) (x := ⟨s,u,p⟩) (g := g) (y := y) prior step
  have keep : RootIndex q root := Enrollment.later g root y head (q,r) loop
  change inspected q g r = Result.ok t at rest
  unfold inspected at rest
  obtain ⟨_,_,rest⟩ := returned rest
  split at rest
  · cases Result.ok_injective rest; exact keep
  · obtain ⟨d,_,rest⟩ := returned rest
    exact Deferred.preserves root g d.name keep _ rest

/-- On every successful build, including one with pending branches,
the root is still first. No intermediate task safety hypothesis is needed. -/
theorem root_build (user : root ≠ p.owner) (fresh : root ≠ p.math)
    (built : scope.build g p (some root) = .ok t) : RootIndex t root := by
  obtain ⟨_,initial,new,extend,tables,_,blank⟩ := unbound g
  obtain ⟨w,init,nil⟩ := Stack.fresh scope.Task
  simp only [scope.build,new,extend,init,bind_ok] at built
  obtain ⟨a,register,built⟩ := returned built
  obtain ⟨b,more,built⟩ := returned built
  obtain ⟨ord₁,one⟩ := other_level register user.symm
  obtain ⟨ord₂,two⟩ := other_level more fresh.symm
  refine first_entry (root := root) (p := p) (s := b) nil ?_ ?_ ?_ built
  · exact (registration more).1 ((registration register).1 tables.binders)
  · rw [ord₂,ord₁,blank.order]
  · intro lt
    exact ⟨vacant,by simp [two,one,blank.levels,lt],rfl⟩

end RustM4.Ownership
