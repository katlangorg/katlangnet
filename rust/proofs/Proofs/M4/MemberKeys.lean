import Proofs.M4.OriginRank
import Relations.M4.Offers

/-! Recover the name of every member in the actual property
index. Each enrollment adds only pairs read from declarations.
Earlier members survive shadowing, including in the prelude. -/

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership

variable {g : graph.Graph} {s t : scope.Scopes} {p : prelude.Prelude}
  {owner i : graph.Instance} {n : graph.Name} {m : graph.Member}

def Census.owners (p : prelude.Prelude) (s : scope.Scopes) :=
  p.owner :: p.math :: s.order.val

def LocatedMember (g : graph.Graph) (i : graph.Instance) (n : graph.Name) (m : graph.Member) : Prop :=
  (∃ q, g.members.val[m.val]? = some q ∧ q.name = n) ∧
  ∃ a, g.bodies.val[i.val]? = some a ∧ m ∈ a.properties.val

private def Known (g : graph.Graph) (p : prelude.Prelude) (s : scope.Scopes) : Prop :=
  ∀ i n, ∃ v, Exact s.properties i n v ∧
    ∀ m, v = some m → i ∈ Census.owners p s ∧ LocatedMember g i n m

private theorem name_of_pick {a} (atOwner : g.bodies.val[owner.val]? = some a)
    (found : pick owner i n (membersOf g a) = some m) :
    i = owner ∧ LocatedMember g i n m := by
  have key {xs : List (graph.Name × graph.Member)}
      (hit : pick owner i n xs = some m) : i = owner ∧ (n,m) ∈ xs := by
    induction xs with
    | nil => cases hit
    | cons h xs ih =>
      obtain ⟨k,id⟩ := h
      rw [pick] at hit
      split at hit
      · rename_i eq
        rw [eq.2,←Option.some.inj hit]
        exact ⟨eq.1,List.mem_cons_self⟩
      exact ⟨(ih hit).1,List.mem_cons_of_mem _ (ih hit).2⟩
  obtain ⟨rfl,pair⟩ := key found
  obtain ⟨id,mem,read⟩ := List.mem_filterMap.mp pair
  obtain ⟨q,slot,eq⟩ := Option.map_eq_some_iff.mp read
  obtain ⟨label,rfl⟩ := Prod.mk.inj eq
  exact ⟨rfl,⟨q,slot,label⟩,a,atOwner,mem⟩

private theorem namespaces_known {base math} (data : Outer g p base math)
    (init : namespaces g p base math s.properties) : Known g p s := by
  intro i n
  refine ⟨_,init i n,?_⟩
  intro m result
  cases hit : pick p.owner i n (membersOf g base) with
  | none =>
    rw [hit] at result
    obtain ⟨rfl,atM⟩ := name_of_pick data.module.1 result
    exact ⟨by simp [Census.owners],atM⟩
  | some id =>
    rw [hit] at result
    cases Option.some.inj result
    obtain ⟨rfl,atM⟩ := name_of_pick data.bindings.1 hit
    exact ⟨by simp [Census.owners],atM⟩

private theorem followed {xs ys} (path : Prefix g p s xs t ys) (start : Known g p s) :
    Known g p t := by
  induction path with
  | refl => exact start
  | next _ ev ih =>
    cases ev with
    | shared | present | last | child => exact ih
    | occurrence _ _ _ _ record =>
      unfold Known Census.owners
      rw [record.properties,record.order]
      exact ih
    | openLevel slot _ registered =>
      intro i n
      obtain ⟨v,read,valid⟩ := ih i n
      refine ⟨_,registered.declarations i n v read,?_⟩
      intro m hit
      cases v with
      | none =>
        obtain ⟨rfl,atM⟩ := name_of_pick slot.body hit
        exact ⟨by simp [Census.owners,registered.order],atM⟩
      | some id =>
        obtain ⟨prior,atM⟩ := valid m hit
        refine ⟨?_,atM⟩
        simp only [Census.owners,List.mem_cons,registered.order,List.mem_append] at prior ⊢
        exact prior.imp_right (fun rest => rest.imp_right Or.inl)

theorem indexed_slots {entry} (source : Completion.ScopeOrigins g p entry s)
    (read : Entry s.properties i n m) : i ∈ Census.owners p s ∧ LocatedMember g i n m := by
  obtain ⟨_,_,u,t,data,_,names,_,_,history,fields,_,_,_,_,order,_⟩ := source
  have start : Known g p u := namespaces_known data names
  have known : Known g p t := by
    cases entry with
    | none => change t = u at history; rwa [history]
    | some j =>
      obtain ⟨_,_,path⟩ := history
      exact followed path start
  rw [fields] at read
  unfold Census.owners
  rw [order]
  obtain ⟨_,hit,valid⟩ := known i n
  exact valid m ((hit m).mpr read)

theorem indexed_origins {entry} (source : Completion.ScopeOrigins g p entry s) :
    Indexed g s := by
  intro i n m read
  exact (indexed_slots source read).2.1

end RustM4.Lookup
