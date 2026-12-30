import Proofs.M4.IdleNames
import Proofs.M4.Outer

/-! Selection from an initialized prelude index only returns a
member of one of the original namespace vectors. In particular
there is no private member requiring a recovery lookup. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel SourceImage Ownership

variable {g : graph.Graph} {p : prelude.Prelude} {s : scope.Scopes}
  {base math a : graph.Algorithm} {m : graph.Member} {i j : graph.Instance}
  {n : graph.Name} {f : «structure».Facts}

private theorem from_pick {xs : List (Usize × graph.Member)}
    (found : pick j i n xs = some m) : ∃ key, (key,m) ∈ xs := by
  induction xs with
  | nil => cases found
  | cons x xs ih =>
    obtain ⟨k,item⟩ := x
    rw [pick] at found
    split at found
    · cases Option.some.inj found
      exact ⟨_,List.mem_cons_self⟩
    obtain ⟨key,hit⟩ := ih found
    exact ⟨key,List.mem_cons_of_mem _ hit⟩

private theorem from_body (pub : Namespace g a)
    (found : pick j i n (membersOf g a) = some m) : Public g m := by
  obtain ⟨key,hit⟩ := from_pick found
  obtain ⟨item,mem,entry⟩ := List.mem_filterMap.mp hit
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp entry
  have same : item = m := (Prod.mk.inj eq).2
  rw [←same]
  exact pub.fields item mem

theorem public_lookup (top : Namespace g base) (group : Namespace g math)
    (init : Ambient s g p base math) (i : graph.Instance) (n : graph.Name) :
    ∃ hit, scope.Scopes.member s i n = .ok hit ∧ ∀ m, hit = some m → Public g m := by
  have access := searchable init.tables.properties i n _ (init.names i n)
  cases first : pick p.owner i n (membersOf g base) with
  | some m =>
    refine ⟨some m,by simp [scope.Scopes.member,access,first],?_⟩
    intro x eq
    cases Option.some.inj eq
    exact from_body top first
  | none =>
    cases second : pick p.math i n (membersOf g math) with
    | none => exact ⟨none,by simp [scope.Scopes.member,access,first,second],by simp⟩
    | some m =>
      refine ⟨some m,by simp [scope.Scopes.member,access,first,second],?_⟩
      intro x eq
      cases Option.some.inj eq
      exact from_body group second

theorem first_export (top : Namespace g base) (group : Namespace g math)
    (init : Ambient s g p base math) (f : «structure».Facts) (i : graph.Instance) (n : graph.Name) :
    ∃ hit, «structure».Facts.public_member f g s i n = .ok hit ∧
      scope.Scopes.member s i n = .ok hit := by
  obtain ⟨hit,read,valid⟩ := public_lookup top group init i n
  refine ⟨hit,?_,read⟩
  cases hit with
  | none => simp [«structure».Facts.public_member,read]
  | some m =>
    obtain ⟨x,slot,yes,_⟩ := valid m rfl
    simp [«structure».Facts.public_member,read,(Admit.property_iff g m x).mpr slot,yes]

end RustM4.Configured.Idle
