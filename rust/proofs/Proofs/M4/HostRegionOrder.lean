import Proofs.M4.HostRegionUnion

/-! The declaration order supplies its children before their
parent. Reusing the actual recorded rows bounds every charged
join without any assumption about the later validation verdict. -/

namespace RustM4.HostRules.Regions

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open Admit.Walk (Table Surveyed)
open Allowance (Pays)

variable {g : graph.Graph} {d : Network} {root p : Part} {s : Order}
    {m w : Meter} {r t : Store} {xs : List Part} {names : List graph.Name}
    {links : Aliases}

theorem record_cost (table : Table g d) (sv : Surveyed g d root s)
    (tracked : Tracks g links) (here : OpenAt d root p)
    (ok : Storage g d root r xs) (short : xs.length ≤ d.nodes.length)
    (all : ∀ e ∈ d.children p, e.part ∈ xs)
    (heads : IncludesHeads g d root names) (width : Width r names.length)
    (call : admission.regions.Regions.record r g s links p m = .ok (t,w)) :
    Bill d p names.length m w t := by
  rw [admission.regions.Regions.record.eq_def] at call
  obtain ⟨⟨a,b,k⟩,start,call⟩ := returned call
  have before : Bill d p names.length m b a := by
    cases p
    case Body i =>
      obtain ⟨_,_,start⟩ := returned start
      dsimp only at start
      split at start
      · cases Result.ok_injective start
        exact width.idle _ _ _
      obtain ⟨⟨_,_,_⟩,there,start⟩ := returned start
      cases Result.ok_injective start
      exact union_cost table sv tracked here ok short all heads width there
    case Level =>
      cases Result.ok_injective start
      exact width.idle _ _ _
    all_goals
      obtain ⟨⟨_,_,_⟩,there,start⟩ := returned start
      cases Result.ok_injective start
      exact below_cost table sv tracked here ok short all heads width there
  change save p a b k = .ok (t,w) at call
  unfold save at call
  split at call
  · obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨before.1,before.2⟩
  cases Result.ok_injective call
  exact before

def scanWork (d : Network) (n : Nat) (parts : List Part) :=
  parts.length + (parts.flatMap (destinations d)).length * n

def scanStorage (n : Nat) (parts : List Part) := parts.length * (n / 8 + 1)

theorem order_cost (table : Table g d) (sv : Surveyed g d root s)
    (tracked : Tracks g links)
    (all : s.after.val ⊆ d.nodes) (one : s.after.val.Nodup)
    (heads : IncludesHeads g d root names)
    {ys : List Part} (order : s.after.val = xs ++ ys)
    {it : Iter Part} (tail : Rest it ys) (before : Recorded g d root r xs m)
    (width : Width r names.length)
    (call : admission.regions.Regions.new_loop it g s.before s.after s.duplicate s.members
      s.repeated s.heads s.active s.shared s.identities m r links = .ok (w,t)) :
    Pays m w (scanWork d names.length ys) (scanStorage names.length ys) ∧ Width t names.length := by
  induction ys generalizing it r xs m with
  | nil =>
    rw [admission.regions.Regions.new_loop,exhausted tail,bind_ok] at call
    cases Result.ok_injective call
    simp only [scanWork,scanStorage,List.length_nil,List.flatMap_nil,Nat.zero_mul,Nat.add_zero]
    exact ⟨Pays.zero _,width⟩
  | cons p ys ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    have there : p ∈ s.after.val := by simp [order]
    have here : OpenAt d root p := ⟨all there,(sv.reached p).mp there⟩
    have short := one.length_le_of_subset all
    rw [order,List.length_append,List.length_cons] at short
    have new : p ∉ xs := by
      have disj := (List.nodup_append.mp (order ▸ one : (xs ++ p::ys).Nodup)).2.2
      exact fun mem => disj p mem p List.mem_cons_self rfl
    have ready := next_part (order ▸ sv.finished : Admit.Walk.Finishes d (xs ++ p::ys))
    obtain ⟨u,b,first,_,recorded⟩ := collect table sv tracked here before (by omega) new ready
    obtain ⟨cost,wider⟩ := record_cost table sv tracked here before.storage (by omega) ready heads width first
    rw [admission.regions.Regions.new_loop,get,bind_ok] at call
    have next : admission.regions.Regions.new_loop j g s.before s.after s.duplicate s.members
        s.repeated s.heads s.active s.shared s.identities b u links = .ok (w,t) := by
      cases s
      simpa only [first,bind_ok,uncurry_apply_pair] using call
    obtain ⟨paid,size⟩ := ih (xs := xs ++ [p]) (by simpa using order) rest recorded wider next
    refine ⟨(cost.trans paid).increase ?_ ?_,size⟩
    · simp [scanWork,destinations,Nat.add_mul]
      omega
    simp [scanStorage,Nat.succ_mul,Nat.add_comm]

end RustM4.HostRules.Regions
