import Proofs.M4.HostAllowance
import Proofs.M4.RegionRecord
import Relations.M4.ContextCost

/-! A group contains each reachable external alias name at most
once. Bound every row read, including the rows whose union is
already present, by the names in the supplied graph cover. -/

namespace RustM4.HostRules.Regions

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open Admit.Walk (Table Surveyed)
open Allowance (Pays)

variable {g : graph.Graph} {d : Network} {root p : Part} {s : Order}
    {l : Option graph.Instance} {u v : Group} {m t : Meter} {r : Store}
    {xs : List Part} {names : List graph.Name} {links : Aliases} {n : Nat}

def IncludesHeads (g : graph.Graph) (d : Network) (root : Part) (names : List graph.Name) :=
  ∀ q a, Reached d root q → FromAlias g a q → a ∈ names

def Width (r : Store) (n : Nat) := ∀ row ∈ r.lists.val, row.val.length ≤ n

theorem Width.read (before : Width r n) {k ns} (row : Row r k ns) : ns.length ≤ n := by
  obtain ⟨_,hit,rfl⟩ := row
  exact before _ (List.mem_of_getElem? hit)

theorem Packed.width (packed : Packed g d root l u) (all : IncludesHeads g d root names) :
    u.names.val.length ≤ names.length := by
  apply packed.unique.length_le_of_subset
  intro a seen
  obtain ⟨q,_,reached,used⟩ := packed.source _ seen
  exact all q a reached used

theorem seed_cost (call : seed u g s links m l = .ok (t,v)) : Pays m t 1 0 := by
  have zero : Pays m m 1 0 := (Pays.zero _).increase (by decide) le_rfl
  unfold seed at call
  split at call
  · cases Result.ok_injective call; exact zero
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact zero
  | some =>
    obtain ⟨⟨_,_⟩,pay,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact Allowance.spend pay

theorem join_cost {ns : Slice graph.Name} (bound : ns.val.length ≤ n)
    (call : admission.regions.Union.join u s ns m = .ok (v,t)) : Pays m t n 0 := by
  simp only [admission.regions.Union.join,core.slice.Slice.iter,bind_ok] at call
  obtain ⟨⟨b,_⟩,pay,call⟩ := returned call
  have enough := (Allowance.spend pay).increase (x := n) (by simpa using bound) le_rfl
  cases b
  · cases Result.ok_injective call; exact enough
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact enough

theorem gather_cost (table : Table g d) (here : p ∈ d.nodes)
    (ok : Storage g d root r xs) (width : Width r n)
    {es : List Arc} {i : Usize} {ix : scope.Index Unit}
    (all : ∀ e ∈ es, e.part ∈ xs) (tail : (d.children p).drop i.val = es)
    (run : admission.regions.Regions.union_loop r g s p m u ix i = .ok (t,v)) :
    Pays m t (es.length * n) 0 := by
  induction es generalizing i m u ix with
  | nil =>
    have last : (d.children p)[i.val]? = none := List.getElem?_eq_none (by simpa using tail)
    rw [admission.regions.Regions.union_loop,child (table.read _ here),last,bind_ok] at run
    cases Result.ok_injective run
    simp only [List.length_nil,Nat.zero_mul]
    exact Pays.zero _
  | cons e es ih =>
    have gt : i.val < (d.children p).length := by
      have := congrArg List.length tail
      simp at this
      omega
    rw [List.drop_eq_getElem_cons gt] at tail
    obtain ⟨hd,tl⟩ := List.cons.inj tail
    have get : (d.children p)[i.val]? = some e := by simp [gt,hd]
    obtain ⟨k,ns,atEdge,_⟩ := ok.source _ (all _ List.mem_cons_self)
    obtain ⟨vec,read,eq⟩ := atEdge.names ok.ok
    subst ns
    rw [admission.regions.Regions.union_loop,child (table.read _ here),get,bind_ok] at run
    simp only [atEdge.place ok.ok,bind_ok,read,lift] at run
    obtain ⟨⟨b,_⟩,_,run⟩ := returned run
    obtain ⟨⟨m',u'⟩,step,run⟩ := returned run
    have first : Pays m m' n 0 := by
      cases b
      · cases Result.ok_injective step
        exact (Pays.zero _).increase (Nat.zero_le _) le_rfl
      obtain ⟨⟨_,_⟩,joined,step⟩ := returned step
      cases Result.ok_injective step
      exact join_cost (width.read atEdge.2) joined
    have inc : (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 :=
      RustM3.add_val _ _ (by have := table.bounded _ here; simp; omega)
    have rest := ih (i := core.num.Usize.saturating_add i 1#usize)
      (fun a mem => all a (List.mem_cons_of_mem _ mem)) (by rwa [inc]) run
    simpa only [List.length_cons,Nat.succ_mul,Nat.add_zero,Nat.add_comm n] using first.trans rest

end RustM4.HostRules.Regions
