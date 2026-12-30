import Proofs.M4.HostRegionRows

/-! A union charges one possible seed, at most one row per child
and at most one retained list. Shared rows and empty results can
only decrease these bounds. -/

namespace RustM4.HostRules.Regions

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open Admit.Walk (Table Surveyed)
open Allowance (Pays)

variable {g : graph.Graph} {d : Network} {root p : Part} {s : Order}
    {m w : Meter} {r t : Store} {xs : List Part} {names : List graph.Name}
    {links : Aliases} {k : Usize}

def Bill (d : Network) (p : Part) (n : Nat) (m w : Meter) (t : Store) :=
  Pays m w (1 + (d.children p).length * n) (n / 8 + 1) ∧ Width t n

theorem Width.idle {n : Nat} (ok : Width r n) (d : Network) (p : Part) (m : Meter) :
    Bill d p n m m r :=
  ⟨(Pays.zero _).increase (Nat.zero_le _) (Nat.zero_le _),ok⟩

private theorem reserve_cost {b : Bool} {i a : Usize} {n : Nat}
    (bound : a.val ≤ n) (div : a / 8#usize = Result.ok i)
    (pay : budget.Meter.allocate m (core.num.Usize.saturating_add i 1#usize) = .ok (b,w)) :
    Pays m w 0 (n / 8 + 1) := by
  obtain ⟨_,again,eq⟩ := RustBinder.total (Usize.div_spec a (y := 8#usize) (by simp))
  cases Result.ok_injective (again.symm.trans div)
  have size : i.val = a.val / 8 := by simpa using eq
  have max : a.val ≤ Usize.max := by
    simp only [Usize.max,Usize.numBits]
    exact Nat.le_sub_one_of_lt a.hBounds
  have room := RustM2.room
  apply (Allowance.allocate pay).increase le_rfl
  rw [RustM3.add_val _ _ (by simp; omega)]
  simp
  omega

theorem union_cost (table : Table g d) (sv : Surveyed g d root s)
    (tracked : Tracks g links) (here : OpenAt d root p)
    (ok : Storage g d root r xs) (short : xs.length ≤ d.nodes.length)
    (all : ∀ e ∈ d.children p, e.part ∈ xs)
    (heads : IncludesHeads g d root names) (width : Width r names.length)
    (call : admission.regions.Regions.union r g s links p m = .ok (k,t,w)) :
    Bill d p names.length m w t := by
  obtain ⟨u,make,empty,packed⟩ := fresh g d root (level p)
  obtain ⟨m₁,v,read,_,named,_,_⟩ := seeded table sv tracked here packed empty m
  obtain ⟨ix,m₂,f,init,run,_,found,_⟩ := gather table sv here ok named (i := 0#usize) all
    (by simp) (by simp) m₁
  have size := found.width heads
  have each := gather_cost table here.1 ok width all (by simp) run
  have used := (seed_cost read).trans each
  rw [admission.regions.Regions.union.eq_def] at call
  conv at call =>
    lhs
    enter [1]
    tactic =>
      refine Eq.trans (b := Result.ok (level p)) ?_ rfl
      cases p <;> rfl
  rw [bind_ok,make,bind_ok] at call
  conv at call =>
    lhs
    enter [1]
    tactic =>
      refine Eq.trans (b := seed u g s links m (level p)) ?_ rfl
      generalize level p = l
      cases l <;> rfl
  rw [read,bind_ok,uncurry_apply_pair,init,bind_ok,run,bind_ok,uncurry_apply_pair] at call
  dsimp only at call
  split at call
  · cases Result.ok_injective call
    exact ⟨used.increase le_rfl (Nat.zero_le _),width⟩
  obtain ⟨j,div,call⟩ := returned call
  simp only [lift,bind_ok] at call
  obtain ⟨⟨b,_⟩,pay,call⟩ := returned call
  have bill := used.trans (reserve_cost (n := names.length) (by simpa using size) div pay)
  cases b
  · cases Result.ok_injective call
    exact ⟨by simpa using bill,width⟩
  obtain ⟨lists,push,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨by simpa using bill,?_⟩
  intro row mem
  change row ∈ lists.val at mem
  have enough : r.lists.val.length < Usize.max := by
    have := ok.width
    have := table.space.parts
    omega
  rw [RustM4.pushed enough push,List.mem_append,List.mem_singleton] at mem
  rcases mem with old|rfl
  · exact width _ old
  exact size

theorem below_cost (table : Table g d) (sv : Surveyed g d root s)
    (tracked : Tracks g links) (here : OpenAt d root p)
    (ok : Storage g d root r xs) (short : xs.length ≤ d.nodes.length)
    (all : ∀ e ∈ d.children p, e.part ∈ xs)
    (heads : IncludesHeads g d root names) (width : Width r names.length)
    (call : admission.regions.Regions.below r g s links p m = .ok (k,t,w)) :
    Bill d p names.length m w t := by
  obtain ⟨j,b,_,run,_⟩ := scan table here.1 ok (i := 0#usize) all
    (by simp) (by simp) ok.zero (by simp) false
  rw [admission.regions.Regions.below,run,bind_ok,uncurry_apply_pair] at call
  cases b
  · cases Result.ok_injective call
    exact width.idle _ _ _
  exact union_cost table sv tracked here ok short all heads width call

end RustM4.HostRules.Regions
