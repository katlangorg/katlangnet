import Proofs.M4.HostChaseTrace

/-! No alias charge can stop the clock under the supplied allowance.
Acyclic paths carry the remaining places to the next algorithm, so
joining a previously checked suffix does not spend them twice. -/

namespace RustM4.HostRules.Allowance

open Aeneas.Std katlang_kernel RustM2 Ownership ParentGraph Structural

variable {g : graph.Graph} {s : admission.order.Order} {keep : graph.Instance → Bool}
    {d : Network} {root : Part} {names : List graph.Name} {keys : List ContextKey}
    {places spare : List Place} {height steps work storage : Nat}
    {c u : Chains} {clock w : Meter} {i : graph.Instance} {p : Path} {k : Usize}

def Pool (places : List Place) (height steps work storage : Nat) (c : Chains) (m : Meter) :=
  ∃ rest, LeftToVisit c places [] rest ∧ Reserve m height steps work storage rest.length

theorem Pool.start (funded : Reserve clock height steps work storage places.length) (c : Chains) :
    Pool places height steps work storage c clock :=
  ⟨places,fun _ h => .inr (.inr h),funded⟩

theorem Pool.clean (pool : Pool places height steps work storage c clock) : clock.failure = none := by
  obtain ⟨_,_,room⟩ := pool
  exact room.clean

theorem Pool.move {a b : Nat} (pool : Pool places height steps (a + work) (b + storage) c clock)
    (grows : Grows c u) (paid : Pays clock w a b) :
    Pool places height steps work storage u w := by
  obtain ⟨rest,pending,room⟩ := pool
  refine ⟨rest,fun x mem => (pending x mem).imp_left fun hit => hit.grow grows,?_⟩
  apply paid
  unfold Reserve at room
  rwa [Nat.add_left_comm a,Nat.add_left_comm b]

theorem chase_cost (cover : Covers g d root keep names keys places height steps)
    (field : Field g s keep (Occurs g keep root)) (context : Contexts c)
    (at' : Occurs g keep root i p) (code : Coded c.slots.val k (outside g i p))
    (aligned : Aligned c.known) (capacity : c.slots.val.length ≤ clock.storage.val)
    (space : c.known.entries.val.length ≤ clock.storage.val)
    (pool : Pool places height steps work storage c clock)
    {out} (call : admission.aliases.Chains.chase c g s k i clock = .ok (out,u,w)) :
    Room w work storage ∧ (out = none → Pool places height steps work storage u w) := by
  obtain ⟨_,pending,room⟩ := pool
  obtain ⟨tab,make,ok,len,emptyAt⟩ := empty Unit
  have initial : Index c (alloc.vec.Vec.new Location) tab [] := by
    refine ⟨ok,by simp [len],?_,by simp [Pairs]⟩
    intro a b
    constructor
    · intro hit
      exact nomatch (emptyAt a b ()).mpr hit
    simp
  have included : Includes places g (some ⟨i,outside g i p⟩) := by
    rintro x eq someAt
    cases eq
    obtain ⟨label,seen⟩ := at'
    exact cover.aliases _ _ label seen someAt
  simp only [admission.aliases.Chains.chase,make,bind_ok] at call
  obtain ⟨⟨b,t,ys,cycle⟩,run,call⟩ := returned call
  obtain ⟨safe,rest⟩ := chase_trace cover field context (.some code at') included
    .nil initial aligned capacity (by simpa using space) pending room run
  cases cycle with
  | some =>
    cases Result.ok_injective call
    exact ⟨safe,by simp⟩
  | none =>
    obtain ⟨index,bound,_,_,pairs,left,reserve⟩ := rest rfl
    simp only [core.option.Option.is_none,core.slice.Slice.iter,bind_ok] at call
    obtain ⟨_,posted,call⟩ := returned call
    cases Result.ok_injective call
    have tail := rest_start (alloc.vec.Vec.deref ys)
    rw [deref_val] at tail
    exact ⟨safe,fun _ => ⟨_,left.publish pairs tail index bound posted,reserve⟩⟩

theorem check_cost (cover : Covers g d root keep names keys places height steps)
    (field : Field g s keep (Occurs g keep root)) (context : Contexts c)
    (at' : Occurs g keep root i p) (code : Coded c.slots.val k (outside g i p))
    (aligned : Aligned c.known) (capacity : c.slots.val.length ≤ clock.storage.val)
    (space : c.known.entries.val.length ≤ clock.storage.val)
    (pool : Pool places height steps work storage c clock)
    {out} (call : admission.aliases.Chains.check c g s k i clock = .ok (out,u,w)) :
    Room w work storage ∧ (out = none → Pool places height steps work storage u w) := by
  have intact : Room clock work storage := by obtain ⟨_,_,room⟩ := pool; exact room.intact
  unfold admission.aliases.Chains.check at call
  obtain ⟨a,_,call⟩ := returned call
  cases kind : a.kind
  case Alias =>
    simp only [kind] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨shape,_,call⟩ := returned call
    cases shape
    · cases Result.ok_injective call
      exact ⟨intact,by simp⟩
    obtain ⟨⟨cycle,_,_⟩,go,call⟩ := returned call
    obtain ⟨safe,rest⟩ := chase_cost cover field context at' code aligned capacity space pool go
    cases cycle
    · cases Result.ok_injective call
      exact ⟨safe,fun _ => rest rfl⟩
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨safe,by simp⟩
  all_goals
    simp only [kind] at call
    cases Result.ok_injective call
    exact ⟨intact,fun _ => pool⟩

end RustM4.HostRules.Allowance
