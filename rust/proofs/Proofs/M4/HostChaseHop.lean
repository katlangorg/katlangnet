import Proofs.M4.HostChaseIndex

/-! Each successful, previously unknown link in an alias chase
is paid by its exact place in the graph cover. A repeated link
only charges the reservation and the cycle test. -/

namespace RustM4.HostRules.Allowance

open Aeneas.Std katlang_kernel RustM2 Ownership ParentGraph Structural

variable {g : graph.Graph} {s : admission.order.Order} {keep : graph.Instance → Bool}
    {d : Network} {root : Part} {names : List graph.Name} {keys : List ContextKey}
    {places : List Place} {height steps work storage count : Nat}
    {c : Chains} {p : Path} {i : graph.Instance} {k : Usize} {clock : Meter}

def Includes (places : List Place) (g : graph.Graph) (x : Option Place) :=
  ∀ y, x = some y → (target g y.id).isSome = true → y ∈ places

theorem first_charge (clock : Meter) (height steps work storage count : Nat)
    (room : Reserve clock height steps work storage count) :
    ∃ cost m b t, budget.scale budget.ENTRY 2#usize = .ok cost ∧
      budget.Meter.allocate clock cost = .ok (true,m) ∧ budget.Meter.spend m 1#usize = .ok (b,t) ∧
      Pays clock t 1 6 ∧ clock.storage.val < t.storage.val := by
  obtain ⟨cost,scale,eq⟩ := doubled budget.ENTRY (by simp [budget.ENTRY]; scalar_tac)
  obtain ⟨b,m,alloc,_,ok,used⟩ := allocated clock cost
  have pay : Pays clock m 0 6 := by simpa [eq,budget.ENTRY] using allocate alloc
  have pos := ok.mpr (room.enough pay)
  subst b
  obtain ⟨_,_,charge,_,same,_⟩ := charged m 1#usize
  refine ⟨_,_,_,_,scale,alloc,charge,by simpa using pay.trans (spend charge),?_⟩
  rw [same,used rfl,eq]
  simp [budget.ENTRY]

theorem hop (cover : Covers g d root keep names keys places height steps)
    (field : Field g s keep (Occurs g keep root)) (context : Contexts c)
    (at' : Occurs g keep root i p) (code : Coded c.slots.val k (outside g i p))
    (capacity : c.slots.val.length ≤ clock.storage.val)
    {node} (tar : target g i = some node)
    (member : (⟨i,outside g i p⟩ : Place) ∈ places)
    (room : Reserve clock height steps work storage (count + 1))
    {m} (paid : Pays clock m 1 6) (rise : clock.storage.val < m.storage.val) :
    ∃ inner a t l b w y,
      admission.aliases.Chains.extend c g s k i m = .ok (inner,a,t) ∧
      admission.aliases.Chains.step a g s inner node t = .ok (l,b,w) ∧
      Contexts b ∧ Grows c b ∧ b.slots.val.length ≤ w.storage.val ∧
      m.storage.val ≤ w.storage.val ∧ Reserve w height steps work storage count ∧
      Denotes g keep (inside g keep i (outside g i p)) node y ∧
      Lands g (Occurs g keep root) b.slots.val y l ∧ Includes places g y := by
  obtain ⟨_,stored⟩ := field.stored at'
  obtain ⟨inner,a,t,q,add,ok,grow,advanced,cap,code',sub,yes⟩ :=
    extend context field.listing stored code (capacity.trans rise.le)
  rw [inside_outside] at sub yes
  obtain ⟨l,b,w,stepAt,valid,more,spent,space,_,answer⟩ :=
    step field ok at' tar code' sub yes cap
  obtain ⟨high,targets⟩ := cover.paths _ member
  obtain ⟨shape,each⟩ := targets node tar
  rw [inside_outside] at high
  have path := bounded_step field at' tar code' sub high shape stepAt
  have total : Pays clock w (hopWork height steps) (hopStorage steps) := by
    have bill := (paid.trans (extend_cost add)).trans path
    unfold hopWork hopStorage
    apply bill.increase (by omega)
    rw [Nat.mul_succ]
    omega
  have left := room.next total
  obtain ⟨y,den,lands⟩ := answer left.clean
  rw [←inside_outside] at den
  refine ⟨inner,a,t,l,b,w,y,add,stepAt,valid,grow.trans more,space,
    advanced.size.trans spent.size,left,den,lands,?_⟩
  rintro z rfl isAlias
  exact each z den isAlias

end RustM4.HostRules.Allowance
