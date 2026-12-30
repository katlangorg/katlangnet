import Proofs.M4.HostStepCost
import Relations.M4.ContextCost

/-! A charge for each as yet unknown alias place and one more for
a closing edge. Successful steps move a place to the trail. At the
end of a noncyclic chase the trail moves into the persistent index. -/

namespace RustM4.HostRules.Allowance

open Aeneas.Std katlang_kernel RustM2 Ownership

def hopWork (height steps : Nat) := 1 + steps + height

def hopStorage (steps : Nat) := 6 + 3 * (steps + 1)

def Reserve (m : Meter) (height steps work storage count : Nat) :=
  Room m ((count + 1) * hopWork height steps + work) ((count + 1) * hopStorage steps + storage)

def Marked (c : Chains) (x : Place) :=
  ∃ k, Coded c.slots.val k x.path ∧ Entry c.known x.id k ()

def LeftToVisit (c : Chains) (places seen spare : List Place) :=
  ∀ x ∈ places, Marked c x ∨ x ∈ seen ∨ x ∈ spare

variable {c d : Chains} {m t : Meter} {places seen spare : List Place}
    {height steps work storage count : Nat} {x : Place}

theorem Reserve.clean (before : Reserve m height steps work storage count) : m.failure = none :=
  Room.clean before

theorem Reserve.intact (before : Reserve m height steps work storage count) :
    Room m work storage :=
  Room.smaller before (Nat.le_add_left _ _) (Nat.le_add_left _ _)

theorem Reserve.finish (before : Reserve m height steps work storage count)
    (last : Pays m t 1 6) : Room t work storage := by
  apply last
  apply Room.smaller before
  · rw [Nat.succ_mul]
    unfold hopWork
    omega
  rw [Nat.succ_mul]
  unfold hopStorage
  omega

theorem Reserve.enough (before : Reserve m height steps work storage count)
    (paid : Pays m t 0 6) : t.failure = none :=
  (before.finish (paid.increase (by decide) le_rfl)).clean

theorem Reserve.next (before : Reserve m height steps work storage (count + 1))
    (charge : Pays m t (hopWork height steps) (hopStorage steps)) :
    Reserve t height steps work storage count := by
  apply charge
  unfold Reserve at before
  rw [Nat.succ_mul,Nat.succ_mul (count + 1) (hopStorage steps)] at before
  simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using before

theorem Marked.grow (stored : Marked c x) (grows : Grows c d) : Marked d x := by
  obtain ⟨k,read,hit⟩ := stored
  exact ⟨k,grows.held read,by rw [grows.known]; exact hit⟩

theorem LeftToVisit.take (prior : LeftToVisit c places seen spare) (now : x ∈ places)
    (new : ¬Marked c x) (fresh : x ∉ seen) (grows : Grows c d) :
    ∃ rest, spare.length = rest.length + 1 ∧ LeftToVisit d places (x::seen) rest := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem (((prior x now).resolve_left new).resolve_left fresh)
  refine ⟨a ++ b,by simp [Nat.add_assoc],?_⟩
  intro y mem
  rcases prior y mem with old|here|pending
  · exact .inl (old.grow grows)
  · exact .inr (.inl (List.mem_cons_of_mem _ here))
  rw [List.mem_append,List.mem_cons] at pending
  rcases pending with left|rfl|right
  · exact .inr (.inr (List.mem_append_left _ left))
  · exact .inr (.inl List.mem_cons_self)
  exact .inr (.inr (List.mem_append_right _ right))

end RustM4.HostRules.Allowance
