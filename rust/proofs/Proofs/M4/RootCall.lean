import Proofs.M4.RootSlot
import Proofs.M4.RootReturns
import Proofs.M4.QueueCharges

/-! A frame rule for terminating calls in the collection pass. The
return case of a chain supremum is witnessed in the chain. This rule
does not assert that a call terminates. -/

namespace RustM4.Access.Root

open Aeneas.Std katlang_kernel

class Carries (α : Type) where
  flow : α → Flow

instance : Carries Flow := ⟨id⟩
instance {α : Type} : Carries (Flow × α) := ⟨Prod.fst⟩
instance : Carries (Slot × Flow) := ⟨Prod.snd⟩

/-- A call may change the clock, work lists, need sets and memo tables.
It may append ports and extend reader sets. -/
def Intact (i : graph.Instance) (x y : Flow) : Prop :=
  x.sets.val.length ≤ y.sets.val.length ∧ y.row_slots = x.row_slots ∧
  ∀ k, Attached i x k → Attached i y k

variable {i : graph.Instance} {x y z : Flow} {α β : Type}

theorem Intact.trans (h : Intact i x y) (k : Intact i y z) : Intact i x z :=
  ⟨le_trans h.1 k.1,k.2.1.trans h.2.1,fun j r => k.2.2 j (h.2.2 j r)⟩

theorem Intact.self (i : graph.Instance) (x : Flow) : Intact i x x :=
  ⟨le_rfl,rfl,fun _ h => h⟩

def Stays (i : graph.Instance) (x y : Flow) : Prop :=
  Intact i x y ∧ Recorded x y

theorem Stays.keep (h : Stays i x y) : Keeps i x y :=
  ⟨⟨h.1.1,h.1.2.2,h.2⟩,h.1.2.1⟩

theorem Stays.trans (h : Stays i x y) (k : Stays i y z) : Stays i x z :=
  ⟨h.1.trans k.1,h.2.trans k.2⟩

theorem Stays.self (i : graph.Instance) (x : Flow) : Stays i x x :=
  ⟨Intact.self i x,.refl _⟩

abbrev Preserves (i : graph.Instance) (x : Flow) {α : Type} [Carries α] (r : Result α) :=
  Returns (fun a => Stays i x (Carries.flow a)) r

theorem skip [Carries β] {m : Result α} {k : α → Result β}
    (h : ∀ a, Preserves i x (k a)) : Preserves i x (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨a,_,step⟩ := returned get
  exact h a v step

theorem chain [Carries α] [Carries β] {m : Result α} {k : α → Result β}
    (h : Preserves i x m) (t : ∀ a, Preserves i (Carries.flow a) (k a)) :
    Preserves i x (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨a,run,step⟩ := returned get
  exact (h a run).trans (t a v step)

/-- A meter call affects the result only through the updated clock.
The queue may keep the full storage charge, including space retained
by an intervening lookup. -/
theorem metered [Carries β] {call : Result (α × budget.Meter)}
    {next : α × budget.Meter → Result β}
    (bill : ∀ a m, call = .ok (a,m) → Charge x.clock m)
    (tail : ∀ a m, Preserves i {x with clock := m} (next (a,m))) :
    Preserves i x (Aeneas.Std.bind call next) := by
  intro out run
  obtain ⟨⟨a,m⟩,used,done⟩ := returned run
  have clock : Stays i x {x with clock := m} :=
    ⟨⟨le_rfl,rfl,fun _ e => e⟩,(bill a m used).recorded⟩
  exact clock.trans (tail a m _ done)

theorem finish [Carries α] (a : α) (h : Stays i x (Carries.flow a)) :
    Preserves i x (.ok a) := by
  intro b get
  cases Result.ok_injective get
  exact h

end RustM4.Access.Root
