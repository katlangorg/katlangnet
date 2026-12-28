import Proofs.M4.Cardinality
import Relations.M4.Halted
import Proofs.M4.LinkStep
import Proofs.M4.Index

namespace RustM4.Support

open Aeneas.Std katlang_kernel

variable {p : Groups} {atKey : Home}

theorem home (index : Ownership.Aligned p.owners) (addr : Located p atKey) (k : Key) :
    signature.components.Partition.parent p k = .ok (atKey k) := by
  obtain ⟨v,get,hit⟩ := Ownership.indexed index k 0#usize
  have eq : v = atKey k := by
    cases hv : v with
    | none =>
      cases h : atKey k with
      | none => rfl
      | some x => cases hv.symm.trans ((hit x).mpr ((addr k x).mp h))
    | some x => exact ((addr k x).mpr ((hit x).mp hv)).symm
  rw [signature.components.Partition.parent,get,bind_ok,eq]
  cases atKey k <;> rfl

theorem relevant_read {g : graph.Graph} {s : Reading} (index : Ownership.Aligned p.owners)
    (addr : Located p atKey) (target : signature.Target) (ready : allocated g target) :
    signature.rounds.Reading.relevant s g p target = .ok (relevant g s atKey target) := by
  cases target with
  | External ps =>
    obtain ⟨xs,get⟩ := ready
    simp [signature.rounds.Reading.relevant,relevant,Cardinality.requires g ps xs get,get]
  | Equation k =>
    simp [signature.rounds.Reading.relevant,home index addr,relevant,fetch]
    cases atKey k with
    | some => rfl
    | none =>
      cases s.cells.val[k.val]? with
      | none => rfl
      | some x => cases x <;> rfl

theorem activated (c : Slice Bool) (r : signature.Read) :
    signature.components.active r c = .ok (enabled c.val r) := by
  cases h : r.guard with
  | none => simp [signature.components.active,enabled,h]
  | some g =>
    simp [signature.components.active,enabled,h,fetch]
    cases c.val[g.val]? with
  | none => rfl
  | some b => cases b <;> rfl

theorem undecided (s : Reading) (k : Key) :
    signature.rounds.Reading.is_unassigned s k = .ok (s.unassigned.val[k.val]? == some true) := by
  simp [signature.rounds.Reading.is_unassigned,fetch]
  cases s.unassigned.val[k.val]? with
  | none => rfl
  | some b => cases b <;> rfl

theorem waiting (s : Reading) (k : Key) :
    signature.rounds.Reading.pending s k = .ok (s.waiting.val[k.val]? == some true) := by
  simp [signature.rounds.Reading.pending,fetch]
  cases s.waiting.val[k.val]? with
  | none => rfl
  | some b => cases b <;> rfl

end RustM4.Support
