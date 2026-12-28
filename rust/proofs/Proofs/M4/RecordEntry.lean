import Proofs.M4.AppendLevel
import Proofs.M4.AliasScopes

/-! There is exactly one outstanding continuation per first visit
without a postorder entry. This accounting includes non-body nodes. -/

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

variable {g : graph.Graph} {d : Network} {xs : List Part} {s : Order} {p : Part}
    {w : Work} {todo : List Task}

theorem insert_task (table : Table g d) (t : Tally g d xs s)
    (one : (xs ++ [p]).Nodup) (inside : xs ++ [p] ⊆ d.nodes)
    (stack : Stack w todo) (size : todo.length+s.after.val.length = xs.length) :
    ∃ r y, admission.order.enter g s p w false = .ok (r,y) ∧
      Tally g d (xs ++ [p]) r ∧ Stack y (.More p 0#usize::todo) ∧ r.after = s.after ∧ r.shared = s.shared := by
  have bound := one.length_le_of_subset inside
  have cap := table.space.parts
  simp only [List.length_append,List.length_singleton] at bound
  have room : xs.length+s.after.val.length < Usize.max := by omega
  obtain ⟨y,put,jobs⟩ := Stack.push stack (.More p 0#usize) (by omega)
  cases p with
  | Body i =>
    obtain ⟨a,r,read,active,record,ok,eq,marks⟩ := body_entry table t one inside room
    exact ⟨r,y,by simp [admission.order.enter,read,active,record,put],ok,jobs,eq,marks⟩
  | Level k =>
    obtain ⟨l,r,read,record,ok,eq,marks⟩ := level_entry table t one inside room
    exact ⟨r,y,by simp [admission.order.enter,read,record,put],ok,jobs,eq,marks⟩
  | _ => exact ⟨s,y,by simp [admission.order.enter,put],t.skip rfl rfl,jobs,rfl,rfl⟩

inductive Dispatch (d : Network) (seen : List Part) (s : Order) : List Task → List Part → Nat → Prop where
  | inspect {xs ps n} : Agenda d xs ps n → xs.length + s.after.val.length = seen.length →
    Dispatch d seen s xs ps n
  | enter {xs ps n p} : p ∈ d.nodes → Agenda d xs ps n →
    xs.length + s.after.val.length = seen.length →
    Dispatch d seen s (.Enter p :: xs) (p::ps) (n+1)

end RustM4.Admit.Walk
