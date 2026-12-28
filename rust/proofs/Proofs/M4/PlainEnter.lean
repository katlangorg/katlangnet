import Proofs.M4.PlainStack

namespace RustM4.HostRules.Short

open Aeneas.Std katlang_kernel RustM2 Structural ParentGraph
open Admit.Walk (Table Surveyed)

variable {v : Validation} {s : admission.order.Order}
  {g : graph.Graph} {d : Network} {root p : Part} {xs : List PendingPart}
  {seen : List Part} {bit : Bool} {bs : List Bool}

abbrev Runs (g : graph.Graph) (s : admission.order.Order) (d : Network) (root : Part)
    (seen : List Part) (xs : List PendingPart) (bs : List Bool) :=
  ∀ v, Ready d root seen v → Stack v.todo (xs.map task) → Width d seen xs →
    Ends g s v (forecast v.clock bs)

theorem Ready.move (h : Ready d root seen v) (t : walk.Pending Job) :
    Ready d root seen {v with todo := t} :=
  ⟨h.blank,h.memo,h.calm,h.cancel,h.saved⟩

theorem enter (table : Table g d) (sv : Surveyed g d root s) (plain : simple p)
    (flag : bit = true ↔ Multiple d root p ∧ p ∉ seen) (old : p ∈ seen → Multiple d root p)
    (reuse : p ∈ seen → Runs g s d root seen xs bs)
    (visit : p ∉ seen → Runs g s d root (seen ++ [p]) (.more p 0#usize::xs) bs) :
    Runs g s d root seen (.enter p::xs) (bit::bs) := by
  intro v ready stack width
  refine tick ready bit bs ?_
  intro m bill live next
  obtain ⟨t,take,tail⟩ := Stack.pop (xs := xs.map task) (x := task (.enter p)) stack
  let u := {v with clock := m,todo := t}
  obtain ⟨b,c,w,hit,price,steps⟩ := lookup (v := u) sv (next.move t) live flag old bs
  let z := {u with visited := c,clock := w}
  rw [← price]
  rcases steps with ⟨rfl,prior⟩|⟨rfl,fresh,ok⟩
  · have step : admission.validation.Validation.enter u g s ⟨p,0#usize,none,0#usize⟩ = .ok z := by
      cases p <;> simp [simple] at plain
      all_goals simp [admission.validation.Validation.enter,hit,z]
    unfold Ends
    rw [step_enter ready.calm bill take step]
    rcases prior with fail|⟨mem,valid⟩
    · exact stopped (v := z) ready.calm fail _
    exact reuse mem z valid tail width.tail
  have room := width.room table
  obtain ⟨q,push,new⟩ := Stack.push tail (task (.more p 0#usize)) (by simp;omega)
  have step : admission.validation.Validation.enter u g s ⟨p,0#usize,none,0#usize⟩ =
      .ok {z with todo := q} := by
    cases p <;> simp [simple] at plain
    all_goals simp [admission.validation.Validation.enter,hit,task] at push ⊢
    all_goals rw [push,bind_ok]
  unfold Ends
  rw [step_enter ready.calm bill take step]
  exact visit fresh _ (ok.move q) new (width.fresh fresh)

end RustM4.HostRules.Short
