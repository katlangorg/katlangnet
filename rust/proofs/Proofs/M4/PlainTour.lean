import Proofs.M4.PlainCount

namespace RustM4.HostRules.Plain

open Aeneas.Std katlang_kernel Structural ParentGraph
open Admit.Walk (Table)
open scoped Classical

variable {g : graph.Graph} {d : Network} {root : Part} {seen ps out : List Part}
  {xs : List PendingPart} {n : Nat}

theorem charges (table : Table g d) (parts : ∀ p ∈ out, simple p) (all : Tour d [] [root] out)
    (walk : Tour d seen ps out) (arrival : InFlow d root seen ps) (stack : State d xs ps n)
    (fuel : Nat) (eq : fuel + total d seen = n + total d out) :
    ∃ bs, Charges d root seen xs bs ∧ bs.length = fuel + 1 ∧
      bs.count true + seen.countP (fun p => decide (Multiple d root p)) =
        out.countP (fun p => decide (Multiple d root p)) := by
  induction fuel using Nat.strong_induction_on generalizing seen xs ps n with
  | ind fuel ih =>
    have le := total_le walk
    cases stack with
    | @entering xs ps n p here kind rest =>
      cases walk with
      | skip old tail =>
        obtain ⟨bs,plan,len,paid⟩ := ih (fuel-1) (by omega) tail arrival.dropped
          (.scanning rest) (by omega)
        exact ⟨_,.reuse kind old (arrival.multiple old tail all) plan,
          by simp [len]; omega,by simpa using paid⟩
      | enter fresh tail =>
        have zero : pending d p 0#usize = destinations d p := by simp [pending,destinations]
        have next := State.scanning (Pending.more (k := 0#usize) here kind rest)
        rw [zero] at next
        obtain ⟨bs,plan,len,paid⟩ := ih (fuel-1) (by omega) tail arrival.opened next
          (by rw [total_add]; omega)
        refine ⟨_,.visit (b := decide (Multiple d root p)) kind fresh (by simp) plan,
          by simp [len]; omega,?_⟩
        by_cases hit : Multiple d root p <;>
          simp [List.countP_append,hit] at paid ⊢ <;> omega
    | scanning agenda =>
      cases agenda with
      | nil =>
        cases walk
        exact ⟨_,.endAt,by simp; omega,by simp⟩
      | @more xs ps n p k here kind rest =>
        cases edge : (d.children p)[k.val]? with
        | none =>
          have last := List.getElem?_eq_none_iff.mp edge
          have nil : pending d p k = [] := by simp [pending,List.drop_eq_nil_of_le last]
          rw [nil,List.nil_append] at walk arrival
          unfold remaining at eq
          obtain ⟨bs,plan,len,paid⟩ := ih (fuel-1) (by omega) walk arrival (.scanning rest) (by omega)
          exact ⟨_,.close edge plan,by simp [len]; omega,by simpa using paid⟩
        | some a =>
          obtain ⟨step,next,lt⟩ := further edge (table.bounded _ here)
          have head : pending d p k = a.part :: pending d p (inc k) := by
            simp only [pending,next,List.map_cons]
          rw [head,List.cons_append] at walk arrival
          have mem := List.mem_of_getElem? edge
          have simpleChild := parts a.part (walk.pending List.mem_cons_self)
          have state := State.entering (table.closed _ here _ mem) simpleChild
            (Pending.more (k := inc k) here kind rest)
          unfold remaining at eq
          obtain ⟨bs,plan,len,paid⟩ := ih (fuel-1) (by omega) walk arrival state
            (by unfold remaining; omega)
          exact ⟨_,.next kind edge step plan,by simp [len]; omega,by simpa using paid⟩

theorem initial (table : Table g d) (parts : ∀ p ∈ out, simple p)
    (here : root ∈ d.nodes) (plain : simple root) (all : Tour d [] [root] out) :
    ∃ bs, Charges d root [] [.enter root] bs ∧ bs.length = total d out + 2 ∧
      bs.count true = out.countP (fun p => decide (Multiple d root p)) := by
  obtain ⟨bs,plan,len,paid⟩ := charges table parts all all (.first d root)
    (.entering here plain .nil) (total d out + 1) (by simp [total]; omega)
  exact ⟨bs,plan,len,by simpa using paid⟩

end RustM4.HostRules.Plain
