import Proofs.M4.PlainEnter

namespace RustM4.HostRules.Short

open Aeneas.Std katlang_kernel RustM2 Structural ParentGraph
open Admit.Walk (Table Surveyed)

variable {s : admission.order.Order} {g : graph.Graph} {d : Network} {root : Part}
  {xs : List PendingPart} {seen : List Part} {bs : List Bool}

theorem run (table : Table g d) (sv : Surveyed g d root s) (trace : Charges d root seen xs bs) :
    Runs g s d root seen xs bs := by
  induction trace with
  | endAt =>
    intro v ready stack _
    refine tick ready false [] ?_
    intro m bill live _
    refine ⟨(m,none),?_,?_⟩
    · rw [admission.validation.check_loop]
      simp [ready.calm,core.option.Option.is_none,bill,Stack.nil stack]
    simp [answer,due,forecast,live,debit]
  | reuse plain old shared _ ih =>
    exact enter table sv plain (by simp [old]) (fun _ => shared)
      (fun _ => ih) (fun new => (new old).elim)
  | visit plain fresh flag _ ih =>
    exact enter table sv plain (by simpa [fresh] using flag) (fun h => (fresh h).elim)
      (fun h => (fresh h).elim) (fun _ => ih)
  | @close seen p xs bs j endAt _ ih =>
    intro v ready stack width
    refine tick ready false bs ?_
    intro m bill _ next
    obtain ⟨t,take,tail⟩ := Stack.pop (xs := xs.map task) (x := task (.more p j)) stack
    have kids := table.read p (width.valid _ List.mem_cons_self)
    unfold Ends
    rw [step_more ready.calm bill take (next_end kids endAt)]
    exact ih _ (next.move t) tail width.tail
  | @next seen p xs bs e j k plain edge inc _ ih =>
    intro v ready stack width
    refine tick ready false bs ?_
    intro m bill _ next
    obtain ⟨t,take,tail⟩ := Stack.pop (xs := xs.map task) (x := task (.more p j)) stack
    have room := width.room table
    have kids := table.read p (width.valid _ List.mem_cons_self)
    let u := {v with clock := m,todo := t}
    have owner : Owner g p [] := by cases p <;> simp [simple,Owner] at plain ⊢
    obtain ⟨label,q,step,new,tag⟩ :=
      next_child (y := ⟨p,0#usize,none,j⟩) (v := u) kids owner .none edge tail
        (by simp;omega)
    have same : core.num.Usize.saturating_add j 1#usize = k := by
      have lim : k.val ≤ Usize.max := by scalar_tac
      rw [eqval]
      simp [saturated]
      omega
    have title : titled [] none e.part j.val = none := by cases e.part <;> cases j.val <;> rfl
    rw [title] at tag
    cases tag
    rw [same] at new
    unfold Ends
    rw [step_more ready.calm bill take step]
    exact ih _ (next.move q) new (width.descend table edge)

end RustM4.HostRules.Short
