import Proofs.M4.SourceScanPath

/-! No assumption that pending bodies have been removed from the
source. The final index needs just the readable entries of the log
and the actual alias table built during this same traversal. -/

namespace RustM4.SourceAdmission.Scan

open Aeneas.Std katlang_kernel RustM2 Structural Completion ParentGraph Admit.Walk
open Ownership (Aligned)

variable {g : graph.Graph} {d : Diagram} {r : Network} {s : Admit.Walk.Order}

private theorem listing {ps : List Part} {it} {found n}
    (plan : Plan g d r) (heads : Aligned s.heads) (inside : ps ⊆ r.nodes)
    (tail : Rest it ps) (ok : Bounded found n) (room : n + ps.length ≤ Usize.max) :
    ∃ t, admission.order.listed_loop it g s.before s.after s.duplicate s.members s.repeated
      s.heads s.active s.shared s.identities found = .ok t := by
  induction ps generalizing it found n with
  | nil =>
    exact ⟨found,by rw [admission.order.listed_loop,exhausted tail,bind_ok]; rfl⟩
  | cons p ps ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    obtain ⟨here,later⟩ := List.cons_subset.mp inside
    rw [List.length_cons] at room
    have read := (plan.arcs p here).1
    generalize r.children p = edges at read
    obtain ⟨out,next⟩ := ih later rest ok (by omega)
    rw [admission.order.listed_loop,get,bind_ok]
    cases read with
    | level hit => simp [plan.empty] at hit
    | @body i a ms body props _ =>
      have list := rest_start (alloc.vec.Vec.deref a.properties)
      rw [deref_val] at list
      obtain ⟨b,ask,_⟩ := heading_loop (HostRules.known_members props) list heads false
      have call : admission.order.Order.heading s g i = .ok b := by
        rw [admission.order.Order.heading,(Admit.body_iff ..).mpr body,bind_ok]
        simpa [core.slice.Slice.iter] using ask
      obtain ⟨_,u,put,held,_⟩ := ok.next i 0#usize (by omega)
      cases b
      · exact ⟨out,by simpa [call] using next⟩
      obtain ⟨t,run⟩ := ih later rest held (by omega)
      exact ⟨t,by simpa [call,put] using run⟩
    | expr | patterns | rows | head => exact ⟨out,by simpa using next⟩

theorem Plan.declarations (plan : Plan g d r) {root : Part}
    (here : root ∈ r.nodes) (depth : Below d root 300) :
    ∃ o, admission.order.declarations g root = .ok o := by
  have cap := plan.cap
  obtain ⟨s,make,tally,blank,_⟩ := initial g r
  obtain ⟨marks,new,track⟩ := first_marks r
  obtain ⟨u,init,empty⟩ := Stack.fresh Task
  obtain ⟨w,add,stack⟩ := Stack.push empty (.Enter root) (by simp; omega)
  have noEntries : s.after.val = [] := List.length_eq_zero_iff.mp blank
  have first : Running g r s [] [.Enter root] :=
    ⟨⟨by simp [tally.ids.before],tally.ids.bound,tally.heads,tally.members.valid,
      tally.members.size⟩,tally.shared,by simp [noEntries],by simp [blank,owed]⟩
  obtain ⟨z,run,heads,inside,len⟩ :=
    traversal plan track stack (.enter here .nil le_rfl) ⟨depth,trivial⟩ first
  obtain ⟨i,create,aligned,size,_⟩ := Ownership.empty Unit
  have small : Bounded i 0 := ⟨aligned,by simp [size]⟩
  have list := rest_start (alloc.vec.Vec.deref z.after)
  rw [deref_val] at list
  obtain ⟨a,finish⟩ := listing plan heads inside list small (by omega)
  have ready : admission.order.listed g z = .ok a := by
    simp only [admission.order.listed,create,bind_ok,core.slice.Slice.iter,finish]
  unfold Admit.Walk.visit at run
  exact ⟨{z with active := a},by simp [admission.order.declarations,admission.order.traverse,
    make,new,init,add,run,ready]⟩

end RustM4.SourceAdmission.Scan
