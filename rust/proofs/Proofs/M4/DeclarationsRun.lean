import Proofs.M4.DeclarationTour

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

/-- What the finished walk knows about the submission. -/
structure Surveyed (g : graph.Graph) (d : Network) (root : Part) (s : Order) : Prop where
  active : Aligned s.active
  listed : ∀ i, Entry s.active i 0#usize () ↔ HostRules.Listed g d root i
  members : Aligned s.members
  names : ∀ i, HostRules.Submitted g d root i → HostRules.Declares g s.members i
  shared : ∃ repeated, Tracked d s.shared repeated
  multiple : ∀ q, Marked s.shared q ↔ Multiple d root q
  finished : Finishes d s.after.val
  reached : ∀ p, p ∈ s.after.val ↔ Reached d root p

theorem survey {g : graph.Graph} {d : Network} {root : Part}
    (table : Table g d) (here : root ∈ d.nodes) :
    ∃ s, admission.order.declarations g root = .ok s ∧ Sequence g d root s ∧ Surveyed g d root s := by
  have cap := table.space.parts
  obtain ⟨s,make,log,blank,clear⟩ := initial g d
  obtain ⟨i,new,track⟩ := first_marks d
  obtain ⟨v,start,empty⟩ := Stack.fresh Task
  obtain ⟨w,add,stack⟩ := Stack.push empty (.Enter root) (by simp;omega)
  obtain ⟨a,_,safe⟩ := table.below
  have emptyAfter : s.after.val = [] := List.length_eq_zero_iff.mp blank
  obtain ⟨z,out,run,walk,one,counts,final,ordered,same⟩ :=
    declaration_tour table safe track log stack (.enter here .nil (by simp [blank]))
      (by rw [emptyAfter]; exact .empty _ _ _)
  have reached (p : Part) : p ∈ z.after.val ↔ Reached d root p :=
    same.mem_iff.symm.trans (walk.exact p)
  have inside : z.after.val ⊆ d.nodes := by
    have stay : ∀ p, Reached d root p → p ∈ d.nodes := by
      intro p hit
      induction hit with
      | here => exact here
      | next _ step ih =>
        obtain ⟨e,edge,rfl⟩ := List.mem_map.mp step
        exact table.closed _ ih e edge
    exact fun p mem => stay p ((reached p).mp mem)
  obtain ⟨act,finish,good,list⟩ := finalize table final inside (same.nodup_iff.mp one)
  have shown (i : graph.Instance) : HostRules.Submitted g d root i ↔ ∃ p ∈ out, stored g p = some i :=
    exists_congr fun p => and_congr (walk.exact p).symm Iff.rfl
  unfold visit at run
  refine ⟨{z with active := act},by simp [admission.order.declarations,admission.order.traverse,make,new,
    start,add,run,finish],⟨⟨out,walk,one,⟨final.ids.before,final.ids.collision,final.members.first⟩⟩,ordered,?_⟩,
    ⟨good,fun i => ?_,final.members.valid,?_,final.shared,counts.exact walk clear,ordered,reached⟩⟩
  · intro xs h
    rw [h.unique walk]
    exact same
  · change Entry act i 0#usize () ↔ _
    rw [list]
    constructor
    · rintro ⟨p,mem,id,n,head,decl⟩
      obtain ⟨q,there,j,t,at',tar,lead⟩ := (final.holds.heads n).mp head
      exact ⟨⟨p,(reached p).mp mem,id⟩,j,t,n,(shown j).mpr ⟨q,there,at'⟩,tar,lead,decl⟩
    · rintro ⟨⟨p,hit,id⟩,j,t,n,from',tar,lead,decl⟩
      obtain ⟨q,there,at'⟩ := (shown j).mp from'
      exact ⟨p,(reached p).mpr hit,id,n,(final.holds.heads n).mpr ⟨q,there,j,t,at',tar,lead⟩,decl⟩
  · intro i from'
    obtain ⟨p,mem,id⟩ := (shown i).mp from'
    exact final.holds.names p mem i id

theorem declarations {g : graph.Graph} {d : Network} {root : Part}
    (table : Table g d) (here : root ∈ d.nodes) :
    ∃ s, admission.order.declarations g root = .ok s ∧ Sequence g d root s := by
  obtain ⟨s,run,ok,_⟩ := survey table here
  exact ⟨s,run,ok⟩

theorem unique {g : graph.Graph} {d : Network} {root : Part} {s : Order}
    (sequence : Sequence g d root s) {xs} (tour : Tour d [] [root] xs) :
    xs.Nodup ∧ ResultOf g xs s := by
  obtain ⟨ys,other,one,r⟩ := sequence.visit
  cases tour.unique other
  exact ⟨one,r⟩

end RustM4.Admit.Walk
