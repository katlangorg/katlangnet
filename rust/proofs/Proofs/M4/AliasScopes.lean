import Proofs.M4.RetainEnd

/-! After the walk every alias head is known. A level is listed exactly
if it declares one of them. -/

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

variable {g : graph.Graph} {d : Network} {xs : List Part} {s : Order}

theorem heading_loop {ms : List graph.Member} (known : ∀ m ∈ ms, ∃ p, g.members.val[m.val]? = some p)
    {it : Iter graph.Member} (tail : Rest it ms) (heads : Aligned s.heads) (found : Bool) :
    ∃ b, admission.order.Order.heading_loop it s g found = .ok b ∧
      (b = true ↔ found = true ∨
        ∃ n, Entry s.heads n 0#usize () ∧ (HostRules.leading g ms n).isSome = true) := by
  induction ms generalizing it found with
  | nil =>
    exact ⟨found,by rw [admission.order.Order.heading_loop,exhausted tail,bind_ok];rfl,
      by simp [HostRules.leading]⟩
  | cons m ms ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    obtain ⟨p,hit⟩ := known m List.mem_cons_self
    have later := fun x h => known x (List.mem_cons_of_mem _ h)
    have split (n : graph.Name) : (HostRules.leading g (m::ms) n).isSome = true ↔
        p.name = n ∨ (HostRules.leading g ms n).isSome = true := by
      by_cases eq : p.name = n <;> simp [HostRules.leading,hit,eq]
    rw [admission.order.Order.heading_loop,get,bind_ok]
    cases found with
    | true =>
      obtain ⟨b,run,eq⟩ := ih later rest true
      exact ⟨b,run,by simpa using eq⟩
    | false =>
      obtain ⟨x,look,exact'⟩ := indexed heads p.name 0#usize
      obtain ⟨b,run,eq⟩ := ih later rest (core.option.Option.is_some x)
      have test : core.option.Option.is_some x = true ↔ Entry s.heads p.name 0#usize () := by
        rw [←exact' ()]
        cases x <;> simp [core.option.Option.is_some]
      refine ⟨b,by simp only [uncurry_apply_pair,Bool.false_eq_true,↓reduceIte,
        (property_iff ..).mpr hit,bind_ok,look,run],?_⟩
      rw [eq,test]
      constructor
      · rintro (h|⟨n,h,some⟩)
        · exact .inr ⟨p.name,h,(split _).mpr (.inl rfl)⟩
        · exact .inr ⟨n,h,(split _).mpr (.inr some)⟩
      · rintro (h|⟨n,h,some⟩)
        · cases h
        · rcases (split _).mp some with rfl|some
          · exact .inl h
          · exact .inr ⟨n,h,some⟩

/-- A stored part declares the start of some alias target. -/
def Leading (g : graph.Graph) (heads : scope.Index Unit) (p : Part) (i : graph.Instance) : Prop :=
  stored g p = some i ∧ ∃ n, Entry heads n 0#usize () ∧ (HostRules.declared g i n).isSome = true

theorem listed_loop (table : Table g d) (heads : Aligned s.heads) {ps : List Part}
    (inside : ps ⊆ d.nodes) {it : Iter Part} (tail : Rest it ps) {found : scope.Index Unit} {n : Nat}
    (ok : Bounded found n) (room : n + ps.length ≤ Usize.max) :
    ∃ r, admission.order.listed_loop it g s.before s.after s.duplicate s.members s.repeated s.heads
        s.active s.shared s.identities found = .ok r ∧ Aligned r ∧
      ∀ i, Entry r i 0#usize () ↔ Entry found i 0#usize () ∨ ∃ p ∈ ps, Leading g s.heads p i := by
  induction ps generalizing it found n with
  | nil =>
    exact ⟨found,by rw [admission.order.listed_loop,exhausted tail,bind_ok];rfl,ok.ok,by simp⟩
  | cons p ps ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    have here := inside List.mem_cons_self
    have later : ps ⊆ d.nodes := fun _ h => inside (List.mem_cons_of_mem _ h)
    simp only [List.length_cons] at room
    have pass (no : stored g p = none)
        (step : admission.order.listed_loop it g s.before s.after s.duplicate s.members s.repeated
          s.heads s.active s.shared s.identities found =
          admission.order.listed_loop j g s.before s.after s.duplicate s.members s.repeated
          s.heads s.active s.shared s.identities found) :
        ∃ r, admission.order.listed_loop it g s.before s.after s.duplicate s.members s.repeated
          s.heads s.active s.shared s.identities found = .ok r ∧ Aligned r ∧
        ∀ i, Entry r i 0#usize () ↔ Entry found i 0#usize () ∨ ∃ q ∈ p::ps, Leading g s.heads q i := by
      obtain ⟨r,run,good,all⟩ := ih later rest ok (by omega)
      refine ⟨r,step.trans run,good,fun i => ?_⟩
      rw [all]
      constructor
      · rintro (h|⟨q,mem,h⟩)
        · exact .inl h
        · exact .inr ⟨q,List.mem_cons_of_mem _ mem,h⟩
      · rintro (h|⟨q,mem,h⟩)
        · exact .inl h
        · rcases List.mem_cons.mp mem with rfl|mem
          · rw [Leading,no] at h
            cases h.1
          · exact .inr ⟨q,mem,h⟩
    have judge {i : graph.Instance} {a : graph.Algorithm} {ms : List Arc}
        (id : stored g p = some i) (body : g.bodies.val[i.val]? = some a)
        (props : List.Forall₂ (memberEdge g) a.properties.val ms)
        (step : ∀ b x next, admission.order.Order.heading s g i = .ok b →
          scope.Index.insert found i 0#usize () = .ok (x,next) →
          admission.order.listed_loop it g s.before s.after s.duplicate s.members s.repeated
            s.heads s.active s.shared s.identities found =
          if b then admission.order.listed_loop j g s.before s.after s.duplicate s.members s.repeated
            s.heads s.active s.shared s.identities next
          else admission.order.listed_loop j g s.before s.after s.duplicate s.members s.repeated
            s.heads s.active s.shared s.identities found) :
        ∃ r, admission.order.listed_loop it g s.before s.after s.duplicate s.members s.repeated
          s.heads s.active s.shared s.identities found = .ok r ∧ Aligned r ∧
        ∀ i, Entry r i 0#usize () ↔ Entry found i 0#usize () ∨ ∃ q ∈ p::ps, Leading g s.heads q i := by
      have live := table.direct _ (List.mem_of_getElem? body)
      have known := HostRules.known_members props
      have list := rest_start (alloc.vec.Vec.deref a.properties)
      rw [deref_val] at list
      obtain ⟨b,ask,test⟩ := heading_loop known list heads false
      have call : admission.order.Order.heading s g i = .ok b := by
        rw [admission.order.Order.heading,(body_iff ..).mpr body,bind_ok]
        simpa [core.slice.Slice.iter] using ask
      have lead : b = true ↔ Leading g s.heads p i := by
        rw [test,Leading,id]
        simp only [Bool.false_eq_true,false_or,true_and]
        refine exists_congr fun n => and_congr Iff.rfl ?_
        rcases HostRules.leading_declared body live known n with ⟨x,y⟩|⟨m,q,x,_,_,y⟩ <;> simp [x,y]
      have sole {k : graph.Instance} : Leading g s.heads p k → k = i := by
        rintro ⟨at',_⟩
        rw [id] at at'
        exact (Option.some.inj at').symm
      obtain ⟨_,t,put,more,_,write⟩ := ok.next i 0#usize (by omega)
      have go := step _ _ _ call put
      cases b with
      | false =>
        obtain ⟨r,run,good,all⟩ := ih later rest ok (by omega)
        refine ⟨r,go.trans (by simpa using run),good,fun k => ?_⟩
        rw [all]
        constructor
        · rintro (h|⟨q,mem,h⟩)
          · exact .inl h
          · exact .inr ⟨q,List.mem_cons_of_mem _ mem,h⟩
        · rintro (h|⟨q,mem,h⟩)
          · exact .inl h
          · rcases List.mem_cons.mp mem with rfl|mem
            · have eq := sole h
              subst eq
              cases lead.mpr h
            · exact .inr ⟨q,mem,h⟩
      | true =>
        obtain ⟨r,run,good,all⟩ := ih later rest more (by omega)
        refine ⟨r,go.trans (by simpa using run),good,fun k => ?_⟩
        rw [all,write]
        constructor
        · rintro ((h|⟨rfl,_⟩)|⟨q,mem,h⟩)
          · exact .inl h
          · exact .inr ⟨p,List.mem_cons_self,lead.mp rfl⟩
          · exact .inr ⟨q,List.mem_cons_of_mem _ mem,h⟩
        · rintro (h|⟨q,mem,h⟩)
          · exact .inl (.inl h)
          · rcases List.mem_cons.mp mem with rfl|mem
            · exact .inl (.inr ⟨sole h,rfl⟩)
            · exact .inr ⟨q,mem,h⟩
    have read := table.read p here
    generalize d.children p = cs at read
    cases read with
    | @body i a ms found' props _ =>
      refine judge (i := i) rfl found' props ?_
      intro b x next call put
      rw [admission.order.listed_loop,get,bind_ok,uncurry_apply_pair]
      simp only [bind_ok,call]
      cases b <;> simp [put]
    | @level q v a ms lookup found' props _ =>
      refine judge (i := v.view) (by simp [stored,lookup]) found' props ?_
      have level : graph.Graph.level g q = .ok v := by simp [graph.Graph.level,fetch,lookup]
      intro b x next call put
      rw [admission.order.listed_loop,get,bind_ok,uncurry_apply_pair]
      simp only [level,bind_ok,call]
      cases b <;> simp [put]
    | expr | rows | patterns | head =>
      refine pass rfl ?_
      rw [admission.order.listed_loop,get,bind_ok,uncurry_apply_pair]
      simp only [bind_ok]

theorem finalize (table : Table g d) (t : Tally g d xs s) (inside : s.after.val ⊆ d.nodes)
    (one : s.after.val.Nodup) :
    ∃ r, admission.order.listed g s = .ok r ∧ Aligned r ∧
      ∀ i, Entry r i 0#usize () ↔ ∃ p ∈ s.after.val, Leading g s.heads p i := by
  obtain ⟨i,make,ok,len,blank⟩ := empty Unit
  have count := one.length_le_of_subset inside
  have space := table.space.parts
  have start : Bounded i 0 := ⟨ok,by simp [len]⟩
  have list := rest_start (alloc.vec.Vec.deref s.after)
  rw [deref_val] at list
  obtain ⟨r,run,good,all⟩ := listed_loop table t.heads.ok inside list start (by omega)
  refine ⟨r,?_,good,fun k => ?_⟩
  · simp only [admission.order.listed,make,bind_ok,core.slice.Slice.iter,run]
  · rw [all]
    constructor
    · rintro (h|h)
      · exact nomatch (blank _ _ ()).mpr h
      · exact h
    · exact .inr

end RustM4.Admit.Walk
