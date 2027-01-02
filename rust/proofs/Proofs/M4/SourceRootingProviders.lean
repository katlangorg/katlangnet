import Proofs.M4.SourceRootingMembers

/-! The providers of each vertex: another vertex of the component, or a parameter that stands in a stored
list. A vertex gets its edges only after they are paid for. -/

namespace RustM4.Configured.SourceRooting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing SourceReplaying

variable {g : graph.Graph} {ns : List Nat} {m o : budget.Meter} {d : signature.origins.Directory} {size : Nat}
  {ks : List signature.Key} {c : signature.origins.Component} {y : signature.System}

theorem at_runs {i : Usize} {x : signature.origins.Vertex} (read : c.nodes.val[i.val]? = some x) :
    signature.origins.Component.at c i = .ok x := by
  simp [signature.origins.Component.at,fetch,deref_val,read]

/-- A new vertex at a place replaces the edges of the old one. -/
theorem links_set (x : signature.origins.Vertex) {z : signature.origins.Vertex} : ∀ {xs : List signature.origins.Vertex}
    {i : Nat}, xs[i]? = some z → links (xs.set i x) + z.edges.val.length = links xs + x.edges.val.length
  | [], i, read => by simp at read
  | y::xs, 0, read => by
    simp only [List.getElem?_cons_zero,Option.some.injEq] at read
    subst read
    simp only [List.set_cons_zero,links,List.map_cons,List.sum_cons]; omega
  | y::xs, .succ i, read => by
    have := links_set x (xs := xs) (i := i) (by simpa using read)
    simp only [List.set_cons_succ,links,List.map_cons,List.sum_cons] at this ⊢
    omega

private theorem providers_loop (fit : Fit g y) (names : ∀ v ∈ g.patterns.val, Listed ns v.val) {i : scope.Index Usize}
    (table : Aligned i) (known : ∀ a n x, Entry i a n x → x.val < size) (e : Surveyed g o d) {n : graph.Name} :
    ∀ (zs : List signature.lists.Lift) (it : core.slice.iter.Iter signature.lists.Lift) (m : budget.Meter)
      (edges : alloc.vec.Vec signature.origins.Edge), Rest it zs → (∀ z ∈ zs, z.callee.val < g.bodies.val.length) →
      edges.val.length + zs.length ≤ Usize.max → (∀ e ∈ edges.val, Edged ns size e) →
      katlang_kernel.signature.origins.Component.providers_loop it i g d y m edges n
        ⦃ out u => (∀ e ∈ out.val, Edged ns size e) ∧ Later m u ⦄ := by
  intro zs
  induction zs with
  | nil =>
    intro it m edges rest _ _ good
    rw [katlang_kernel.signature.origins.Component.providers_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨good,.refl m⟩
  | cons z zs ih =>
    intro it m edges rest low room good
    simp only [List.length_cons] at room
    obtain ⟨j,next,rest'⟩ := more rest
    have here := low z List.mem_cons_self
    have later : ∀ x ∈ zs, x.callee.val < g.bodies.val.length := fun x mem => low x (List.mem_cons_of_mem _ mem)
    rw [katlang_kernel.signature.origins.Component.providers_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    refine WP.spec_bind (SourceChoosing.read_runs m 1#usize) ?_
    rintro ⟨b,m1⟩ ⟨more1,_⟩
    simp only [uncurry_apply_pair] at more1 ⊢
    have stay : katlang_kernel.signature.origins.Component.providers_loop j i g d y m1 edges n
        ⦃ out u => (∀ e ∈ out.val, Edged ns size e) ∧ Later m u ⦄ := by
      refine WP.spec_mono (ih j m1 edges rest' later (by omega) good) ?_
      rintro ⟨out,u⟩ ⟨a,b⟩
      exact ⟨a,more1.trans b⟩
    have add : ∀ x, Edged ns size x → (do
        let edges1 ← alloc.vec.Vec.push edges x
        katlang_kernel.signature.origins.Component.providers_loop j i g d y m1 edges1 n)
        ⦃ out u => (∀ e ∈ out.val, Edged ns size e) ∧ Later m u ⦄ := by
      intro x fine
      obtain ⟨w,push,eq⟩ := RustM2.push edges x (by omega)
      rw [push,bind_ok]
      refine WP.spec_mono (ih j m1 w rest' later (by rw [eq]; simp; omega) fun e mem => ?_) ?_
      · rw [eq,List.mem_append,List.mem_singleton] at mem
        exact mem.elim (good e) fun same => same ▸ fine
      · rintro ⟨out,u⟩ ⟨a,b⟩
        exact ⟨a,more1.trans b⟩
    split
    swap
    · exact stay
    refine WP.spec_bind (lookup_runs e z.list n) ?_
    intro o1 found
    cases o1 with
    | none => exact stay
    | some x =>
      have leaf : ∀ k : graph.Pattern → Result (alloc.vec.Vec signature.origins.Edge × budget.Meter),
          (∀ p, Leafy ns p → k p ⦃ out u => (∀ e ∈ out.val, Edged ns size e) ∧ Later m u ⦄) →
          (do let p ← katlang_kernel.signature.origins.Address.read x g; k p)
            ⦃ out u => (∀ e ∈ out.val, Edged ns size e) ∧ Later m u ⦄ :=
        fun k then' => WP.spec_bind (address_runs names (found x rfl)) then'
      refine WP.spec_bind (key_fit fit here) ?_
      intro o2 _
      cases o2 with
      | none => exact leaf _ fun p fine => add _ fine
      | some other =>
        obtain ⟨o3,run,exact⟩ := indexed table other n
        simp only
        rw [run,bind_ok]
        cases o3 with
        | none => exact leaf _ fun p fine => add _ fine
        | some v => exact add _ (known _ _ _ ((exact v).mp rfl))

/-- The providers of one vertex. -/
private theorem providers_runs (fit : Fit g y) (names : ∀ v ∈ g.patterns.val, Listed ns v.val) (e : Surveyed g o d)
    (w : Woven g m ns ks c) {i : Usize} (low : i.val < c.nodes.val.length) :
    katlang_kernel.signature.origins.Component.providers c g d y i m
      ⦃ out u => (∀ e ∈ out.val, Edged ns c.nodes.val.length e) ∧ Later m u ⦄ := by
  have read := List.getElem?_eq_getElem low
  have node := w.nodes _ (List.getElem_mem low)
  have member := (List.getElem?_eq_some_iff.mp node.member).1
  rw [← w.lifts] at member
  have lifts := List.getElem?_eq_getElem member
  unfold katlang_kernel.signature.origins.Component.providers
  rw [at_runs read,bind_ok,bind_ok]
  simp only [fetch,deref_val,lifts,bind_ok,core.slice.Slice.iter]
  generalize eq : c.lifts.val[c.nodes.val[i.val].member.val] = ls at *
  have v : (alloc.vec.Vec.deref ls).val = ls.val := Slice.from_val _ _
  have mem : ls ∈ c.lifts.val := List.mem_of_getElem? lifts
  exact providers_loop fit names w.table w.known e ls.val _ m _ (by rw [←v]; exact rest_start _) (w.callees ls mem)
    (by simp) (by simp)

private theorem link_loop (fit : Fit g y) (names : ∀ v ∈ g.patterns.val, Listed ns v.val) (e : Surveyed g o d) :
    ∀ (n : Nat) (c : signature.origins.Component) (m : budget.Meter) (i : Usize), c.nodes.val.length ≤ i.val + n →
      Woven g m ns ks c → katlang_kernel.signature.origins.Component.link_loop c g d y m i
        ⦃ a v l u => Woven g u ns ks ⟨a,v,l⟩ ∧ v.val.length = c.nodes.val.length ∧ Later m u ⦄ := by
  intro n
  induction n with
  | zero =>
    intro c m i less w
    have len : (alloc.vec.Vec.len c.nodes).val = c.nodes.val.length := by simp
    rw [katlang_kernel.signature.origins.Component.link_loop.eq_def]
    rw [ite_eq_right (fun low : i < alloc.vec.Vec.len c.nodes => by
      have : i.val < (alloc.vec.Vec.len c.nodes).val := low
      omega)]
    exact returns rfl ⟨w,rfl,.refl m⟩
  | succ n ih =>
    intro c m i less w
    have len : (alloc.vec.Vec.len c.nodes).val = c.nodes.val.length := by simp
    rw [katlang_kernel.signature.origins.Component.link_loop.eq_def]
    simp only
    split
    swap
    · exact returns rfl ⟨w,rfl,.refl m⟩
    rename_i low
    have low : i.val < c.nodes.val.length := by
      have : i.val < (alloc.vec.Vec.len c.nodes).val := low
      omega
    split
    swap
    · exact returns rfl ⟨w,rfl,.refl m⟩
    have top := c.nodes.property
    have one : (1#usize).val = 1 := rfl
    have inc : (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := RustM3.add_val _ _ (by omega)
    refine WP.spec_bind (providers_runs fit names e w low) ?_
    rintro ⟨edges,m1⟩ ⟨good,later1⟩
    simp only [uncurry_apply_pair] at good later1 ⊢
    refine WP.spec_bind (SourceChoosing.allocate_runs m1 (alloc.vec.Vec.len edges)) ?_
    rintro ⟨paid,m2⟩ ⟨later2,yes,_⟩
    simp only [uncurry_apply_pair] at later2 yes ⊢
    have later := later1.trans later2
    have size : (alloc.vec.Vec.len edges).val = edges.val.length := by simp
    have next := w.later (.refl g) later
    cases paid with
    | false =>
      simp only [Bool.false_eq_true,ite_false,bind_ok,uncurry_apply_pair,lift]
      refine WP.spec_mono (ih c m2 _ (by rw [inc]; omega) next) ?_
      rintro ⟨a,v,l,u⟩ ⟨x,z,b⟩
      exact ⟨x,z,later.trans b⟩
    | true =>
      obtain ⟨_,grown,cap⟩ := yes rfl
      have read := List.getElem?_eq_getElem low
      simp only [ite_true,lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held,read]
      have shape : ∀ x, (⟨c.nodes.slice.set_opt i (some x)⟩ : alloc.vec.Vec signature.origins.Vertex) =
        RustM3.write c.nodes i x := fun _ => rfl
      simp only [shape]
      have same : ∀ x, (RustM3.write c.nodes i x).val = c.nodes.val.set i.val x := fun x => RustM3.write_val ..
      have old := w.nodes _ (List.getElem_mem low)
      have made : Woven g m2 ns ks {c with nodes := RustM3.write c.nodes i {c.nodes.val[i.val] with edges := edges}} := by
        refine ⟨w.table,by simp only [same,List.length_set]; exact w.few,by simp only [same,List.length_set]; exact w.known,
          fun x mem => ?_,w.lifts,w.callees,?_,?_⟩
        · simp only [same,List.length_set] at mem ⊢
          rcases List.mem_or_eq_of_mem_set mem with mem | rfl
          · exact w.nodes x mem
          · exact ⟨old.place,old.member,good,old.resolved⟩
        · simp only [same,List.length_set]
          have := links_set {c.nodes.val[i.val] with edges := edges} read
          have := w.paid
          have := later1.storage
          simp only at *
          omega
        · simp only [same,List.length_set]
          have := links_set {c.nodes.val[i.val] with edges := edges} read
          have := w.paid
          have := w.most
          have := later1.storage
          rw [later.max_storage]
          rw [later1.max_storage] at cap
          simp only at *
          omega
      refine WP.spec_mono (ih _ m2 _ (by simp only [same,List.length_set]; rw [inc]; omega) made) ?_
      rintro ⟨a,v,l,u⟩ ⟨x,z,b⟩
      exact ⟨x,by simpa only [same,List.length_set] using z,later.trans b⟩

/-- **The providers of a group.** Every edge leads to a vertex of the component, or it carries a parameter that may
stand in a stored list. All edges are paid for. -/
theorem source_providers_linked (fit : Fit g y) (names : ∀ v ∈ g.patterns.val, Listed ns v.val) (e : Surveyed g o d)
    (w : Woven g m ns ks c) : katlang_kernel.signature.origins.Component.link c g d y m
      ⦃ b u => Woven g u ns ks b ∧ b.nodes.val.length = c.nodes.val.length ∧ Later m u ⦄ := by
  unfold katlang_kernel.signature.origins.Component.link
  refine WP.spec_bind (link_loop fit names e c.nodes.val.length c m 0#usize (by omega) w) ?_
  rintro ⟨a,v,l,u⟩ ⟨x,z,b⟩
  exact returns rfl ⟨x,z,b⟩

end RustM4.Configured.SourceRooting
