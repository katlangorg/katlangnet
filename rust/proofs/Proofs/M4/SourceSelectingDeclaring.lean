import Proofs.M4.SourceSelectingRegistering

/-! The registration of all bodies. The units of the operation name the new
equations, each at most once. -/

namespace RustM4.Configured.SourceSelecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing

variable {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map} {R : graph.Node → Prop}
  {y z z' : signature.System} {h' : graph.Graph} {L N : Nat} {i : graph.Instance} {xs : List graph.Instance}

/-- The keys of all units. -/
def named (v : alloc.vec.Vec (alloc.vec.Vec Key)) : List Key := (v.val.map fun v => v.val).flatten

/-- The bodies `xs` have been registered. Their new equations follow the old ones, and the units got
new equations only, each at most once. -/
private structure Declared (g : graph.Graph) (y : signature.System) (L N : Nat) (xs : List graph.Instance)
    (z : signature.System) (h : graph.Graph) : Prop where
  adds : Adds g h
  shelf : Shelf h L N
  lists : h.patterns.val.length ≤ g.patterns.val.length + xs.length
  fit : Fit h z
  sole : Inferring h z
  still : z = {y with
    signatures := z.signatures, equations := z.equations, conflicts := z.conflicts, units := z.units}
  count : z.units.val.length = y.units.val.length
  made : ∃ es, z.equations.val = y.equations.val ++ es ∧ (es.map fun e => e.owner).Sublist xs ∧
    ∀ e ∈ es, e.reads.val = []
  named : ∃ ks : List Key, (named z.units).Perm (named y.units ++ ks) ∧ ks.Nodup ∧
    ∀ k ∈ ks, y.equations.val.length ≤ k.val ∧ k.val < z.equations.val.length

private theorem Registered.more (r : Registered g y L N i z h) {v : alloc.vec.Vec (alloc.vec.Vec Key)} {ks : List Key}
    (count : v.val.length = y.units.val.length) (perm : (SourceSelecting.named v).Perm (SourceSelecting.named y.units ++ ks))
    (once : ks.Nodup)
    (last : ∀ k ∈ ks, k.val = y.equations.val.length ∧ y.equations.val.length < z.equations.val.length)
    (d : Declared h {z with units := v} L N xs z' h') : Declared g y L N (i::xs) z' h' := by
  have still := d.still
  have first := r.still
  have lists := d.lists
  have lists' := r.lists
  obtain ⟨es,eq,sub,empty⟩ := d.made
  obtain ⟨ls,perm',once',fresh⟩ := d.named
  change z'.equations.val = z.equations.val ++ es at eq
  change (SourceSelecting.named z'.units).Perm (SourceSelecting.named v ++ ls) at perm'
  change ∀ k ∈ ls, z.equations.val.length ≤ k.val ∧ k.val < z'.equations.val.length at fresh
  have grown : z'.equations.val.length = z.equations.val.length + es.length := by rw [eq,List.length_append]
  refine ⟨r.adds.trans d.adds,d.shelf,by simp only [List.length_cons]; omega,d.fit,d.sole,?_,d.count.trans count,?_,
    ks ++ ls,?_,?_,?_⟩
  · rw [still,first]
  · rcases r.made with ⟨same,_⟩ | ⟨e,more,own,reads,_⟩
    · exact ⟨es,by rw [eq,same],sub.cons _,empty⟩
    · refine ⟨e::es,by rw [eq,more,List.append_assoc]; rfl,?_,?_⟩
      · rw [List.map_cons,own]; exact sub.cons_cons _
      · intro q mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact reads
        · exact empty q mem
  · refine perm'.trans ?_
    rw [←List.append_assoc]
    exact perm.append_right ls
  · refine List.nodup_append.mpr ⟨once,once',?_⟩
    intro a ha b hb eq
    subst eq
    have := last a ha
    have := fresh a hb
    omega
  · intro k mem
    have le : y.equations.val.length ≤ z.equations.val.length := by
      rcases r.made with ⟨same,_⟩ | ⟨e,more,_⟩
      · rw [same]
      · rw [more]; simp
    rcases List.mem_append.mp mem with mem | mem
    · have := last k mem; omega
    · have := fresh k mem; omega

private theorem declare_loop0_runs : ∀ (xs : List graph.Instance) (it : Iter graph.Instance)
    (v : alloc.vec.Vec (alloc.vec.Vec Key)), Rest it xs → v.val.length + xs.length ≤ Usize.max →
      signature.equations.System.declare_loop0 it v ⦃ w =>
        w.val = v.val ++ List.replicate xs.length (alloc.vec.Vec.new Key) ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it v rest _
    rw [signature.equations.System.declare_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl (by simp)
  | cons x xs ih =>
    intro it v rest room
    obtain ⟨j,next,tail⟩ := more rest
    simp only [List.length_cons] at room
    rw [signature.equations.System.declare_loop0.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨w,push,grown⟩ := RustM2.push v (alloc.vec.Vec.new Key) (by omega)
    rw [push,bind_ok]
    refine WP.spec_mono (ih j w tail (by rw [grown]; simp; omega)) fun u eq => ?_
    rw [eq,grown,List.append_assoc,List.length_cons,List.replicate_succ]
    rfl

private theorem declare_loop1_runs : ∀ (xs : List graph.Instance) (it : Iter graph.Instance) (y : signature.System)
    (g : graph.Graph), Rest it xs → World g s f t R → Firm g → Counted g → Fit g y → Inferring g y → Shelf g L N →
      (∀ i ∈ xs, i.val < g.bodies.val.length) → y.equations.val.length + xs.length ≤ Usize.max →
      g.patterns.val.length + xs.length ≤ Usize.max → y.conflicts.val.length + xs.length ≤ Usize.max →
      (∀ v ∈ y.units.val, v.val.length + xs.length ≤ Usize.max) →
      signature.equations.System.declare_loop1 it y g s.levels s.order s.earlier s.start s.regions s.unused s.sites
        s.properties s.captures s.inferred s.excluded s.indexed s.module_reads f
        ⦃ z h => Declared g y L N xs z h ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it y g rest _ _ _ fit sole shelf _ _ _ _ _
    rw [signature.equations.System.declare_loop1.eq_def,exhausted rest,bind_ok]
    exact returns (x := (y,g)) rfl ⟨.refl g,shelf,by simp,fit,sole,rfl,rfl,⟨[],by simp,by simp,by simp⟩,
      [],by simp,by simp,by simp⟩
  | cons i xs ih =>
    intro it y g rest w firm counted fit sole shelf stored equations patterns conflicts small
    obtain ⟨j,next,tail⟩ := more rest
    simp only [List.length_cons] at equations patterns conflicts small
    have low := stored i (by simp)
    rw [signature.equations.System.declare_loop1.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    step with register_runs w firm counted fit sole shelf low (by omega) (by omega) (by omega) as ⟨z,h,r⟩
    have bodies : h.bodies = g.bodies := by rw [r.adds.program]
    have units : z.units = y.units := by rw [r.still]
    have count : z.equations.val.length ≤ y.equations.val.length + 1 := by
      rcases r.made with ⟨same,_⟩ | ⟨e,more,_⟩
      · rw [same]; omega
      · rw [more]; simp
    have lists := r.lists
    have notes := r.conflicts
    have onward : ∀ (v : alloc.vec.Vec (alloc.vec.Vec Key)) (ks : List Key), v.val.length = y.units.val.length →
        (named v).Perm (named y.units ++ ks) → ks.Nodup →
        (∀ k ∈ ks, k.val = y.equations.val.length ∧ y.equations.val.length < z.equations.val.length) →
        (∀ u ∈ v.val, u.val.length + xs.length ≤ Usize.max) →
        signature.equations.System.declare_loop1 j {z with units := v} h s.levels s.order s.earlier s.start s.regions
          s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads f
          ⦃ z h => Declared g y L N (i::xs) z h ⦄ := by
      intro v ks a b c d e
      refine WP.spec_mono (ih j {z with units := v} h tail (w.adds r.adds) (firm_adds r.adds firm)
        (counted_adds r.adds firm counted)
        ⟨r.fit.uses,r.fit.signatures,r.fit.rows,r.fit.known,r.fit.callees,r.fit.owners,r.fit.reads⟩ r.sole r.shelf
        (fun x mem => by rw [bodies]; exact stored x (by simp [mem])) (show z.equations.val.length + _ ≤ _ by omega)
        (by omega) (show z.conflicts.val.length + _ ≤ _ by omega) e) ?_
      rintro ⟨z',h'⟩ d'
      exact r.more a b c d d'
    have plain := onward z.units [] (by rw [units]) (by rw [units]; simp) (by simp) (by simp)
      (by rw [units]; intro v mem; have := small v mem; omega)
    step with key_known r.fit (i := i) (by rw [bodies]; exact low) as ⟨o,key⟩
    cases o with
    | none => exact plain
    | some k =>
      obtain ⟨_,signed⟩ := key k rfl
      rcases r.made with ⟨_,none'⟩ | ⟨e,more,_,_,same⟩
      · exact absurd signed (none' k)
      · have last : k = alloc.vec.Vec.len y.equations := by
          rw [signed] at same; injection same with same; injection same with same; injection same
        simp only [lift,alloc.vec.Vec.deref_mut,bind_ok]
        step with level_low w low as ⟨l,_,_⟩
        simp only [held,bind_ok,uncurry_apply_pair]
        cases slot : z.units.val[l.region.val]? with
        | none =>
          simp only [RustM3.Slots.untouched]
          exact plain
        | some u =>
          dsimp only
          have mem := List.mem_of_getElem? slot
          have room := small u (by rw [←units]; exact mem)
          obtain ⟨u',push,grown⟩ := RustM2.push u k (by omega)
          rw [push,bind_ok]
          refine onward (RustM3.write z.units l.region u') [k] ?_ ?_ (by simp) ?_ ?_
          · rw [RustM3.write_val,List.length_set,units]
          · unfold named
            rw [RustM3.write_val,←units]
            exact spread_set _ _ u u' k slot grown
          · intro q hq
            rw [List.mem_singleton.mp hq,last,more]
            simp
          · refine written_all (fun v hv => ?_) ?_
            · have := small v (by rw [←units]; exact hv)
              omega
            · rw [grown]; simp; omega

/-- The equations of an operation. They follow the old ones, and the units name only them. -/
structure Opening (g : graph.Graph) (s : scope.Scopes) (y : signature.System) (L N : Nat) (z : signature.System)
    (h : graph.Graph) : Prop where
  adds : Adds g h
  shelf : Shelf h L N
  lists : h.patterns.val.length ≤ g.patterns.val.length + z.order.val.length
  fit : Fit h z
  sole : Inferring h z
  still : z.rows = y.rows ∧ z.earlier = y.earlier
  count : z.units.val.length = s.regions.val.length + 1
  once : z.order.val.Nodup
  order : ∀ i ∈ z.order.val, i ∈ s.order.val
  made : ∃ es, z.equations.val = y.equations.val ++ es ∧ (es.map fun e => e.owner).Sublist z.order.val ∧
    ∀ e ∈ es, e.reads.val = []
  keys : (named z.units).Nodup ∧
    ∀ k ∈ named z.units, y.equations.val.length ≤ k.val ∧ k.val < z.equations.val.length

/-- Distinct bodies of the order are at most as many as the order. -/
theorem order_few {xs ys : List graph.Instance} (once : xs.Nodup) (sub : ∀ i ∈ xs, i ∈ ys) : xs.length ≤ ys.length :=
  (List.subperm_of_subset once sub).length_le

/-- **The registration of all bodies.** -/
theorem declare_runs (w : World g s f t R) (firm : Firm g) (counted : Counted g) (fit : Fit g y)
    (sole : Inferring g y) (shelf : Shelf g L N) (b : Branching s) (blank : y.units.val = [])
    (regions : s.regions.val.length + 1 ≤ Usize.max)
    (equations : y.equations.val.length + s.order.val.length ≤ Usize.max)
    (patterns : g.patterns.val.length + s.order.val.length ≤ Usize.max)
    (conflicts : y.conflicts.val.length + s.order.val.length ≤ Usize.max) :
    signature.equations.System.declare y g s f ⦃ z h => Opening g s y L N z h ⦄ := by
  unfold signature.equations.System.declare
  obtain ⟨v,push,grown⟩ := RustM2.push y.units (alloc.vec.Vec.new Key) (by rw [blank]; simp; omega)
  rw [push,bind_ok]
  simp only [core.slice.Slice.iter,bind_ok]
  step with declare_loop0_runs s.regions.val _ v (by simpa using rest_start (alloc.vec.Vec.deref s.regions))
    (by rw [grown,blank]; simp; omega) as ⟨u,units⟩
  have all : ∀ v ∈ u.val, v.val = [] := by
    intro v mem
    rw [units,grown,blank] at mem
    simp only [List.nil_append,List.mem_append,List.mem_singleton,List.mem_replicate] at mem
    rcases mem with rfl | ⟨_,rfl⟩ <;> simp
  have none' : named u = [] := by
    unfold named
    rw [List.flatten_eq_nil_iff]
    intro l mem
    obtain ⟨v,here,rfl⟩ := List.mem_map.mp mem
    exact all v here
  step with ordering_runs b as ⟨o,once,inside⟩
  have few := order_few once inside
  step with declare_loop1_runs (L := L) (N := N) (s := s) (f := f) (t := t) (R := R) o.val _ {y with units := u} g
    (by simpa using rest_start (alloc.vec.Vec.deref o)) w firm counted
    ⟨fit.uses,fit.signatures,fit.rows,fit.known,fit.callees,fit.owners,fit.reads⟩ sole shelf
    (fun i mem => w.levels ▸ b.stored i (inside i mem)) (show y.equations.val.length + _ ≤ _ by omega) (by omega)
    (show y.conflicts.val.length + _ ≤ _ by omega)
    (fun v mem => by rw [all v mem]; have := o.property; simp) as ⟨z,h,d⟩
  have still := d.still
  obtain ⟨ks,perm,distinct,fresh⟩ := d.named
  change (named z.units).Perm (named u ++ ks) at perm
  rw [none',List.nil_append] at perm
  refine ⟨d.adds,d.shelf,d.lists,
    ⟨d.fit.uses,d.fit.signatures,d.fit.rows,d.fit.known,d.fit.callees,d.fit.owners,d.fit.reads⟩,d.sole,
    ⟨by rw [still],by rw [still]⟩,?_,once,inside,d.made,perm.nodup_iff.mpr distinct,
    fun k mem => fresh k (perm.mem_iff.mp mem)⟩
  · show z.units.val.length = _
    rw [d.count]
    show u.val.length = _
    rw [units,grown,blank]
    simp [Nat.add_comm]

end RustM4.Configured.SourceSelecting
