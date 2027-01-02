import Proofs.M4.SourceRootingProviders

/-! The roots of a cycle of providers. Each vertex is opened once, so the queue never holds more than the path and
all edges. Every root that is added costs one piece of work. -/

namespace RustM4.Configured.SourceRooting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing SourceReplaying

variable {g : graph.Graph} {ns : List Nat} {m : budget.Meter} {size : Nat} {ks : List signature.Key}
  {c : signature.origins.Component} {s : signature.origins.Roots} {previous : Slice signature.origins.Cycle}

/-- Distinct roots so far. Each key is paid for. -/
private structure Gathered (ns : List Nat) (m : budget.Meter) (s : signature.origins.Roots) : Prop where
  seen : RustM3.Names.Indexed s.seen
  few : s.items.val.length ≤ s.seen.keys.val.length
  paid : s.seen.keys.val.length ≤ m.work.val
  leafy : ∀ r ∈ s.items.val, Leafy ns r.parameter

private theorem Gathered.later {u : budget.Meter} (e : Gathered ns m s) (more : Later m u) : Gathered ns u s :=
  ⟨e.seen,e.few,e.paid.trans more.work,e.leafy⟩

private theorem grown (v : alloc.vec.Vec Usize) (x : Usize) {n : Nat} (few : v.val.length ≤ n) (small : n < 16) :
    alloc.vec.Vec.push v x ⦃ w => w.val.length ≤ n + 1 ⦄ := by
  obtain ⟨w,run,eq⟩ := RustM2.push v x (by have := RustM2.room; omega)
  exact returns run (by rw [eq]; simp; omega)

/-- A root has a short key. -/
private theorem root_key_runs (r : signature.origins.Root) : katlang_kernel.signature.origins.root_key r ⦃ _ => True ⦄ := by
  have e : (alloc.vec.Vec.new Usize).val.length ≤ 0 := by simp
  have two : ∀ (key : catalog.Key) (a b : Usize), key.symbols.val.length ≤ 0 → (do
      let v ← alloc.vec.Vec.push key.symbols a
      let v1 ← alloc.vec.Vec.push v b
      ok {key with symbols := v1}) ⦃ _ => True ⦄ := by
    intro key a b few
    refine WP.spec_bind (grown _ a few (by omega)) fun v h => ?_
    exact WP.spec_bind (grown _ b h (by omega)) fun w _ => returns rfl trivial
  have three : ∀ (key : catalog.Key) (a b c : Usize), key.symbols.val.length ≤ 0 → (do
      let v ← alloc.vec.Vec.push key.symbols a
      let v1 ← alloc.vec.Vec.push v b
      let v2 ← alloc.vec.Vec.push v1 c
      ok {key with symbols := v2}) ⦃ _ => True ⦄ := by
    intro key a b c few
    refine WP.spec_bind (grown _ a few (by omega)) fun v h => ?_
    refine WP.spec_bind (grown _ b h (by omega)) fun w h1 => ?_
    exact WP.spec_bind (grown _ c h1 (by omega)) fun w _ => returns rfl trivial
  unfold katlang_kernel.signature.origins.root_key
  simp only [catalog.Key.new,bind_ok]
  split
  · split
    · refine via (fun _ => True) (by split <;> exact returns rfl trivial) ?_
      intro r _
      cases r
      case Detected => exact two ⟨_,_⟩ _ _ e
      case Cycle => exact two ⟨_,_⟩ _ _ e
      all_goals exact three ⟨_,_⟩ _ _ _ e
    all_goals exact three ⟨_,_⟩ _ _ _ e
  · refine WP.spec_bind (grown _ _ e (by omega)) fun v h => ?_
    refine WP.spec_bind (grown _ _ h (by omega)) fun w h1 => ?_
    refine WP.spec_bind (grown _ _ h1 (by omega)) fun w h2 => ?_
    exact WP.spec_bind (grown _ _ h2 (by omega)) fun w _ => returns rfl trivial

/-- One root is added once. -/
private theorem root_runs (e : Gathered ns m s) {r : signature.origins.Root} (leaf : Leafy ns r.parameter) :
    katlang_kernel.signature.origins.Roots.add s r m ⦃ q u => Gathered ns u q ∧ Later m u ⦄ := by
  unfold katlang_kernel.signature.origins.Roots.add
  refine WP.spec_bind (SourceChoosing.spend_runs m 1#usize) ?_
  rintro ⟨b,m1⟩ ⟨later,yes,_⟩
  simp only [uncurry_apply_pair] at later yes ⊢
  have next := e.later later
  cases b with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    exact returns rfl ⟨next,later⟩
  | true =>
    simp only [ite_true]
    obtain ⟨_,work,_⟩ := yes rfl
    have one : (1#usize).val = 1 := rfl
    have paid := e.paid
    have few := e.few
    have top := m1.work.hmax
    refine WP.spec_bind (root_key_runs r) ?_
    intro k _
    obtain ⟨i,fresh,d,run,ok,_,change⟩ := RustM3.Names.intern e.seen k (by scalar_tac)
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    cases fresh with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at change ⊢
      subst change
      exact returns rfl ⟨⟨next.seen,next.few,next.paid,next.leafy⟩,later⟩
    | true =>
      simp only [ite_true] at change ⊢
      obtain ⟨v,push,eq⟩ := RustM2.push s.items r (by scalar_tac)
      rw [push,bind_ok]
      refine returns rfl ⟨⟨ok,?_,?_,fun x mem => ?_⟩,later⟩
      · simp only [eq,change.2.2,List.length_append,List.length_singleton]; omega
      · simp only [change.2.2,List.length_append,List.length_singleton]; omega
      · rw [eq,List.mem_append,List.mem_singleton] at mem
        exact mem.elim (e.leafy x) fun same => same ▸ leaf

private theorem roots_loop : ∀ (rs : List signature.origins.Root) (it : core.slice.iter.Iter signature.origins.Root)
    (s : signature.origins.Roots) (m : budget.Meter), Rest it rs → (∀ r ∈ rs, Leafy ns r.parameter) → Gathered ns m s →
      katlang_kernel.signature.origins.Roots.expand_loop it s m ⦃ q u => Gathered ns u q ∧ Later m u ⦄ := by
  intro rs
  induction rs with
  | nil =>
    intro it s m rest _ e
    rw [katlang_kernel.signature.origins.Roots.expand_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨e,.refl m⟩
  | cons r rs ih =>
    intro it s m rest all e
    obtain ⟨j,next,rest'⟩ := more rest
    rw [katlang_kernel.signature.origins.Roots.expand_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    refine WP.spec_bind (root_runs e (all r List.mem_cons_self)) ?_
    rintro ⟨s1,m1⟩ ⟨e1,later⟩
    simp only [uncurry_apply_pair] at e1 later ⊢
    refine WP.spec_mono (ih j s1 m1 rest' (fun x mem => all x (List.mem_cons_of_mem _ mem)) e1) ?_
    rintro ⟨q,u⟩ ⟨a,b⟩
    exact ⟨a,later.trans b⟩

/-- A root adds itself, or the roots of the earlier cycle that it names. -/
private theorem opened_runs (e : Gathered ns m s) {r : signature.origins.Root} (leaf : Leafy ns r.parameter)
    (known : ∀ c ∈ previous.val, ∀ r ∈ c.roots.val, Leafy ns r.parameter) :
    katlang_kernel.signature.origins.Roots.expand s r previous m ⦃ q u => Gathered ns u q ∧ Later m u ⦄ := by
  have self := root_runs e leaf
  unfold katlang_kernel.signature.origins.Roots.expand
  split
  · refine via (fun _ => True) (by split <;> exact returns rfl trivial) ?_
    intro o _
    cases o
    case Cycle i =>
      simp only [fetch,bind_ok]
      cases read : previous.val[i.val]? with
      | none => exact self
      | some c =>
        have v : (alloc.vec.Vec.deref c.roots).val = c.roots.val := Slice.from_val _ _
        simp only [core.slice.Slice.iter,bind_ok]
        exact roots_loop c.roots.val _ s m (by rw [←v]; exact rest_start _) (known c (List.mem_of_getElem? read)) e
    all_goals exact self
  all_goals exact self

private theorem edges_loop {i : Usize} {x : signature.origins.Vertex} (read : c.nodes.val[i.val]? = some x)
    (good : ∀ e ∈ x.edges.val, Edged ns c.nodes.val.length e)
    (known : ∀ c ∈ previous.val, ∀ r ∈ c.roots.val, Leafy ns r.parameter) :
    ∀ (es : List signature.origins.Edge) (s : signature.origins.Roots) (q : alloc.vec.Vec Usize) (m : budget.Meter)
      (j : Usize), x.edges.val.drop j.val = es → Gathered ns m s → (∀ v ∈ q.val, v.val < c.nodes.val.length) →
      q.val.length + es.length ≤ Usize.max →
      katlang_kernel.signature.origins.Component.expand_loop c i previous s q m j ⦃ s' q' u => Gathered ns u s' ∧
        (∀ v ∈ q'.val, v.val < c.nodes.val.length) ∧ q'.val.length ≤ q.val.length + es.length ∧ Later m u ⦄ := by
  intro es
  induction es with
  | nil =>
    intro s q m j here e low _
    rw [katlang_kernel.signature.origins.Component.expand_loop.eq_def,at_runs read,bind_ok]
    have out : x.edges.val[j.val]? = none := by
      rw [List.getElem?_eq_none_iff]
      exact List.drop_eq_nil_iff.mp here
    simp only [deref_val,fetch,out,bind_ok]
    exact returns rfl ⟨e,low,by simp,.refl m⟩
  | cons z es ih =>
    intro s q m j here e low room
    simp only [List.length_cons] at room ⊢
    have at_j : x.edges.val[j.val]? = some z := by
      have := congrArg (fun l => l[0]?) here
      simpa using this
    have less := (List.getElem?_eq_some_iff.mp at_j).1
    have top := x.edges.property
    have one : (1#usize).val = 1 := rfl
    have inc : (core.num.Usize.saturating_add j 1#usize).val = j.val + 1 := RustM3.add_val _ _ (by omega)
    have next : x.edges.val.drop (core.num.Usize.saturating_add j 1#usize).val = es := by
      rw [inc,← List.tail_drop,here]; rfl
    have fine := good z (List.mem_of_getElem? at_j)
    rw [katlang_kernel.signature.origins.Component.expand_loop.eq_def,at_runs read,bind_ok]
    simp only [deref_val,fetch,at_j,bind_ok]
    cases z with
    | Leaf r =>
      simp only
      refine WP.spec_bind (Pₘ := fun z => Gathered ns z.2.2 z.1 ∧ z.2.1 = q ∧ Later m z.2.2)
        (WP.spec_bind (opened_runs e fine known) (by rintro ⟨s1,m1⟩ ⟨a,b⟩; exact returns rfl ⟨a,rfl,b⟩)) ?_
      rintro ⟨s1,q1,m1⟩ ⟨e1,same,later⟩
      simp only at e1 same later
      subst same
      simp only [uncurry_apply_pair,lift,bind_ok]
      refine WP.spec_mono (ih s1 q1 m1 _ next e1 low (by omega)) ?_
      rintro ⟨s',q',u⟩ ⟨a,b,c,d⟩
      exact ⟨a,b,by omega,later.trans d⟩
    | Via v =>
      obtain ⟨w,push,eq⟩ := RustM2.push q v (by omega)
      simp only [push,bind_ok,uncurry_apply_pair,lift]
      refine WP.spec_mono (ih s w m _ next e (fun u mem => ?_) (by rw [eq]; simp; omega)) ?_
      · rw [eq,List.mem_append,List.mem_singleton] at mem
        exact mem.elim (low u) fun same => same ▸ fine
      · rintro ⟨s',q',u⟩ ⟨a,b,c,d⟩
        rw [eq] at c
        simp only [List.length_append,List.length_singleton] at c
        exact ⟨a,b,by omega,d⟩

/-- The number of edges of the vertex `i`. -/
private def degree (xs : List signature.origins.Vertex) (i : Nat) : Nat := (xs[i]?).elim 0 fun x => x.edges.val.length

private theorem degrees (xs : List signature.origins.Vertex) : ((List.range xs.length).map (degree xs)).sum = links xs := by
  have : (List.range xs.length).map (degree xs) = xs.map fun x => x.edges.val.length := by
    refine List.ext_getElem (by simp) fun i a b => ?_
    simp only [List.length_map,List.length_range] at a
    simp [degree,a]
  rw [this,links]

private theorem queue_loop (w : Woven g m ns ks c)
    (known : ∀ c ∈ previous.val, ∀ r ∈ c.roots.val, Leafy ns r.parameter) (top : c.nodes.val.length < Usize.max) :
    ∀ (n : Nat) (m : budget.Meter) (s : signature.origins.Roots) (q : alloc.vec.Vec Usize) (seen : scope.Index Unit)
      (next : Usize) (ws : List Nat), Gathered ns m s → (∀ v ∈ q.val, v.val < c.nodes.val.length) →
      Pool (· < c.nodes.val.length) seen ws c.nodes.val.length →
      q.val.length + (ws.map (degree c.nodes.val)).sum ≤ next.val + n →
      q.val.length + (ws.map (degree c.nodes.val)).sum ≤ Usize.max →
      katlang_kernel.signature.origins.Component.roots_loop1 c previous m s q seen next ⦃ u r => Gathered ns u r ∧ Later m u ∧
        (next.val < q.val.length → u.failure = none → u.max_work.val - u.work.val < m.max_work.val - m.work.val) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro m s q seen next ws e low _ fuel _
    rw [katlang_kernel.signature.origins.Component.roots_loop1.eq_def]
    have out : q.val[next.val]? = none := by
      rw [List.getElem?_eq_none_iff]
      omega
    simp only [deref_val,fetch,out,bind_ok]
    exact returns rfl ⟨e,.refl m,fun less => absurd less (by omega)⟩
  | succ n ih =>
    intro m s q seen next ws e low pool fuel room
    rw [katlang_kernel.signature.origins.Component.roots_loop1.eq_def]
    cases at_next : q.val[next.val]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp at_next
      simp only [deref_val,fetch,at_next,bind_ok]
      exact returns rfl ⟨e,.refl m,fun less => absurd less (by omega)⟩
    | some i =>
      have less := (List.getElem?_eq_some_iff.mp at_next).1
      have here := low i (List.mem_of_getElem? at_next)
      have one : (1#usize).val = 1 := rfl
      have inc : (core.num.Usize.saturating_add next 1#usize).val = next.val + 1 := RustM3.add_val _ _ (by omega)
      simp only [deref_val,fetch,at_next,bind_ok]
      refine WP.spec_bind (SourceChoosing.spend_runs m 1#usize) ?_
      rintro ⟨b,m1⟩ ⟨later,yes,no⟩
      simp only [uncurry_apply_pair] at later yes no ⊢
      have next' := e.later later
      refine via (fun z => Gathered ns z.1 z.2.1 ∧ Later m1 z.1 ∧ (∀ v ∈ z.2.2.1.val, v.val < c.nodes.val.length) ∧
        ∃ ws', Pool (· < c.nodes.val.length) z.2.2.2 ws' c.nodes.val.length ∧
          z.2.2.1.val.length + (ws'.map (degree c.nodes.val)).sum ≤ q.val.length + (ws.map (degree c.nodes.val)).sum) ?_ ?_
      · split
        swap
        · exact returns rfl ⟨next',.refl m1,low,ws,pool,le_rfl⟩
        refine WP.spec_bind (pool.insert top (x := i) here) ?_
        rintro ⟨fresh,seen2⟩ kept
        simp only [uncurry_apply_pair] at kept ⊢
        cases fresh with
        | false =>
          simp only [Bool.false_eq_true,ite_false,bind_ok,uncurry_apply_pair] at kept ⊢
          exact returns rfl ⟨next',.refl m1,low,ws,kept,le_rfl⟩
        | true =>
          simp only [ite_true] at kept ⊢
          obtain ⟨mem,pool2⟩ := kept
          have read := List.getElem?_eq_getElem here
          have node := w.nodes _ (List.getElem_mem here)
          have share : degree c.nodes.val i.val + ((ws.erase i.val).map (degree c.nodes.val)).sum =
            (ws.map (degree c.nodes.val)).sum := List.sum_map_erase _ mem
          have own : degree c.nodes.val i.val = c.nodes.val[i.val].edges.val.length := by simp [degree,here]
          refine WP.spec_bind (Pₘ := fun z => Gathered ns z.1 z.2.1 ∧ Later m1 z.1 ∧ (∀ v ∈ z.2.2.val, v.val < c.nodes.val.length) ∧
            z.2.2.val.length ≤ q.val.length + c.nodes.val[i.val].edges.val.length)
            (WP.spec_bind (edges_loop read node.edges known c.nodes.val[i.val].edges.val s q m1 0#usize (by simp) next' low (by omega))
              (by rintro ⟨s2,q2,m3⟩ ⟨a,b,c,d⟩; exact returns rfl ⟨a,d,b,c⟩)) ?_
          rintro ⟨m3,s2,q2⟩ ⟨a,b,c',d⟩
          simp only at a b c' d
          simp only [uncurry_apply_pair]
          exact returns rfl ⟨a,b,c',_,pool2,by simp only; omega⟩
      · rintro ⟨m2,s2,q2,seen2⟩ ⟨e2,later2,low2,ws2,pool2,sum2⟩
        simp only at e2 later2 low2 pool2 sum2
        simp only [uncurry_apply_pair,lift,bind_ok]
        refine WP.spec_mono (ih m2 s2 q2 seen2 _ ws2 e2 low2 pool2 (by rw [inc]; omega) (by omega)) ?_
        rintro ⟨u,r⟩ ⟨a,b',_⟩
        refine ⟨a,(later.trans later2).trans b',fun _ clear => ?_⟩
        have rest := later2.trans b'
        have work := rest.work
        rw [rest.max_work,later.max_work]
        cases b with
        | false => exact absurd (rest.clean clear) (no rfl)
        | true =>
          obtain ⟨_,paid,most⟩ := yes rfl
          have := most (by omega)
          omega

private theorem start_loop (offset : Usize) : ∀ (xs : List Usize) (it : Cursor Usize) (out : alloc.vec.Vec Usize),
    Rest it.iter xs → it.count.val + xs.length ≤ Usize.max → out.val.length ≤ it.count.val →
      signature.origins.Component.roots_loop0 it offset out ⦃ q => q.val = out.val ++ xs.drop (offset.val - it.count.val) ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it out rest _ _
    rw [signature.origins.Component.roots_loop0.eq_def,last rest,bind_ok]
    exact returns rfl (by simp)
  | cons x xs ih =>
    intro it out rest room few
    simp only [List.length_cons] at room
    obtain ⟨j,next,rest',count⟩ := advance rest (by simpa using room)
    rw [signature.origins.Component.roots_loop0.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    split
    · rename_i high
      have high : offset.val ≤ it.count.val := high
      obtain ⟨z,push,eq⟩ := RustM2.push out x (by omega)
      rw [push,bind_ok]
      refine WP.spec_mono (ih j z rest' (by omega) (by rw [eq]; simp; omega)) fun q same => ?_
      rw [same,eq,show offset.val - j.count.val = 0 by omega,show offset.val - it.count.val = 0 by omega]
      simp
    · rename_i low
      have low : ¬offset.val ≤ it.count.val := low
      refine WP.spec_mono (ih j out rest' (by omega) (by omega)) fun q same => ?_
      obtain ⟨k,more⟩ : ∃ k, offset.val - it.count.val = k + 1 := ⟨offset.val - it.count.val - 1,by omega⟩
      rw [same,more,show offset.val - j.count.val = k by omega,List.drop_succ_cons]

/-- The roots of a cycle. Finding them costs some work, because the cycle is not empty. -/
theorem roots_runs (w : Woven g m ns ks c) (known : ∀ c ∈ previous.val, ∀ r ∈ c.roots.val, Leafy ns r.parameter)
    (path : Slice Usize) (low : ∀ v ∈ path.val, v.val < c.nodes.val.length) (few : path.val.length ≤ c.nodes.val.length)
    (top : c.nodes.val.length < Usize.max) {offset : Usize} (inside : offset.val < path.val.length) :
    katlang_kernel.signature.origins.Component.roots c path offset previous m ⦃ rs u => (∀ r ∈ rs.val, Leafy ns r.parameter) ∧
      Later m u ∧ (u.failure = none → u.max_work.val - u.work.val < m.max_work.val - m.work.val) ⦄ := by
  have paid := w.paid
  have cap := m.storage.hmax
  unfold katlang_kernel.signature.origins.Component.roots
  simp only [catalog.Catalog.new,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  refine WP.spec_bind (start_loop offset path.val _ _ (rest_start path) (by simp) (by simp)) ?_
  intro q eq
  have eq : q.val = path.val.drop offset.val := by simpa using eq
  obtain ⟨seen,run,pool⟩ := finishes (Pool.fresh (· < c.nodes.val.length) (List.range c.nodes.val.length)
    fun x less => List.mem_range.mpr less)
  rw [List.length_range] at pool
  rw [run,bind_ok]
  have sum := degrees c.nodes.val
  have size : q.val.length = path.val.length - offset.val := by rw [eq,List.length_drop]
  refine WP.spec_bind (queue_loop w known top (q.val.length + links c.nodes.val) m ⟨RustM3.Names.blank,_⟩ q seen 0#usize _
    ⟨RustM3.Names.empty,by simp,by simp [RustM3.Names.blank],by simp⟩ (fun v mem => ?_) pool (by rw [sum]; omega)
    (by rw [sum]; scalar_tac)) ?_
  · rw [eq] at mem
    exact low v (List.mem_of_mem_drop mem)
  rintro ⟨u,r⟩ ⟨a,b,c⟩
  exact returns rfl ⟨a.leafy,b,c (by rw [size]; simp; omega)⟩

end RustM4.Configured.SourceRooting
