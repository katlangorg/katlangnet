import Proofs.M4.SourceRootingRoots

/-! The origin of each vertex. A trace follows first providers and meets every vertex once. A cycle of providers
with several roots gets one record, and finding it costs some work. -/

namespace RustM4.Configured.SourceRooting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing SourceReplaying

variable {g : graph.Graph} {ns : List Nat} {m : budget.Meter} {size E : Nat} {ks : List signature.Key}
  {c : signature.origins.Component} {d : signature.origins.Directory} {v : alloc.vec.Vec signature.origins.Cycle}

private theorem stopped (m : budget.Meter) (r : budget.Stop) :
    budget.Meter.stop m r ⦃ u => Later m u ∧ u.failure ≠ none ⦄ := by
  unfold budget.Meter.stop
  cases h : m.failure with
  | none =>
    exact returns (x := {m with failure := some r}) (by simp)
      ⟨⟨rfl,rfl,rfl,rfl,le_rfl,le_rfl,le_rfl,le_rfl,fun e => by simp at e⟩,by simp⟩
  | some x => exact returns (x := m) (by simp) ⟨.refl m,by simp [h]⟩

/-- The equations of a cycle. The two copies of this loop have the same text. -/
private theorem equations_loop {offset : Usize}
    {F : Cursor Usize → alloc.vec.Vec signature.Key → Result (alloc.vec.Vec signature.Key)}
    (turn : ∀ it out, F it out = (do
      let (o,iter1) ← core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Usize) it
      match o with
      | none => ok out
      | some p =>
        let (i,v) := p
        if i >= offset
        then
          let v1 ← signature.origins.Component.at c v
          let next ← alloc.vec.Vec.push out v1.equation
          F iter1 next
        else F iter1 out)) :
    ∀ (xs : List Usize) (it : Cursor Usize) (out : alloc.vec.Vec signature.Key), Rest it.iter xs →
      it.count.val + xs.length ≤ Usize.max → out.val.length ≤ it.count.val → (∀ v ∈ xs, v.val < c.nodes.val.length) →
      F it out ⦃ _ => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it out rest _ _ _
    rw [turn,last rest,bind_ok]
    exact returns rfl trivial
  | cons x xs ih =>
    intro it out rest room few low
    simp only [List.length_cons] at room
    obtain ⟨j,next,rest',count⟩ := advance rest (by simpa using room)
    have later : ∀ v ∈ xs, v.val < c.nodes.val.length := fun v mem => low v (List.mem_cons_of_mem _ mem)
    rw [turn,next,bind_ok]
    simp only [uncurry_apply_pair]
    split
    · have here := low x List.mem_cons_self
      rw [at_runs (List.getElem?_eq_getElem here),bind_ok]
      obtain ⟨z,push,eq⟩ := RustM2.push out c.nodes.val[x.val].equation (by omega)
      rw [push,bind_ok]
      exact ih j z rest' (by omega) (by rw [eq]; simp; omega) later
    · exact ih j out rest' (by omega) (by omega) later

/-- A cycle of providers gives its one root, or a record of all its roots. -/
private theorem cycle_runs (names : ∀ v ∈ g.patterns.val, Listed ns v.val) (w : Woven g m ns ks c) (known : Recorded ns v)
    (path : Slice Usize) (low : ∀ v ∈ path.val, v.val < c.nodes.val.length) (few : path.val.length ≤ c.nodes.val.length)
    (top : c.nodes.val.length < Usize.max) {offset i : Usize} (inside : offset.val < path.val.length)
    (here : i.val < c.nodes.val.length) (room : v.val.length < Usize.max) :
    katlang_kernel.signature.origins.Component.cycle c i path offset v m ⦃ p v' u => Leafy ns p ∧ Recorded ns v' ∧
      v'.val.length ≤ v.val.length + 1 ∧ Later m u ∧
      (u.failure = none → u.max_work.val - u.work.val < m.max_work.val - m.work.val) ⦄ := by
  have same : (alloc.vec.Vec.deref v).val = v.val := Slice.from_val _ _
  have read := List.getElem?_eq_getElem here
  obtain ⟨p,b,stands,kind,word⟩ := (w.nodes _ (List.getElem_mem here)).place
  have spelt := ((stands.listed names) p List.mem_cons_self).1 b.name (by simp [spelled,kind])
  rw [word] at spelt
  unfold katlang_kernel.signature.origins.Component.cycle
  refine WP.spec_bind (roots_runs w (previous := alloc.vec.Vec.deref v) (by rw [same]; exact known) path low few top inside) ?_
  rintro ⟨rs,m1⟩ ⟨leafy,later,less⟩
  simp only [uncurry_apply_pair] at leafy later less ⊢
  have record : ∀ F : Cursor Usize → alloc.vec.Vec signature.Key → Result (alloc.vec.Vec signature.Key),
      (∀ (xs : List Usize) (it : Cursor Usize) (out : alloc.vec.Vec signature.Key), Rest it.iter xs →
        it.count.val + xs.length ≤ Usize.max → out.val.length ≤ it.count.val → (∀ v ∈ xs, v.val < c.nodes.val.length) →
        F it out ⦃ _ => True ⦄) → (do
      let i1 ← core.slice.Slice.iter path
      let iter ← core.iter.traits.iterator.Iterator.enumerate.trait_default (core.iter.traits.iterator.IteratorSliceIter Usize) i1
      let equations ← F iter (alloc.vec.Vec.new signature.Key)
      let x ← signature.origins.Component.at c i
      let index := alloc.vec.Vec.len v
      let cycles1 ← alloc.vec.Vec.push v (⟨x.name,equations,rs⟩ : signature.origins.Cycle)
      ok ((⟨.Bind ⟨.Cycle index,none,x.name,.Normal,none,false,0#usize⟩,none,none⟩ : graph.Pattern),cycles1,m1))
        ⦃ p v' u => Leafy ns p ∧ Recorded ns v' ∧ v'.val.length ≤ v.val.length + 1 ∧ Later m u ∧
          (u.failure = none → u.max_work.val - u.work.val < m.max_work.val - m.work.val) ⦄ := by
    intro F run
    simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
    refine WP.spec_bind (run path.val _ _ (rest_start path) (by simp) (by simp) low) ?_
    intro equations _
    rw [at_runs read,bind_ok]
    obtain ⟨z,push,eq⟩ := RustM2.push v
      (⟨c.nodes.val[i.val].name,equations,rs⟩ : signature.origins.Cycle) room
    simp only [push,bind_ok]
    refine returns rfl ⟨⟨⟨_,rfl⟩,fun q mem => ?_⟩,fun x mem => ?_,by rw [eq]; simp,later,less⟩
    · rw [List.mem_singleton] at mem
      subst mem
      refine ⟨fun x eq => ?_,trivial⟩
      simp only [spelled,Option.some.injEq] at eq
      exact eq ▸ spelt
    · rw [eq,List.mem_append,List.mem_singleton] at mem
      rcases mem with mem | rfl
      · exact known x mem
      · exact leafy
  have d : (alloc.vec.Vec.deref rs).val = rs.val := Slice.from_val _ _
  split
  · simp only [fetch,d,bind_ok]
    cases one : rs.val[(0#usize).val]? with
    | none =>
      exact record (fun it out => signature.origins.Component.cycle_loop0 it c offset out)
        (equations_loop fun it out => signature.origins.Component.cycle_loop0.eq_def it c offset out)
    | some r => exact returns rfl ⟨leafy r (List.mem_of_getElem? one),known,Nat.le_succ _,later,less⟩
  · exact record (fun it out => signature.origins.Component.cycle_loop1 it c offset out)
      (equations_loop fun it out => signature.origins.Component.cycle_loop1.eq_def it c offset out)

/-- The vertices that a trace has met, each once, and where they stand in its path. -/
private structure Trail (size : Nat) (path : List Usize) (t : scope.Index Usize) : Prop where
  table : Aligned t
  few : t.entries.val.length ≤ path.length
  once : path.Nodup
  low : ∀ v ∈ path, v.val < size
  met : ∀ v ∈ path, ∃ x, Entry t v 0#usize x
  places : ∀ a x, Entry t a 0#usize x → x.val < path.length

private theorem distinct {path : List Usize} (once : path.Nodup) (low : ∀ v ∈ path, v.val < size) : path.length ≤ size := by
  have := (List.subperm_of_subset (once.map fun a b eq => UScalar.eq_of_val_eq eq : (path.map UScalar.val).Nodup)
    (l₂ := List.range size) (by
      intro i mem
      obtain ⟨v,hit,rfl⟩ := List.mem_map.mp mem
      exact List.mem_range.mpr (low v hit))).length_le
  simpa using this

/-- What a trace leaves. Without a failure, a new record has cost some work. -/
private structure Traced (ns : List Nat) (m : budget.Meter) (v : alloc.vec.Vec signature.origins.Cycle) (o : Option graph.Pattern)
    (w : alloc.vec.Vec signature.origins.Cycle) (u : budget.Meter) : Prop where
  leafy : ∀ p, o = some p → Leafy ns p
  known : Recorded ns w
  count : w.val.length ≤ v.val.length + 1
  later : Later m u
  clean : u.failure = none → w.val.length + (u.max_work.val - u.work.val) ≤ v.val.length + (m.max_work.val - m.work.val)

private theorem trace_loop (names : ∀ v ∈ g.patterns.val, Listed ns v.val) (w : Woven g m ns ks c) (known : Recorded ns v)
    (top : c.nodes.val.length < Usize.max) (room : v.val.length < Usize.max) :
    ∀ (n : Nat) (path : alloc.vec.Vec Usize) (t : scope.Index Usize) (i : Usize),
      c.nodes.val.length - path.val.length = n → i.val < c.nodes.val.length → Trail c.nodes.val.length path.val t →
      katlang_kernel.signature.origins.Component.trace_loop c path v m t i ⦃ o _p w u => Traced ns m v o w u ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro path t i left here trail
    have full := distinct trail.once trail.low
    have read := List.getElem?_eq_getElem here
    have node := w.nodes _ (List.getElem_mem here)
    have d : (alloc.vec.Vec.deref path).val = path.val := Slice.from_val _ _
    rw [katlang_kernel.signature.origins.Component.trace_loop.eq_def,at_runs read,bind_ok]
    cases done : c.nodes.val[i.val].resolved with
    | some p => exact returns rfl ⟨fun q eq => by cases eq; exact node.resolved p done,known,Nat.le_succ _,.refl m,fun _ => le_rfl⟩
    | none =>
      obtain ⟨o,run,exact'⟩ := indexed trail.table i 0#usize
      simp only
      rw [run,bind_ok]
      cases o with
      | some x =>
        have place := trail.places i x ((exact' x).mp rfl)
        refine WP.spec_bind (cycle_runs names w known (alloc.vec.Vec.deref path) (by rw [d]; exact trail.low)
          (by rw [d]; exact full) top (offset := x) (by rw [d]; exact place) here room) ?_
        rintro ⟨p,v1,m1⟩ ⟨leaf,known1,count,later,less⟩
        exact returns rfl ⟨fun q eq => by cases eq; exact leaf,known1,count,later,fun clear => by have := less clear; omega⟩
      | none =>
        have new : i ∉ path.val := fun mem => by
          obtain ⟨x,hit⟩ := trail.met i mem
          exact nomatch (exact' x).mpr hit
        have more := distinct (size := c.nodes.val.length) (List.nodup_cons.mpr ⟨new,trail.once⟩) fun v mem => by
          rcases List.mem_cons.mp mem with rfl | mem
          · exact here
          · exact trail.low v mem
        simp only [List.length_cons] at more
        have few := trail.few
        have len : (alloc.vec.Vec.len path).val = path.val.length := by simp
        obtain ⟨fresh,t1,put,ok',isNew,change⟩ := Ownership.insert trail.table i 0#usize (alloc.vec.Vec.len path) (by omega)
        have fresh' : fresh = true := isNew.mpr fun ⟨x,hit⟩ => nomatch (exact' x).mpr hit
        subst fresh'
        simp only [ite_true] at change
        obtain ⟨path1,push,eq⟩ := RustM2.push path i (by omega)
        have size1 : path1.val.length = path.val.length + 1 := by rw [eq]; simp
        have trail1 : Trail c.nodes.val.length path1.val t1 := by
          refine ⟨ok',by rw [change.1,size1]; simp; omega,?_,fun v mem => ?_,fun v mem => ?_,fun a x hit => ?_⟩
          · rw [eq]
            exact List.nodup_append.mpr ⟨trail.once,List.nodup_singleton i,fun a mem b hit same => by
              rw [List.mem_singleton] at hit
              exact new (hit ▸ same ▸ mem)⟩
          · rw [eq,List.mem_append,List.mem_singleton] at mem
            exact mem.elim (trail.low v) fun same => same ▸ here
          · rw [eq,List.mem_append,List.mem_singleton] at mem
            rcases mem with mem | rfl
            · obtain ⟨x,hit⟩ := trail.met v mem
              exact ⟨x,(change.2 ..).mpr (.inl hit)⟩
            · exact ⟨_,(change.2 ..).mpr (.inr ⟨rfl,rfl,rfl⟩)⟩
          · rw [size1]
            rcases (change.2 ..).mp hit with old | ⟨_,_,rfl⟩
            · exact Nat.lt_succ_of_lt (trail.places a x old)
            · rw [len]; omega
        simp only [put,push,bind_ok,uncurry_apply_pair,fetch,deref_val]
        cases first : c.nodes.val[i.val].edges.val[(0#usize).val]? with
        | none =>
          refine WP.spec_bind (stopped m _) ?_
          rintro u ⟨later,bad⟩
          exact returns rfl ⟨fun p no => (nomatch no),known,Nat.le_succ _,later,fun clear => absurd clear bad⟩
        | some z =>
          have fine := node.edges z (List.mem_of_getElem? first)
          cases z with
          | Leaf r => exact returns rfl ⟨fun q eq => by cases eq; exact fine,known,Nat.le_succ _,.refl m,fun _ => le_rfl⟩
          | Via j => exact ih _ (by omega) path1 t1 j rfl fine trail1

private theorem trace_runs (names : ∀ v ∈ g.patterns.val, Listed ns v.val) (w : Woven g m ns ks c) (known : Recorded ns v)
    (top : c.nodes.val.length < Usize.max) (room : v.val.length < Usize.max) {i : Usize} (here : i.val < c.nodes.val.length) :
    katlang_kernel.signature.origins.Component.trace c i (alloc.vec.Vec.new Usize) v m ⦃ o _p w u => Traced ns m v o w u ⦄ := by
  obtain ⟨t,run,ok',empty,none'⟩ := Ownership.empty Usize
  unfold katlang_kernel.signature.origins.Component.trace
  rw [run,bind_ok]
  exact trace_loop names w known top room _ _ t i rfl here
    ⟨ok',by simp [empty],by simp,by simp,by simp,fun a x hit => nomatch (none' a _ x).mpr hit⟩

private theorem fill_loop {p : graph.Pattern} (leaf : Leafy ns p) : ∀ (xs : List Usize) (it : core.slice.iter.Iter Usize)
    (c : signature.origins.Component), Rest it xs → Woven g m ns ks c →
      signature.origins.Component.fill_loop it c p ⦃ b => Woven g m ns ks b ∧ b.nodes.val.length = c.nodes.val.length ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it c rest w
    rw [signature.origins.Component.fill_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨w,rfl⟩
  | cons i xs ih =>
    intro it c rest w
    obtain ⟨j,next,rest'⟩ := more rest
    rw [signature.origins.Component.fill_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair,lift,alloc.vec.Vec.deref_mut,bind_ok,held]
    cases read : c.nodes.val[i.val]? with
    | none =>
      simp only [RustM3.Slots.untouched]
      exact ih j c rest' w
    | some node =>
      have old := w.nodes _ (List.mem_of_getElem? read)
      have shape : ∀ x, (⟨c.nodes.slice.set_opt i (some x)⟩ : alloc.vec.Vec signature.origins.Vertex) =
        RustM3.write c.nodes i x := fun _ => rfl
      have same : ∀ x, (RustM3.write c.nodes i x).val = c.nodes.val.set i.val x := fun x => RustM3.write_val ..
      simp only [shape]
      have size : (RustM3.write c.nodes i {node with resolved := some p}).val.length = c.nodes.val.length := by
        rw [same,List.length_set]
      have sum : links (c.nodes.val.set i.val {node with resolved := some p}) = links c.nodes.val :=
        Nat.add_right_cancel (m := node.edges.val.length) (links_set _ read)
      have made : Woven g m ns ks {c with nodes := RustM3.write c.nodes i {node with resolved := some p}} := by
        refine ⟨w.table,by simp only [size]; exact w.few,by simp only [size]; exact w.known,fun x mem => ?_,w.lifts,w.callees,
          ?_,?_⟩
        · simp only [same,List.length_set] at mem ⊢
          rcases List.mem_or_eq_of_mem_set mem with mem | rfl
          · exact w.nodes x mem
          · exact ⟨old.place,old.member,old.edges,fun q eq => by cases eq; exact leaf⟩
        · have := w.paid
          simp only [size]
          rw [same]
          omega
        · have := w.most
          simp only [size]
          rw [same]
          omega
      refine WP.spec_mono (ih j _ rest' made) ?_
      rintro b ⟨a,eq⟩
      exact ⟨a,eq.trans size⟩

private theorem derive_loop (names : ∀ v ∈ g.patterns.val, Listed ns v.val) (wide : E < Usize.max) :
    ∀ (n : Nat) (c : signature.origins.Component) (v : alloc.vec.Vec signature.origins.Cycle) (m : budget.Meter) (i : Usize),
      c.nodes.val.length ≤ i.val + n → Woven g m ns ks c → Rooted E ns g m d v → m.max_storage.val < Usize.max →
      katlang_kernel.signature.origins.Component.derive_loop c v m i
        ⦃ a b l w u => Woven g u ns ks ⟨a,b,l⟩ ∧ Rooted E ns g u d w ∧ Later m u ⦄ := by
  intro n
  induction n with
  | zero =>
    intro c v m i less w r _
    have len : (alloc.vec.Vec.len c.nodes).val = c.nodes.val.length := by simp
    rw [katlang_kernel.signature.origins.Component.derive_loop.eq_def]
    rw [ite_eq_right (fun low : i < alloc.vec.Vec.len c.nodes => by
      have : i.val < (alloc.vec.Vec.len c.nodes).val := low
      omega)]
    exact returns rfl ⟨w,r,.refl m⟩
  | succ n ih =>
    intro c v m i less w r limit
    have len : (alloc.vec.Vec.len c.nodes).val = c.nodes.val.length := by simp
    rw [katlang_kernel.signature.origins.Component.derive_loop.eq_def]
    simp only
    split
    swap
    · exact returns rfl ⟨w,r,.refl m⟩
    rename_i low
    have low : i.val < c.nodes.val.length := by
      have : i.val < (alloc.vec.Vec.len c.nodes).val := low
      omega
    split
    swap
    · exact returns rfl ⟨w,r,.refl m⟩
    rename_i clear
    have clear := (clean_iff _).mp clear
    have top : c.nodes.val.length < Usize.max := by have := w.most; omega
    have one : (1#usize).val = 1 := rfl
    have inc : (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := RustM3.add_val _ _ (by omega)
    have budget := r.clean clear
    rw [at_runs (List.getElem?_eq_getElem low),bind_ok]
    refine via (fun z => Woven g z.2.2 ns ks z.1 ∧ z.1.nodes.val.length = c.nodes.val.length ∧ Rooted E ns g z.2.2 d z.2.1 ∧
      Later m z.2.2) ?_ ?_
    · split
      swap
      · exact returns rfl ⟨w,rfl,r,.refl m⟩
      refine WP.spec_bind (trace_runs names w r.roots top (by omega) low) ?_
      rintro ⟨o,path,v1,m1⟩ x
      change Traced ns m v o v1 m1 at x
      simp only [uncurry_apply_pair]
      have next := w.later (.refl g) x.later
      have kept : Rooted E ns g m1 d v1 := by
        refine ⟨r.survey.later (.refl g) x.later,x.known,?_,fun clear' => (x.clean clear').trans budget⟩
        have := x.count
        have := x.later.work
        rw [x.later.max_work]
        omega
      cases o with
      | none =>
        simp only [bind_ok]
        exact returns rfl ⟨next,rfl,kept,x.later⟩
      | some p =>
        refine WP.spec_bind (Pₘ := fun b => Woven g m1 ns ks b ∧ b.nodes.val.length = c.nodes.val.length) ?_ ?_
        · unfold signature.origins.Component.fill
          simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
          exact fill_loop (x.leafy p rfl) _ _ c (rest_start _) next
        · rintro b ⟨w1,size⟩
          exact returns rfl ⟨w1,size,kept,x.later⟩
    · rintro ⟨b,v1,m1⟩ ⟨w1,size,r1,later⟩
      simp only at w1 size r1 later
      simp only [uncurry_apply_pair,lift,bind_ok]
      refine WP.spec_mono (ih b v1 m1 _ (by rw [size,inc]; omega) w1 r1 (by rw [later.max_storage]; exact limit)) ?_
      rintro ⟨a,b,l,w,u⟩ ⟨x,y,z⟩
      exact ⟨x,y,later.trans z⟩

/-- **The origins of a group.** Every vertex that gets an origin gets a parameter that may stand in a stored list. A
cycle with several roots is recorded once. While the meter is clean each record has cost some work, and at the limit
at most one more is made. -/
theorem source_origins_derived (names : ∀ v ∈ g.patterns.val, Listed ns v.val) (wide : E < Usize.max)
    (limit : m.max_storage.val < Usize.max) (w : Woven g m ns ks c) (r : Rooted E ns g m d v) :
    katlang_kernel.signature.origins.Component.derive c v m
      ⦃ b v' u => Woven g u ns ks b ∧ Rooted E ns g u d v' ∧ Later m u ⦄ := by
  unfold katlang_kernel.signature.origins.Component.derive
  refine WP.spec_bind (derive_loop names wide c.nodes.val.length c v m 0#usize (by omega) w r limit) ?_
  rintro ⟨a,b,l,w,u⟩ ⟨x,y,z⟩
  exact returns rfl ⟨x,y,z⟩

end RustM4.Configured.SourceRooting
