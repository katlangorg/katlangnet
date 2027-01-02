import Proofs.M4.SourceReplayingGroup

/-! The replay of one operation. It gives every chosen list its identity. All lists are compared
with the chosen ones first, and only then does an answer change. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing
open SourceScheduledRewriting (Titled)

variable {o g h a b : graph.Graph} {L M N H P E n B z : Nat} {ns : List Nat} {l : graph.Patterns}
  {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map} {R : graph.Node → Prop} {cs : alloc.vec.Vec Bool}
  {p q : signature.replay.Replay} {y : signature.System} {m u : budget.Meter} {c d : signature.Selection}
  {D : graph.Graph → budget.Meter → signature.origins.Directory → alloc.vec.Vec signature.origins.Cycle → Prop}

theorem Filled.vacant {α : Type} {t : catalog.Table α} {Q : catalog.Key → α → Prop} (e : Filled t (fun _ _ => True) 0) :
    Filled t Q n :=
  ⟨e.keys,e.size,e.few.trans (Nat.zero_le n),fun i k x _ hit => by
    have := (List.getElem?_eq_some_iff.mp hit).1
    have := e.few
    omega⟩

/-- New tables beside the forms that an earlier operation left. -/
theorem lists_new_runs {t : scope.Index signature.lists.Form} (forms : Tabled t (Headed g N H) n) :
    signature.lists.Lists.new t ⦃ x => Listing g N H (fun _ => False) x n ⦄ := by
  unfold signature.lists.Lists.new
  step with Filled.fresh graph.Patterns (fun _ _ => True) as ⟨t1,one⟩
  step with Filled.fresh (Option graph.Patterns) (fun _ _ => True) as ⟨t2,two⟩
  step with Filled.fresh signature.Answer (fun _ _ => True) as ⟨t3,three⟩
  exact ⟨forms,one.vacant,two.vacant,two.vacant,⟨one.vacant,fun _ no => no.elim⟩,three.vacant⟩

private theorem opening_loop {absent : signature.Answer} {Q : signature.Answer → Prop} (missing : Q absent) :
    ∀ (xs : List (Option signature.Answer)) (it : Cursor (Option signature.Answer)) (cs : alloc.vec.Vec Bool)
      (zs : alloc.vec.Vec signature.Answer) (b : Bool), Rest it.iter xs → it.count.val + xs.length ≤ Usize.max →
      (∀ x, some x ∈ xs → Q x) → (∀ a ∈ zs.val, Q a) → cs.val.length = it.count.val → zs.val.length = it.count.val →
      signature.replay.resolve_loop0 it y cs zs b absent ⦃ y' _cs' zs' _b' => y' = y ∧
        zs'.val.length = it.count.val + xs.length ∧ ∀ a ∈ zs'.val, Q a ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it cs zs b rest _ _ good _ two
    rw [signature.replay.resolve_loop0.eq_def,last rest,bind_ok]
    simp only [uncurry_apply_pair]
    exact returns rfl ⟨rfl,by simp [two],good⟩
  | cons x xs ih =>
    intro it cs zs b rest room all good one two
    obtain ⟨j,turn,rest',count⟩ := advance rest room
    simp only [List.length_cons] at room
    rw [signature.replay.resolve_loop0.eq_def,turn,bind_ok]
    simp only [uncurry_apply_pair]
    refine via (fun z => Q z) ?_ ?_
    · cases x with
      | none => exact returns rfl missing
      | some v => exact returns rfl (all v List.mem_cons_self)
    intro answer fine
    refine via (fun z : signature.System × Bool => z.1 = y) ?_ ?_
    · split
      · split <;> (simp only [bind_ok]; exact returns rfl rfl)
      · exact returns rfl rfl
    rintro ⟨y1,b1⟩ same
    change y1 = y at same
    subst same
    simp only [uncurry_apply_pair]
    unfold signature.rounds.nonempty
    refine via (fun _ => True) ?_ ?_
    · exact returns rfl trivial
    intro b2 _
    obtain ⟨cs1,push,eq⟩ := RustM2.push cs b2 (by omega)
    rw [push,bind_ok]
    obtain ⟨zs1,push1,eq1⟩ := RustM2.push zs answer (by omega)
    rw [push1,bind_ok]
    refine WP.spec_mono (ih j cs1 zs1 b1 rest' (by omega) (fun x mem => all x (List.mem_cons_of_mem _ mem)) ?_
      (by rw [eq]; simp; omega) (by rw [eq1]; simp; omega)) ?_
    · rw [eq1]
      intro a mem
      rcases List.mem_append.mp mem with old | new
      · exact good a old
      · rw [List.mem_singleton] at new
        exact new ▸ fine
    rintro ⟨y',cs',zs',b'⟩ ⟨same,size,good'⟩
    exact ⟨same,by simp only [List.length_cons]; omega,good'⟩

private theorem halted (m : budget.Meter) (r : budget.Stop) :
    budget.Meter.stop m r ⦃ t => Later m t ∧ t.failure ≠ none ⦄ := by
  unfold budget.Meter.stop
  cases h : m.failure with
  | none =>
    exact returns (x := {m with failure := some r}) (by simp)
      ⟨⟨rfl,rfl,rfl,rfl,le_rfl,le_rfl,le_rfl,le_rfl,fun e => by simp at e⟩,by simp⟩
  | some x => exact returns (x := m) (by simp) ⟨.refl m,by simp [h]⟩

private theorem differing_loop (shelf : Shelf g M N) (small : M < Usize.max)
    (old : ∀ x, some x ∈ c.answers.val → Shelved g x) : ∀ (xs : List signature.Answer) (it : Cursor signature.Answer),
      Rest it.iter xs → it.count.val + xs.length ≤ Usize.max → (∀ a ∈ xs, Shelved g a) →
      katlang_kernel.signature.replay.Replay.differing_loop it g c ⦃ _ => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it rest _ _
    rw [katlang_kernel.signature.replay.Replay.differing_loop.eq_def,last rest,bind_ok]
    exact returns rfl trivial
  | cons x xs ih =>
    intro it rest room good
    obtain ⟨j,turn,rest',count⟩ := advance rest room
    simp only [List.length_cons] at room
    have again := ih j rest' (by omega) fun a mem => good a (List.mem_cons_of_mem _ mem)
    rw [katlang_kernel.signature.replay.Replay.differing_loop.eq_def,turn,bind_ok]
    simp only [uncurry_apply_pair,deref_val,RustM4.fetch,bind_ok]
    cases read : c.answers.val[it.count.val]? with
    | none => exact again
    | some o =>
      cases o with
      | none => exact again
      | some a =>
        dsimp only
        step with comparing g M N a x shelf small (old a (List.mem_of_getElem? read)).2 (good x List.mem_cons_self).2
          as ⟨same⟩
        split
        · exact again
        · exact returns rfl trivial

private theorem publish_loop {cells : List signature.Answer} : ∀ (xs : List signature.Answer) (it : Cursor signature.Answer)
    (c : signature.Selection), Rest it.iter xs → it.count.val + xs.length ≤ Usize.max → (∀ a ∈ xs, a ∈ cells) →
      katlang_kernel.signature.replay.Replay.publish_loop it c ⦃ d => d = {c with answers := d.answers} ∧
        d.answers.val.length = c.answers.val.length ∧
        ∀ x ∈ d.answers.val, x ∈ c.answers.val ∨ ∃ a ∈ cells, x = some a ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it c rest _ _
    rw [katlang_kernel.signature.replay.Replay.publish_loop.eq_def,last rest,bind_ok]
    exact returns rfl ⟨rfl,rfl,fun x mem => .inl mem⟩
  | cons x xs ih =>
    intro it c rest room mine
    obtain ⟨j,turn,rest',count⟩ := advance rest room
    simp only [List.length_cons] at room
    have again := fun c => ih j c rest' (by omega) fun a mem => mine a (List.mem_cons_of_mem _ mem)
    rw [katlang_kernel.signature.replay.Replay.publish_loop.eq_def,turn,bind_ok]
    simp only [uncurry_apply_pair]
    split
    · simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held]
      cases read : c.answers.val[it.count.val]? with
      | none => simp only [RustM3.Slots.untouched]; exact again c
      | some slot =>
        dsimp only
        have next : ∀ v : Option signature.Answer, (v ∈ c.answers.val ∨ ∃ a ∈ cells, v = some a) →
            katlang_kernel.signature.replay.Replay.publish_loop j {c with answers := ⟨c.answers.slice.set_opt it.count (some v)⟩}
              ⦃ d => d = {c with answers := d.answers} ∧ d.answers.val.length = c.answers.val.length ∧
                ∀ x ∈ d.answers.val, x ∈ c.answers.val ∨ ∃ a ∈ cells, x = some a ⦄ := by
          intro v fine
          refine WP.spec_mono (again _) ?_
          rintro d ⟨frame,size,all⟩
          refine ⟨frame,size.trans (edited_size _ _ _),fun x mem => (all x mem).elim (fun hit => ?_) .inr⟩
          exact written_all (P := fun x => x ∈ c.answers.val ∨ ∃ a ∈ cells, x = some a) (v := c.answers) (i := it.count)
            (x := v) (fun z hit => .inl hit) fine x hit
        split
        · exact next _ (.inr ⟨x,mine x List.mem_cons_self,rfl⟩)
        · exact next _ (.inl (List.mem_of_getElem? read))
    · exact again c

/-- An answer changes only when all lists have the chosen shape. -/
theorem publish_runs (shelf : Shelf g M N) (small : M < Usize.max) (old : ∀ x, some x ∈ c.answers.val → Shelved g x)
    (cells : ∀ a ∈ p.cells.val, Shelved g a) :
    katlang_kernel.signature.replay.Replay.publish p g c m ⦃ d u => Later m u ∧ d = {c with answers := d.answers} ∧
      d.answers.val.length = c.answers.val.length ∧
      ∀ x ∈ d.answers.val, x ∈ c.answers.val ∨ ∃ a ∈ p.cells.val, x = some a ⦄ := by
  have e : (alloc.vec.Vec.deref p.cells).val = p.cells.val := Slice.from_val _ _
  have top : p.cells.val.length ≤ Usize.max := p.cells.property
  unfold katlang_kernel.signature.replay.Replay.publish katlang_kernel.signature.replay.Replay.differing
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  refine WP.spec_bind (differing_loop shelf small old (alloc.vec.Vec.deref p.cells).val _ (rest_start _)
    (by rw [e]; simp) (by rw [e]; exact cells)) ?_
  intro o _
  cases o with
  | none =>
    dsimp only
    refine WP.spec_bind (publish_loop (cells := p.cells.val) (alloc.vec.Vec.deref p.cells).val _ c (rest_start _)
      (by rw [e]; simp) (by rw [e]; exact fun _ mem => mem)) ?_
    rintro d ⟨frame,size,all⟩
    exact returns rfl ⟨.refl m,frame,size,all⟩
  | some i =>
    dsimp only
    refine WP.spec_bind (halted m _) ?_
    rintro u ⟨later,_⟩
    exact returns rfl ⟨later,rfl,rfl,fun x mem => .inl mem⟩

private theorem units_loop (world : World o s f t R) (titled : Titled t o) (fit : Fit o y) (scale : Scale o y L M N H P E B)
    (sealing : Sealing o t y cs M N H P E B ns D) {b : Bool} {v7 i1 tt i2 v8 v9 v10 v11 i3 i4 oo} :
    ∀ (vs : List (alloc.vec.Vec signature.Key)) (it : Cursor (alloc.vec.Vec signature.Key)) (p : signature.replay.Replay)
      (g : graph.Graph) (m : budget.Meter), Rest it.iter vs → it.count.val + vs.length ≤ Usize.max →
      (vs.flatMap fun v => v.val).Nodup → (∀ v ∈ vs, ∀ k ∈ v.val, k.val < y.equations.val.length) →
      Standing o y cs M N H P E B ns p g m (z + (vs.flatMap fun v => v.val).length) 0 → D g m p.first p.cycles →
      katlang_kernel.signature.replay.resolve_loop1 it g s t b y.units y.equations y.earlier y.uses y.signatures y.conflicts y.order
        y.rows v7 i1 tt i2 v8 v9 v10 v11 i3 i4 oo m p ⦃ h u q => Standing o y cs M N H P E B ns q h u z 0 ∧
          D h u q.first q.cycles ∧ Adds g h ∧ Later m u ⦄ := by
  intro vs
  induction vs with
  | nil =>
    intro it p g m rest _ _ _ stand keep
    rw [katlang_kernel.signature.replay.resolve_loop1.eq_def,last rest,bind_ok]
    simp only [uncurry_apply_pair]
    exact returns rfl ⟨by simpa using stand,keep,.refl g,.refl m⟩
  | cons v vs ih =>
    intro it p g m rest room once low stand keep
    obtain ⟨j,turn,rest',count⟩ := advance rest room
    simp only [List.length_cons] at room
    rw [List.flatMap_cons] at once stand
    rw [List.length_append] at stand
    have apart := List.nodup_append.mp once
    have later : ∀ v ∈ vs, ∀ k ∈ v.val, k.val < y.equations.val.length := fun v mem => low v (List.mem_cons_of_mem _ mem)
    rw [katlang_kernel.signature.replay.resolve_loop1.eq_def,turn,bind_ok]
    simp only [uncurry_apply_pair]
    refine WP.spec_bind (SourceChoosing.refused_runs _ _) ?_
    intro b1 _
    split
    · exact ih j p g m rest' (by omega) apart.2.1 later (stand.less (by omega) le_rfl) keep
    · have e : (alloc.vec.Vec.deref v).val = v.val := Slice.from_val _ _
      refine WP.spec_bind (unit_runs (y := y) (z := z + (vs.flatMap fun v => v.val).length) world titled fit scale sealing
        (alloc.vec.Vec.deref v) (by rw [e]; exact stand.less (by omega) le_rfl) keep
        (by rw [e]; exact low v List.mem_cons_self) (by rw [e]; exact apart.1)) ?_
      rintro ⟨p1,g1,m1⟩ ⟨stand1,keep1,adds1,later1⟩
      simp only [uncurry_apply_pair] at stand1 keep1 adds1 later1 ⊢
      refine WP.spec_mono (ih j p1 g1 m1 rest' (by omega) apart.2.1 later stand1 keep1) ?_
      rintro ⟨h,u,q⟩ ⟨last,keep2,adds2,later2⟩
      exact ⟨last,keep2,adds1.trans adds2,later1.trans later2⟩

/-- What the replay leaves. `b` says whether a list was lifted. Without one nothing changes. -/
structure Resolved (o : graph.Graph) (M N H P E B : Nat) (ns : List Nat)
    (D : graph.Graph → budget.Meter → signature.origins.Directory → alloc.vec.Vec signature.origins.Cycle → Prop)
    (c : signature.Selection) (m : budget.Meter) (b : Bool) (h : graph.Graph) (d : signature.Selection) (u : budget.Meter) :
    Prop where
  adds : Adds o h
  later : Later m u
  home : Worded h M N ns
  frame : d = {c with answers := d.answers, forms := d.forms, cycles := d.cycles}
  count : d.answers.val.length = c.answers.val.length
  stored : ∀ x, some x ∈ d.answers.val → Shelved h x
  most : h.patterns.val.length ≤ 4 * (P + o.bodies.val.length) + 10
  few : u.failure = none → h.patterns.val.length + (u.max_storage.val - u.storage.val) ≤ P
  brief : u.failure = none → ∀ x, some x ∈ d.answers.val → Brief h B x.patterns
  forms : u.failure = none → ∃ n, n ≤ E ∧ Tabled d.forms (Headed h N H) n
  cycles : b = true → ∃ i, D h u i d.cycles
  plain : b = false → h = o ∧ d = c ∧ u = m

/-- **The replay of an operation returns for every meter.** -/
theorem resolve_runs (world : World o s f t R) (titled : Titled t o) (good : Good o c) (scale : Scale o c.system L M N H P E B)
    (home : Worded o M N ns) (answers : c.answers.val.length = c.system.equations.val.length)
    (forms : Tabled c.forms (Headed o N H) n) (once : (c.system.units.val.flatMap fun v => v.val).Nodup)
    (low : ∀ v ∈ c.system.units.val, ∀ k ∈ v.val, k.val < c.system.equations.val.length)
    (lists : o.patterns.val.length ≤ 4 * (P + o.bodies.val.length) + 10)
    (cap : m.failure = none → o.patterns.val.length + (m.max_storage.val - m.storage.val) + c.system.equations.val.length ≤ P)
    (entries : n + 7 * (m.max_work.val - m.work.val) ≤ E) (limit : m.max_storage.val ≤ H)
    (sealing : ∀ cs, Sealing o t c.system cs M N H P E B ns D)
    (start : signature.origins.Directory.new ⦃ i => D o m i c.cycles ⦄) :
    katlang_kernel.signature.replay.resolve o s t c m ⦃ b h d u => Resolved o M N H P E B ns D c m b h d u ⦄ := by
  have far := scale.walk
  have wide := scale.wide
  have first : (0#usize).val < o.patterns.val.length := scale.first
  unfold katlang_kernel.signature.replay.resolve
  refine WP.spec_bind (answered (l := 0#usize) first) ?_
  rintro absent ⟨j1,j2⟩
  have e : (alloc.vec.Vec.deref c.answers).val = c.answers.val := Slice.from_val _ _
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  refine WP.spec_bind (opening_loop (y := c.system) (Q := fun a => Shelved o a ∧ Brief o B a.patterns) (absent := absent)
    ⟨⟨by rw [j1]; exact first,by rw [j2]; exact first⟩,by rw [j2]; exact scale.old _ first⟩
    (alloc.vec.Vec.deref c.answers).val _ (alloc.vec.Vec.new Bool) (alloc.vec.Vec.new signature.Answer) false (rest_start _)
    (by rw [e]; simp) (by rw [e]; exact fun x mem => ⟨good.answers x mem,scale.old _ (good.answers x mem).2⟩) (by simp)
    (by simp) (by simp)) ?_
  rintro ⟨y1,classes,cells,lifted⟩ ⟨same,size,fine⟩
  simp only [uncurry_apply_pair] at same size fine ⊢
  subst same
  rw [e] at size
  cases lifted with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    exact returns rfl ⟨.refl o,.refl m,home,rfl,rfl,good.answers,lists,fun clear => by have := cap clear; omega,
      fun _ x mem => scale.old _ (good.answers x mem).2,fun _ => ⟨n,by omega,forms⟩,fun no => (nomatch no),
      fun _ => ⟨rfl,rfl,rfl⟩⟩
  | true =>
    simp only [ite_true,core.mem.replace]
    refine WP.spec_bind (show scope.Index.new signature.lists.Form ⦃ _ => True ⦄ from by
      obtain ⟨i,run,_⟩ := Ownership.empty signature.lists.Form
      exact returns run trivial) ?_
    intro i1 _
    simp only [uncurry_apply_pair]
    refine WP.spec_bind (lists_new_runs forms) ?_
    intro x listing
    refine WP.spec_bind start ?_
    intro i keep
    have v : (alloc.vec.Vec.deref c.system.units).val = c.system.units.val := Slice.from_val _ _
    have few : (c.system.units.val.flatMap fun v => v.val).length ≤ c.system.equations.val.length := by
      have once' : ((c.system.units.val.flatMap fun v => v.val).map UScalar.val).Nodup :=
        once.map fun a b eq => UScalar.eq_of_val_eq eq
      have := (List.subperm_of_subset once' (l₂ := List.range c.system.equations.val.length) (by
        intro i mem
        obtain ⟨k,hit,rfl⟩ := List.mem_map.mp mem
        obtain ⟨v,inside,hit⟩ := List.mem_flatMap.mp hit
        exact List.mem_range.mpr (low v inside k hit))).length_le
      simpa using this
    have stand : Standing o c.system classes M N H P E B ns ⟨classes,cells,x,i,c.cycles⟩ o m
        (0 + (c.system.units.val.flatMap fun v => v.val).length) 0 :=
      ⟨.refl o,home,⟨by show cells.val.length = _; rw [size]; simp [answers],fun a mem => (fine a mem).1⟩,rfl,lists,
        fun clear => by have := cap clear; omega,⟨H,n,le_rfl,listing,fun _ => rfl,by omega⟩,limit,
        fun _ a mem => (fine a mem).2⟩
    refine WP.spec_bind (units_loop (y := c.system) (z := 0) world titled good.system scale (sealing classes)
      (alloc.vec.Vec.deref c.system.units).val _ _ o m (rest_start _) (by rw [v]; simp) (by rw [v]; exact once)
      (by rw [v]; exact low) (by rw [v]; exact stand) keep) ?_
    rintro ⟨h,u,q⟩ ⟨last,keep1,adds1,later1⟩
    simp only [uncurry_apply_pair] at last keep1 adds1 later1 ⊢
    obtain ⟨K,n1,_,list1,same1,room1⟩ := last.tables
    have older : ∀ x, some x ∈ c.answers.val → Shelved h x := fun x mem => Shelved.adds (good.answers x mem) adds1
    have tables : u.failure = none → ∃ n, n ≤ E ∧ Tabled q.lists.forms (Headed h N H) n := fun clear =>
      ⟨n1,by omega,by have forms1 := list1.forms; rw [same1 clear] at forms1; exact forms1⟩
    have few1 : u.failure = none → h.patterns.val.length + (u.max_storage.val - u.storage.val) ≤ P := fun clear => by
      have := last.clean clear
      omega
    have brief1 : ∀ x, some x ∈ c.answers.val → Brief h B x.patterns := fun x mem =>
      (scale.old _ (good.answers x mem).2).adds (good.answers x mem).2 scale.shelf adds1
    have most : h.patterns.val.length ≤ 4 * (P + o.bodies.val.length) + 10 := by
      have := last.lists
      rwa [show h.bodies = o.bodies by rw [adds1.program]] at this
    by_cases clear : u.failure = none
    · rw [ite_eq_left ((clean_iff _).mpr clear)]
      refine WP.spec_bind (publish_runs last.home.shelf (by omega) older last.cells.stored) ?_
      rintro ⟨d,w⟩ ⟨later2,frame,count,all⟩
      simp only [uncurry_apply_pair] at later2 frame count all ⊢
      have storage := later2.storage
      refine returns rfl ⟨adds1,later1.trans later2,last.home,by rw [frame],count,fun x mem => ?_,most,
        fun _ => by have := few1 clear; rw [later2.max_storage]; omega,fun _ x mem => ?_,fun _ => tables clear,
        fun _ => ⟨q.first,(sealing classes).later _ _ _ _ _ _ keep1 (.refl h) later2⟩,fun no => (nomatch no)⟩
      · rcases all _ mem with old | ⟨a,hit,eq⟩
        · exact older x old
        · cases eq; exact last.cells.stored _ hit
      · rcases all _ mem with old | ⟨a,hit,eq⟩
        · exact brief1 x old
        · cases eq; exact last.neat clear _ hit
    · rw [ite_eq_right fun yes => clear ((clean_iff _).mp yes)]
      exact returns rfl ⟨adds1,later1,last.home,rfl,rfl,older,most,fun yes => absurd yes clear,fun yes => absurd yes clear,
        fun yes => absurd yes clear,fun _ => ⟨q.first,keep1⟩,fun no => (nomatch no)⟩

end RustM4.Configured.SourceReplaying
