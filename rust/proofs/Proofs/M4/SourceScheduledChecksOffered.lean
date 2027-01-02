import Proofs.M4.SourceScheduledChecksInspect

/-! The inspection first measures the greatest lexical height and collects
the written open target of each provider. A level that is met again adds
nothing to the table, so all providers together bound it. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}

private theorem zeros : ∀ (xs : List exposure.levels.Level) it v, Rest it xs →
    v.val.length + xs.length ≤ Usize.max →
      exposure.levels.Levels.height_loop0 it v ⦃ _ => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it v rest _
    rw [exposure.levels.Levels.height_loop0.eq_def,exhausted rest,bind_ok]
    quick
  | cons x xs ih =>
    intro it v rest room
    obtain ⟨jt,get,later⟩ := more rest
    simp only [List.length_cons] at room
    obtain ⟨w,put,eq⟩ := RustM2.push v 0#usize (by omega)
    rw [exposure.levels.Levels.height_loop0.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    rw [put,bind_ok]
    exact ih jt w later (by rw [eq,List.length_append,List.length_singleton]; omega)

private theorem above_loop {k o} (h : Climb s k o) : ∀ c,
    exposure.levels.above_loop o s c ⦃ _ => True ⦄ := by
  induction h with
  | top =>
    intro c
    rw [exposure.levels.above_loop.eq_def]
    quick
  | @up k i l read _ ih =>
    intro c
    rw [exposure.levels.above_loop.eq_def]
    simp only [lift,bind_ok]
    rw [(SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read,bind_ok]
    exact ih _

private theorem above_runs (q : Ground p s 302) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) : exposure.levels.above s i ⦃ _ => True ⦄ := by
  unfold exposure.levels.above
  cases q.climb i low with
  | @up _ _ l read rest =>
    rw [(SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read,bind_ok]
    exact above_loop rest _

private theorem depths_loop (q : Ground p s 302) : ∀ (xs : List graph.Instance) it v most,
    Rest it xs → (∀ i ∈ xs, i.val < p.bodies.val.length) →
      exposure.levels.Levels.height_loop1 it s.levels s.order s.earlier s.start s.regions s.unused
        s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads v most
        ⦃ _ => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it v most rest _
    rw [exposure.levels.Levels.height_loop1.eq_def,exhausted rest,bind_ok]
    quick
  | cons i xs ih =>
    intro it v most rest low
    obtain ⟨jt,get,later⟩ := more rest
    have here := low i List.mem_cons_self
    have next := fun w m => ih jt w m later fun j hit => low j (List.mem_cons_of_mem _ hit)
    rw [exposure.levels.Levels.height_loop1.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go level_runs q here as l _
    refine via (fun y => y.1 = jt) ?_ fun y same => ?_
    · cases l.parent with
      | none => exact returns rfl rfl
      | some j =>
        dsimp only
        refine via (fun _ => True) (returns rfl trivial) fun o _ => ?_
        refine via (fun _ => True) (by quick) fun d _ => ?_
        exact returns rfl rfl
    obtain ⟨kt,d⟩ := y
    cases same
    simp only [uncurry_apply_pair,lift,bind_ok]
    refine via (fun _ => True) (returns rfl trivial) fun y _ => ?_
    obtain ⟨o,back⟩ := y
    simp only [uncurry_apply_pair]
    refine via (fun _ => True) (by quick) fun w _ => ?_
    split
    · exact next w d
    · exact next w most

/-- The greatest number of levels around any place. -/
theorem height_runs (q : Ground p s 302) (l : exposure.levels.Levels) :
    exposure.levels.Levels.height l s ⦃ _ => True ⦄ := by
  unfold exposure.levels.Levels.height
  dsimp only
  rw [show core.slice.Slice.iter (alloc.vec.Vec.deref l.links) = .ok ⟨_,0⟩ from rfl,bind_ok]
  refine via (fun _ => True) (zeros _ _ _ (rest_start _) ?_) fun v _ => ?_
  · simp
  refine via (fun o => ∀ i, o = some i → i.val < p.bodies.val.length) ?_ fun o low => ?_
  · unfold scope.Scopes.first
    dsimp only
    refine via (fun o => o = s.order.val[0]?) (returns (by rfl) (by simp)) fun o same => ?_
    cases o with
    | none => exact returns rfl (by simp)
    | some i =>
      refine returns rfl fun j eq => ?_
      cases Option.some.inj eq
      exact q.listed i (List.mem_of_getElem? same.symm)
  refine via (fun _ => True) ?_ fun w _ => ?_
  · cases o with
    | none => quick
    | some i =>
      dsimp only
      go level_runs q (low i rfl) as l' read
      cases above : l'.parent with
      | none => quick
      | some j =>
        dsimp only
        simp only [lift,bind_ok]
        refine via (fun _ => True) (returns rfl trivial) fun y _ => ?_
        obtain ⟨o,back⟩ := y
        simp only [uncurry_apply_pair]
        cases o with
        | none => quick
        | some _ =>
          dsimp only
          refine via (fun _ => True) (above_runs q (parent_low q (low i rfl) read.1 above))
            fun _ _ => by quick
  rw [show core.slice.Slice.iter (alloc.vec.Vec.deref s.order) = .ok ⟨_,0⟩ from rfl,bind_ok]
  exact depths_loop q _ _ _ _ (rest_start _) (by simpa using q.listed)

/-- The table holds the providers of the levels met so far. -/
private structure Given (f : «structure».Facts) (t : scope.Index graph.Node) (xs : List Nat) :
    Prop where
  aligned : Aligned t
  once : xs.Nodup
  low : ∀ x ∈ xs, x < f.summaries.val.length
  keys : ∀ (i : graph.Instance), i.val ∈ xs → ∀ y, f.summaries.val[i.val]? = some y →
    ∀ q ∈ y.providers.val, ∃ n, Entry t i q.key n
  size : t.entries.val.length ≤ (xs.map (supply f)).sum

private theorem again {t : scope.Index graph.Node} (ok : Aligned t) {i : graph.Instance}
    (small : t.entries.val.length < Usize.max) :
    ∀ (xs : List «structure».Provider) it, Rest it xs → (∀ q ∈ xs, ∃ n, Entry t i q.key n) →
      exposure.checks.given_loop it i t ⦃ u => u = t ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it rest _
    rw [exposure.checks.given_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl rfl
  | cons q xs ih =>
    intro it rest known
    obtain ⟨jt,get,later⟩ := more rest
    rw [exposure.checks.given_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    obtain ⟨fresh,u,put,_,new,same⟩ := Ownership.insert ok i q.key q.written small
    have old : fresh = false := by
      cases fresh with
      | false => rfl
      | true => exact ((new.mp rfl) (known q List.mem_cons_self)).elim
    subst old
    simp only [Bool.false_eq_true,↓reduceIte] at same
    rw [put,bind_ok,uncurry_apply_pair,same]
    exact ih jt later fun x hit => known x (List.mem_cons_of_mem _ hit)

private theorem added {i : graph.Instance} : ∀ (xs : List «structure».Provider) it
    (t : scope.Index graph.Node), Rest it xs → Aligned t →
      t.entries.val.length + xs.length ≤ Usize.max →
        exposure.checks.given_loop it i t ⦃ u => Aligned u ∧
          (∀ a b n, Entry t a b n → Entry u a b n) ∧ (∀ q ∈ xs, ∃ n, Entry u i q.key n) ∧
            u.entries.val.length ≤ t.entries.val.length + xs.length ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it t rest ok _
    rw [exposure.checks.given_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨ok,fun _ _ _ h => h,by simp,by simp⟩
  | cons q xs ih =>
    intro it t rest ok room
    simp only [List.length_cons] at room
    obtain ⟨jt,get,later⟩ := more rest
    rw [exposure.checks.given_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    obtain ⟨fresh,u,put,good,new,same⟩ := Ownership.insert ok i q.key q.written (by omega)
    rw [put,bind_ok,uncurry_apply_pair]
    have facts : (∀ a b n, Entry t a b n → Entry u a b n) ∧ (∃ n, Entry u i q.key n) ∧
        u.entries.val.length ≤ t.entries.val.length + 1 := by
      cases fresh with
      | true =>
        simp only [↓reduceIte] at same
        exact ⟨fun a b n h => (same.2 a b n).mpr (.inl h),
          ⟨_,(same.2 _ _ _).mpr (.inr ⟨rfl,rfl,rfl⟩)⟩,by simp [same.1]⟩
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte] at same
        subst same
        refine ⟨fun _ _ _ h => h,?_,by omega⟩
        by_contra none
        exact absurd (new.mpr none) (by simp)
    obtain ⟨w,run,fine,keep,keys,size⟩ := finishes (ih jt u later good (by omega))
    refine returns run ⟨fine,fun a b n h => keep a b n (facts.1 a b n h),?_,by
      simp only [List.length_cons]; omega⟩
    intro x hit
    rcases List.mem_cons.mp hit with rfl | rest
    · obtain ⟨n,entry⟩ := facts.2.1
      exact ⟨n,keep _ _ _ entry⟩
    · exact keys x rest

private theorem below {xs : List Nat} {n : Nat} (once : xs.Nodup) (low : ∀ x ∈ xs, x < n)
    (w : Nat → Nat) : (xs.map w).sum ≤ ((List.range n).map w).sum := by
  obtain ⟨l,perm,sub⟩ := once.subperm (fun x hit => List.mem_range.mpr (low x hit) :
    xs ⊆ List.range n)
  rw [← (perm.map w).sum_eq]
  exact (sub.map w).sum_le_sum fun _ _ => Nat.zero_le _

/-- One level adds its providers at most once. -/
private theorem given_runs (h : Held p f) (enough : Supplied f) {t : scope.Index graph.Node}
    {xs : List Nat} (q : Given f t xs) {i : graph.Instance} (low : i.val < p.bodies.val.length) :
    exposure.checks.given f i t ⦃ u => ∃ ys, Given f u ys ⦄ := by
  unfold exposure.checks.given
  go summary_runs h low as y ⟨read,_⟩
  dsimp only
  rw [show core.slice.Slice.iter (alloc.vec.Vec.deref y.providers) = .ok ⟨_,0⟩ from rfl,bind_ok]
  have width : supply f i.val = y.providers.val.length := by simp [supply,read]
  by_cases met : i.val ∈ xs
  · have room : t.entries.val.length < Usize.max :=
      lt_of_le_of_lt (q.size.trans (below q.once q.low _)) enough
    obtain ⟨u,run,same⟩ := finishes (again q.aligned room y.providers.val
      ⟨alloc.vec.Vec.deref y.providers,0⟩ (by simp [Rest]) (q.keys i met y read))
    exact returns run ⟨xs,same ▸ q⟩
  · have fits : ((i.val :: xs).map (supply f)).sum < Usize.max :=
      lt_of_le_of_lt (below (List.nodup_cons.mpr ⟨met,q.once⟩) (by
        intro x hit
        rcases List.mem_cons.mp hit with rfl | old
        · rw [h.summaries]; exact low
        · exact q.low x old) _) enough
    simp only [List.map_cons,List.sum_cons,width] at fits
    have size := q.size
    obtain ⟨u,run,fine,keep,keys,bound⟩ := finishes (added (i := i) y.providers.val
      ⟨alloc.vec.Vec.deref y.providers,0⟩ t (by simp [Rest]) q.aligned (by omega))
    refine returns run ⟨i.val :: xs,fine,List.nodup_cons.mpr ⟨met,q.once⟩,?_,?_,?_⟩
    · intro x hit
      rcases List.mem_cons.mp hit with rfl | old
      · rw [h.summaries]; exact low
      · exact q.low x old
    · intro j hit z got r mem
      rcases List.mem_cons.mp hit with same | old
      · cases UScalar.eq_of_val_eq same
        cases Option.some.inj (read.symm.trans got)
        exact keys r mem
      · obtain ⟨n,entry⟩ := q.keys j old z got r mem
        exact ⟨n,keep _ _ _ entry⟩
    · simp only [List.map_cons,List.sum_cons,width]
      omega

private theorem listed_loop (h : Held p f) (enough : Supplied f) :
    ∀ (xs : List graph.Instance) it t ys, Rest it xs → (∀ i ∈ xs, i.val < p.bodies.val.length) →
      Given f t ys → exposure.checks.targets_loop0 it f t ⦃ u => ∃ zs, Given f u zs ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it t ys rest _ q
    rw [exposure.checks.targets_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨ys,q⟩
  | cons i xs ih =>
    intro it t ys rest low q
    obtain ⟨jt,get,later⟩ := more rest
    rw [exposure.checks.targets_loop0.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go given_runs h enough q (low i List.mem_cons_self) as u ⟨zs,next⟩
    exact ih jt u zs later (fun j hit => low j (List.mem_cons_of_mem _ hit)) next

private theorem around_loop (ground : Ground p s 302) (h : Held p f) (enough : Supplied f)
    {k o} (up : Climb s k o) : ∀ t ys, Given f t ys →
      exposure.checks.targets_loop1 o s.levels s.order s.earlier s.start s.regions s.unused
        s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads f t
        ⦃ _ => True ⦄ := by
  induction up with
  | top =>
    intro t ys _
    rw [exposure.checks.targets_loop1.eq_def]
    quick
  | @up k i l read _ ih =>
    intro t ys q
    have low : i.val < p.bodies.val.length :=
      ground.levels ▸ (List.getElem?_eq_some_iff.mp read).choose
    rw [exposure.checks.targets_loop1.eq_def]
    dsimp only
    go given_runs h enough q low as u ⟨zs,next⟩
    rw [(SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read,bind_ok]
    exact ih u zs next

private theorem first_runs (q : Ground p s 302) :
    scope.Scopes.first s ⦃ o => ∀ i, o = some i → i.val < p.bodies.val.length ⦄ := by
  unfold scope.Scopes.first
  dsimp only
  refine via (fun o => o = s.order.val[0]?) (returns (by rfl) (by simp)) fun o same => ?_
  cases o with
  | none => exact returns rfl (by simp)
  | some i =>
    refine returns rfl fun j eq => ?_
    cases Option.some.inj eq
    exact q.listed i (List.mem_of_getElem? same.symm)

/-- The written target of every provider. -/
theorem targets_runs (ground : Ground p s 302) (h : Held p f) (enough : Supplied f) :
    exposure.checks.targets s f ⦃ _ => True ⦄ := by
  unfold exposure.checks.targets
  obtain ⟨t,new,ok,nil,_⟩ := Ownership.empty graph.Node
  rw [new,bind_ok]
  dsimp only
  rw [show core.slice.Slice.iter (alloc.vec.Vec.deref s.order) = .ok ⟨_,0⟩ from rfl,bind_ok]
  have start : Given f t [] := ⟨ok,List.nodup_nil,by simp,by simp,by simp [nil]⟩
  go listed_loop h enough s.order.val ⟨alloc.vec.Vec.deref s.order,0⟩ t [] (by simp [Rest])
    ground.listed start as u ⟨zs,q⟩
  go first_runs ground as o low
  refine via (fun o => ∃ k, Climb s k o) ?_ fun o up => ?_
  · cases o with
    | none => exact returns rfl ⟨0,.top 0⟩
    | some i =>
      dsimp only
      cases ground.climb i (low i rfl) with
      | @up _ _ l read rest =>
        rw [(SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read,bind_ok]
        exact returns rfl ⟨_,rest⟩
  · exact around_loop ground h enough up.choose_spec u zs q

/-- The reads of the loaded clauses, where the program has any. -/
def loaded (g : graph.Graph) (around : signature.roles.References) (e : exposure.Exposure)
    (c : signature.Selection) (m : budget.Meter) : Result (budget.Meter × exposure.clause.Reads) := do
  let empty ← alloc.vec.Vec.is_empty around.scopes.regions
  if empty then
    let reads ← exposure.clause.Reads.none
    .ok (m,reads)
  else
    let (reads,next) ← exposure.clause.read g around e c m
    .ok (next,reads)

/-- The loop of the check, from one state of its walk. -/
def walked (g : graph.Graph) (around : signature.roles.References) (e : exposure.Exposure)
    (w : exposure.checks.Walk) :
    Result (alloc.vec.Vec exposure.checks.Denied × exposure.crossing.Crossings) :=
  exposure.checks.Exposure.check_loop e.complete e.members e.provisional e.rows e.levels
    e.solved g around.scopes.levels around.scopes.order around.scopes.earlier around.scopes.start
    around.scopes.regions around.scopes.unused around.scopes.sites around.scopes.properties
    around.scopes.captures around.scopes.inferred around.scopes.excluded around.scopes.indexed
    around.scopes.module_reads around.facts around.map w

/-- The clauses of a program with regions are read. -/
def Reading : Prop :=
  ∀ l a b d g s r e m i, Exposed l a b d g s r e m i → s.regions.val ≠ [] →
    ∃ y, exposure.clause.read g {scopes := s, facts := b.facts, map := b.map} e b.selection m =
      .ok y

/-- The loop returns from its first state, and it denies stored reads. -/
def Walking : Prop :=
  ∀ l a b d g s r e m i, Exposed l a b d g s r e m i →
    ∀ next reads, loaded g {scopes := s, facts := b.facts, map := b.map} e b.selection m =
        .ok (next,reads) →
      ∀ n, exposure.levels.Levels.height e.levels s = .ok n →
        ∀ ts, exposure.checks.targets s b.facts = .ok ts →
          ∀ u, scope.Index.new Unit = .ok u → ∀ k, scope.Index.new Usize = .ok k →
            ∀ w, walk.Pending.push ⟨alloc.vec.Vec.new exposure.checks.Task,0#usize⟩ (.Body i) =
                .ok w →
              ∃ xs c, walked g {scopes := s, facts := b.facts, map := b.map} e
                  { work := w, bodies := u, nodes := u, bundles := u, targets := ts
                    denied := alloc.vec.Vec.new exposure.checks.Denied
                    paths :=
                      { clock := next, reads, limit := core.num.Usize.saturating_add n 1#usize
                        paths := alloc.vec.Vec.new exposure.crossing.Path, known := k
                        owners := u } } = .ok (xs,c) ∧
                ∀ x ∈ xs.val, x.read.val < g.nodes.val.length

/-- The check returns once the clauses are read and its loop returns. -/
theorem checking (read : Reading) (loops : Walking) : Checking := by
  intro l a b d g s r e m i h
  have v := h.toJudged.toCovered.view
  have empty : alloc.vec.Vec.is_empty s.regions = .ok (decide (s.regions.val.length = 0)) := by
    simp [alloc.vec.Vec.is_empty]
  obtain ⟨t,reads,given⟩ : ∃ t y, loaded g {scopes := s, facts := b.facts, map := b.map} e
      b.selection m = .ok (t,y) := by
    unfold loaded
    dsimp only
    rw [empty,bind_ok]
    split
    · obtain ⟨t,new,_⟩ := Ownership.empty exposure.clause.Piece
      unfold exposure.clause.Reads.none
      rw [new,bind_ok,bind_ok]
      exact ⟨_,_,rfl⟩
    · next some' =>
        obtain ⟨⟨q,t⟩,call⟩ := read l a b d g s r e m i h (by simpa using some')
        rw [call,bind_ok]
        exact ⟨t,q,rfl⟩
  obtain ⟨n,high,_⟩ := finishes (height_runs v.ground e.levels)
  obtain ⟨ts,all,_⟩ := finishes (targets_runs v.ground v.held h.facts.providers)
  obtain ⟨u,one,_⟩ := Ownership.empty Unit
  obtain ⟨k,two,_⟩ := Ownership.empty Usize
  obtain ⟨p,made,start⟩ := finishes (stack_new (α := exposure.checks.Task) fun _ => True)
  have same : p = ⟨alloc.vec.Vec.new exposure.checks.Task,0#usize⟩ := by
    unfold walk.Pending.new at made
    simpa using made.symm
  obtain ⟨w,task,_⟩ := finishes (SourceScheduledSettlement.push_runs start
    (by have := SourceScheduledSettlement.small_max; omega) (y := .Body i) trivial)
  obtain ⟨xs,c,run,low⟩ :=
    loops l a b d g s r e m i h t reads given n high ts all u one k two w (same ▸ task)
  refine ⟨xs,c.clock,?_,low⟩
  unfold loaded at given
  unfold walked at run
  unfold exposure.checks.Exposure.check exposure.crossing.Crossings.new
  dsimp only at given run ⊢
  rw [empty,bind_ok] at given ⊢
  rw [given,bind_ok,uncurry_apply_pair,high,bind_ok]
  simp only [lift,bind_ok]
  rw [made,bind_ok,one,bind_ok,all,bind_ok,two]
  simp only [bind_ok]
  rw [task,bind_ok,run,bind_ok]
  rfl

end RustM4.Configured.SourceScheduledChecks
