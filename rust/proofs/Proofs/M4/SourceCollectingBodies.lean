import Proofs.M4.SourceCollectingRefused

/-! The bodies of the metered collection, in the order of the levels, and
the whole collection. -/

namespace RustM4.Configured.SourceCollecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {paths : Access.Site} {F T : Access.Flow} {N j d : Nat}

private theorem rows_loop (h : Mapped p g s f map) {i : graph.Instance}
    (site : i.val < p.bodies.val.length) (root : Option graph.Instance) (xs : List graph.Node) :
    ∀ {it : core.slice.iter.Iter graph.Node} {F : Access.Flow}, Rest it xs →
      (∀ x ∈ xs, Stored g x) → Grows g s paths N F 0 0 →
        katlang_kernel.exposure.collect.Flow.body_loop0 it F g s f map i root i
          ⦃ t => After g s paths N F 0 0 t ⦄ := by
  induction xs with
  | nil =>
    intro it F tail _ v
    rw [katlang_kernel.exposure.collect.Flow.body_loop0.eq_def,exhausted tail,bind_ok]
    exact returns rfl v.still
  | cons x xs ih =>
    intro it F tail all v
    obtain ⟨jt,get,rest⟩ := more tail
    have here := v.own h site
    rw [katlang_kernel.exposure.collect.Flow.body_loop0.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    refine via (fun y : Option graph.Instance × core.slice.iter.Iter graph.Node × Bool =>
      y.1 = root ∧ y.2.1 = jt) ?_ ?_
    · cases root with
      | none => exact returns rfl ⟨rfl,rfl⟩
      | some r =>
        refine via (fun _ => True) (by quick) fun b _ => ?_
        exact returns rfl ⟨rfl,rfl⟩
    · rintro ⟨a,b,d⟩ ⟨one,two⟩
      dsimp only at one two
      subst one two
      simp only [uncurry_apply_pair]
      refine via (fun y : Access.Flow × exposure.Slot => After g s paths N F 0 0 y.1 ∧
        y.2.val < y.1.sets.val.length) ?_ ?_
      · split
        · obtain ⟨⟨b,u⟩,run,plain,paid⟩ := finishes (v.spend_runs 1#usize)
          have one : (1#usize : Usize).val = 1 := rfl
          rw [run,bind_ok]
          simp only [uncurry_apply_pair]
          cases b with
          | false => exact returns rfl ⟨plain,here⟩
          | true =>
          have next := (paid rfl).2.weaken (i := 2) (e := 0) (by omega) (Nat.zero_le _)
          simp only [↓reduceIte]
          go next.flow.slot_runs (o := .At i) (by
            change i.val < F.levels.links.val.length
            rw [v.links,h.wide,h.count]
            exact site) as ⟨y,t⟩ ⟨good,low⟩
          simp only [uncurry_apply_pair]
          go good.flow.row_runs (x := y) low as w noted
          have both := (next.then good).then noted
          go noted.flow.edge_runs (i := y) (r := i) low (here.trans_le both.size) as u last
          exact returns rfl ⟨both.then last,low.trans_le last.size⟩
        · exact returns rfl ⟨v.still,here⟩
      · rintro ⟨t,y⟩ ⟨good,low⟩
        dsimp only at good low
        simp only [uncurry_apply_pair]
        go expression_runs h good.flow site low (all x List.mem_cons_self) as u more
        have both := good.then more
        obtain ⟨z,run,last⟩ := finishes (ih rest
          (fun y hit => all y (List.mem_cons_of_mem x hit)) both.flow)
        exact returns run (both.then last)

private theorem arms_loop (h : Mapped p g s f map) {i : graph.Instance}
    (site : i.val < p.bodies.val.length) (xs : List graph.Arm) :
    ∀ {it : core.slice.iter.Iter graph.Arm} {F : Access.Flow}, Rest it xs →
      (∀ x ∈ xs, x.body.val < g.bodies.val.length) → Grows g s paths N F 0 0 →
        katlang_kernel.exposure.collect.Flow.body_loop3 it F i ⦃ t => After g s paths N F 0 0 t ⦄ := by
  induction xs with
  | nil =>
    intro it F tail _ v
    rw [katlang_kernel.exposure.collect.Flow.body_loop3.eq_def,exhausted tail,bind_ok]
    exact returns rfl v.still
  | cons x xs ih =>
    intro it F tail all v
    obtain ⟨jt,get,rest⟩ := more tail
    rw [katlang_kernel.exposure.collect.Flow.body_loop3.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    go v.edge_runs (i := x.body) (r := i) ((all x List.mem_cons_self).trans_le v.slots)
      (v.own h site) as t good
    obtain ⟨z,run,last⟩ := finishes (ih rest (fun y hit => all y (List.mem_cons_of_mem x hit))
      good.flow)
    exact returns run (good.then last)

/-- Every copy of the row loop is the first one. -/
theorem rows_same :
    @katlang_kernel.exposure.collect.Flow.body_loop1 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop2 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop4 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop5 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop6 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop7 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop9 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop10 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop11 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop12 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop14 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop15 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop16 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop17 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop19 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop20 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop21 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop22 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop24 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop25 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop26 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop27 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop29 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop30 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop31 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop32 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop34 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop35 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop36 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop37 = @katlang_kernel.exposure.collect.Flow.body_loop0 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop39 = @katlang_kernel.exposure.collect.Flow.body_loop0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_⟩
  · delta katlang_kernel.exposure.collect.Flow.body_loop1 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop2 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop4 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop5 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop6 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop7 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop9 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop10 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop11 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop12 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop14 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop15 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop16 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop17 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop19 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop20 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop21 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop22 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop24 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop25 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop26 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop27 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop29 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop30 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop31 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop32 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop34 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop35 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop36 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop37 katlang_kernel.exposure.collect.Flow.body_loop0; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop39 katlang_kernel.exposure.collect.Flow.body_loop0; rfl

/-- Every copy of the loop over the arms is the first one. -/
theorem arms_same :
    @katlang_kernel.exposure.collect.Flow.body_loop8 = @katlang_kernel.exposure.collect.Flow.body_loop3 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop13 = @katlang_kernel.exposure.collect.Flow.body_loop3 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop18 = @katlang_kernel.exposure.collect.Flow.body_loop3 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop23 = @katlang_kernel.exposure.collect.Flow.body_loop3 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop28 = @katlang_kernel.exposure.collect.Flow.body_loop3 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop33 = @katlang_kernel.exposure.collect.Flow.body_loop3 ∧
    @katlang_kernel.exposure.collect.Flow.body_loop38 = @katlang_kernel.exposure.collect.Flow.body_loop3 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · delta katlang_kernel.exposure.collect.Flow.body_loop8 katlang_kernel.exposure.collect.Flow.body_loop3; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop13 katlang_kernel.exposure.collect.Flow.body_loop3; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop18 katlang_kernel.exposure.collect.Flow.body_loop3; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop23 katlang_kernel.exposure.collect.Flow.body_loop3; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop28 katlang_kernel.exposure.collect.Flow.body_loop3; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop33 katlang_kernel.exposure.collect.Flow.body_loop3; rfl
  · delta katlang_kernel.exposure.collect.Flow.body_loop38 katlang_kernel.exposure.collect.Flow.body_loop3; rfl

/-- One body is collected. -/
private theorem body_runs (h : Mapped p g s f map) (v : Grows g s paths N F 0 0)
    {i : graph.Instance} (site : i.val < p.bodies.val.length)
    (aims : ∀ a ys, g.bodies.val[i.val]? = some a → g.rows.val[a.opens.val]? = some ys →
      ∀ x ∈ ys.val, Aim p g map x) (root : Option graph.Instance) :
    katlang_kernel.exposure.collect.Flow.body F g s f map i root ⦃ t => After g s paths N F 0 0 t ⦄ := by
  have here := v.own h site
  unfold katlang_kernel.exposure.collect.Flow.body
  simp only [rows_same,arms_same]
  go h.body site as a ⟨read,low⟩
  go level_runs h.ground site as l ⟨level,_⟩
  have rows {T : Access.Flow} (good : After g s paths N F 0 0 T) :
      (do
        let xs ← graph.Graph.bundle_items g a.output
        let it ← SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter xs
        katlang_kernel.exposure.collect.Flow.body_loop0 it T g s f map i root i)
        ⦃ t => After g s paths N F 0 0 t ⦄ := by
    obtain ⟨ys,row,_,stored⟩ := h.toView.row_read (listed g) low.2.1
    go SourceScheduledChecks.bundle_runs low.2.1 as xs ⟨r,row',eq⟩
    cases Option.some.inj (row.symm.trans row')
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    obtain ⟨t,run,last⟩ := finishes (rows_loop h site root ys.val (it := ⟨xs,0⟩)
      (by simp [Rest,eq]) stored good.flow)
    exact returns run (good.then last)
  have arms {T : Access.Flow} (good : After g s paths N F 0 0 T) :
      (do
        let it ← core.slice.Slice.iter (alloc.vec.Vec.deref a.arms)
        katlang_kernel.exposure.collect.Flow.body_loop3 it T i)
        ⦃ t => After g s paths N F 0 0 t ⦄ := by
    simp only [core.slice.Slice.iter,bind_ok]
    obtain ⟨t,run,last⟩ := finishes (arms_loop h site a.arms.val
      (it := ⟨alloc.vec.Vec.deref a.arms,0⟩) (by simp [Rest])
      (fun x hit => (low.2.2.2.2.2 x hit).1) good.flow)
    exact returns run (good.then last)
  have through {T : Access.Flow} (good : After g s paths N F 0 0 T) {x : graph.Node}
      {b d : Bool} (eq : a.kind = .Alias x b d) :
      (do
        let u ← katlang_kernel.exposure.collect.Flow.expression T g s f map (i,i) x
        if b then katlang_kernel.exposure.paths.Flow.reference u g s f map i x else Result.ok u)
        ⦃ t => After g s paths N F 0 0 t ⦄ := by
    have target : x.val < g.nodes.val.length := by
      have := low.2.2.2.2.1
      rw [eq] at this
      exact this
    go expression_runs h good.flow site (here.trans_le good.size) target as u next
    have both := good.then next
    split
    · obtain ⟨t,run,last⟩ := finishes (reference_runs h both.flow site target)
      exact returns run (both.then last)
    · exact returns rfl both
  have opened := opens_runs h v site aims
  have seat := h.seats l (List.mem_of_getElem? level)
  unfold SourceScheduledChecks.Seated at seat
  cases eq : l.ingress with
  | none =>
    dsimp only
    go opened as t good
    cases kind : a.kind
    case Family => exact arms good
    case Alias x b d => exact through good kind
    all_goals exact rows good
  | some y =>
    rw [eq] at seat
    cases y
    case Member m =>
      dsimp only at seat ⊢
      go h.recovered_runs seat as r low'
      cases (r != m) with
      | true =>
        simp only [↓reduceIte]
        go member_read h v low' here as t good
        cases kind : a.kind
        case Alias x b d =>
          have target : x.val < g.nodes.val.length := by
            have := low.2.2.2.2.1
            rw [kind] at this
            exact this
          dsimp only
          split
          · obtain ⟨t,run,last⟩ := finishes (reference_runs h good.flow site target)
            exact returns run (good.then last)
          · exact returns rfl good
        all_goals exact returns rfl good
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte]
        go opened as t good
        cases kind : a.kind
        case Family => exact arms good
        case Alias x b d => exact through good kind
        all_goals exact rows good
    all_goals
      dsimp only
      go opened as t good
      cases kind : a.kind
      case Family => exact arms good
      case Alias x b d => exact through good kind
      all_goals exact rows good

private theorem held_loop (h : Mapped p g s f map) {i q : graph.Instance}
    (site : i.val < p.bodies.val.length) (low : q.val < p.bodies.val.length)
    (xs : List graph.Node) :
    ∀ {it : core.slice.iter.Iter graph.Node} {F : Access.Flow}, Rest it xs →
      (∀ x ∈ xs, Stored g x) → Grows g s paths N F 0 0 →
        katlang_kernel.exposure.collect.Flow.collect_loop0_loop0_loop0 it F g s.levels s.order s.earlier
          s.start s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed
          s.module_reads f map i q ⦃ t => After g s paths N F 0 0 t ⦄ := by
  induction xs with
  | nil =>
    intro it F tail _ v
    rw [katlang_kernel.exposure.collect.Flow.collect_loop0_loop0_loop0.eq_def,exhausted tail,bind_ok]
    exact returns rfl v.still
  | cons x xs ih =>
    intro it F tail all v
    obtain ⟨jt,get,rest⟩ := more tail
    rw [katlang_kernel.exposure.collect.Flow.collect_loop0_loop0_loop0.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    go expression_runs h v site (v.own h low) (all x List.mem_cons_self) as t good
    obtain ⟨z,run,last⟩ := finishes (ih rest (fun y hit => all y (List.mem_cons_of_mem x hit))
      good.flow)
    exact returns run (good.then last)

private theorem members_loop (h : Mapped p g s f map) {i : graph.Instance}
    (site : i.val < p.bodies.val.length) (xs : List graph.Member) :
    ∀ {it : core.slice.iter.Iter graph.Member} {F : Access.Flow}, Rest it xs →
      (∀ x ∈ xs, x.val < p.members.val.length) → Grows g s paths N F 0 0 →
        katlang_kernel.exposure.collect.Flow.collect_loop0_loop0 it F g s.levels s.order s.earlier s.start
          s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed
          s.module_reads f map i ⦃ t => After g s paths N F 0 0 t ⦄ := by
  induction xs with
  | nil =>
    intro it F tail _ v
    rw [katlang_kernel.exposure.collect.Flow.collect_loop0_loop0.eq_def,exhausted tail,bind_ok]
    exact returns rfl v.still
  | cons x xs ih =>
    intro it F tail all v
    obtain ⟨jt,get,rest⟩ := more tail
    have again {T : Access.Flow} (a : After g s paths N F 0 0 T) :
        katlang_kernel.exposure.collect.Flow.collect_loop0_loop0 jt T g s.levels s.order s.earlier s.start
          s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed
          s.module_reads f map i ⦃ t => After g s paths N F 0 0 t ⦄ := by
      obtain ⟨z,run,last⟩ := finishes (ih rest
        (fun y hit => all y (List.mem_cons_of_mem x hit)) a.flow)
      exact returns run (a.then last)
    rw [katlang_kernel.exposure.collect.Flow.collect_loop0_loop0.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    go h.property (all x List.mem_cons_self) as q ⟨body,_⟩
    go h.body body as a ⟨_,low⟩
    refine via (fun y : core.slice.iter.Iter graph.Member × Bool => y.1 = jt) ?_ ?_
    · cases a.assignment with
      | none => exact returns rfl rfl
      | some d =>
        refine via (fun _ => True) (by quick) fun b _ => ?_
        exact returns rfl rfl
    · rintro ⟨y,b⟩ same
      dsimp only at same
      subst same
      simp only [uncurry_apply_pair]
      split
      · obtain ⟨ys,row,_,stored⟩ := h.toView.row_read (listed g) low.2.1
        go SourceScheduledChecks.bundle_runs low.2.1 as zs ⟨r,row',eq⟩
        cases Option.some.inj (row.symm.trans row')
        simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
        go held_loop h site body ys.val (it := ⟨zs,0⟩) (by simp [Rest,eq]) stored v as t good
        exact again good
      · exact again v.still

private theorem order_loop (h : Mapped p g s f map) (root : Option graph.Instance)
    (xs : List graph.Instance) :
    ∀ {it : core.slice.iter.Iter graph.Instance} {F : Access.Flow}, Rest it xs →
      (∀ i ∈ xs, i.val < p.bodies.val.length) →
      (∀ i ∈ xs, ∀ a ys, g.bodies.val[i.val]? = some a → g.rows.val[a.opens.val]? = some ys →
        ∀ x ∈ ys.val, Aim p g map x) → Grows g s paths N F 0 0 →
          katlang_kernel.exposure.collect.Flow.collect_loop0 it F g s.levels s.order s.earlier s.start
            s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed
            s.module_reads f map root ⦃ t => After g s paths N F 0 0 t ⦄ := by
  induction xs with
  | nil =>
    intro it F tail _ _ v
    rw [katlang_kernel.exposure.collect.Flow.collect_loop0.eq_def,exhausted tail,bind_ok]
    exact returns rfl v.still
  | cons i xs ih =>
    intro it F tail all aims v
    obtain ⟨jt,get,rest⟩ := more tail
    have site := all i List.mem_cons_self
    rw [katlang_kernel.exposure.collect.Flow.collect_loop0.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨⟨b,u⟩,run,plain,_⟩ := finishes (v.spend_runs 1#usize)
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    cases b with
    | false => exact returns rfl plain
    | true =>
      simp only [↓reduceIte]
      go body_runs h plain.flow site (aims i List.mem_cons_self) root as t good
      go h.body site as a ⟨read,_⟩
      simp only [core.slice.Slice.iter,bind_ok]
      go members_loop h site a.properties.val (it := ⟨alloc.vec.Vec.deref a.properties,0⟩)
        (by simp [Rest]) (h.declared a (List.mem_of_getElem? read)) good.flow as y more
      have both := (plain.then good).then more
      obtain ⟨z,run,last⟩ := finishes (ih rest (fun y hit => all y (List.mem_cons_of_mem i hit))
        (fun y hit => aims y (List.mem_cons_of_mem i hit)) both.flow)
      exact returns run (both.then last)

/-- The whole collection returns. -/
theorem collects_runs (h : Mapped p g s f map) (v : Grows g s paths N F 0 0)
    (aims : ∀ i ∈ s.order.val, ∀ a ys, g.bodies.val[i.val]? = some a →
      g.rows.val[a.opens.val]? = some ys → ∀ x ∈ ys.val, Aim p g map x)
    (root : Option graph.Instance) :
    katlang_kernel.exposure.collect.Flow.collect F g s f map root
      ⦃ t => After g s paths N F 0 0 t ⦄ := by
  unfold katlang_kernel.exposure.collect.Flow.collect
  simp only [core.slice.Slice.iter,bind_ok]
  exact order_loop h root s.order.val (it := ⟨alloc.vec.Vec.deref s.order,0⟩) (by simp [Rest])
    h.ground.listed aims v

end RustM4.Configured.SourceCollecting
