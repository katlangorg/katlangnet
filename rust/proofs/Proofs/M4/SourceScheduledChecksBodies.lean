import Proofs.M4.SourceScheduledChecksOpens

/-! The bodies of the program, in the order of the levels. Each one adds a
bounded number of entries that no unit pays for. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {paths : Access.Site} {F T : Access.Flow} {c n k : Nat}

/-- A row of the root gets a slot of its own. -/
private theorem Grows.row_runs (h : Grows g s paths c F n) (room : n < Usize.max)
    {x : exposure.Slot} (low : x.val < F.sets.val.length) :
    alloc.vec.Vec.push F.row_slots x ⦃ v => After g s paths c F (n+1)
      {F with row_slots := v} ⦄ := by
  obtain ⟨k,small,fits⟩ := h.low
  obtain ⟨w,push,eq⟩ := RustM2.push F.row_slots x (by have := small.slots; omega)
  have rows : ∀ j ∈ w.val, j.val < F.sets.val.length := by
    intro j hit
    rw [eq] at hit
    rcases List.mem_append.mp hit with old | last
    · exact h.rows j old
    · cases List.mem_singleton.mp last
      exact low
  refine returns push ⟨{h with
    rows := rows
    low := ⟨k+1,⟨small.sets.trans (Nat.le_succ k),
      fun q hit => (small.readers q hit).trans (Nat.le_succ k),?_,
      small.bundles.trans (Nat.le_succ k),small.joined.trans (Nat.le_succ k),
      small.accepted.trans (Nat.le_succ k)⟩,by dsimp only; omega⟩},le_rfl,le_rfl,le_rfl⟩
  have := small.slots
  simp only [eq,List.length_append,List.length_singleton]
  omega

private theorem Mapped.rows_loop (h : Mapped p g s f map) (thin : Narrow g k)
    (space : (k + 2) * c + 1 ≤ Usize.max) {i : graph.Instance}
    (site : i.val < p.bodies.val.length) (root : Option graph.Instance) (xs : List graph.Node) :
    ∀ {it : core.slice.iter.Iter graph.Node} {F : Access.Flow} {n : Nat}, Rest it xs →
      (∀ x ∈ xs, Stored g x) → Grows g s paths c F n → n + 3 * xs.length < Usize.max →
        exposure.collect.Flow.body_loop0 it F g s f map i root i
          ⦃ t => After g s paths c F (n + 3 * xs.length) t ⦄ := by
  induction xs with
  | nil =>
    intro it F n tail _ v _
    rw [exposure.collect.Flow.body_loop0.eq_def,exhausted tail,bind_ok]
    exact returns rfl v.still
  | cons x xs ih =>
    intro it F n tail all v room
    obtain ⟨jt,get,rest⟩ := more tail
    simp only [List.length_cons] at room ⊢
    have here : i.val < F.sets.val.length :=
      (h.count ▸ site : i.val < g.bodies.val.length).trans_le v.slots
    rw [exposure.collect.Flow.body_loop0.eq_def,get,bind_ok]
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
      refine via (fun y : Access.Flow × exposure.Slot => After g s paths c F (n+3) y.1 ∧
        y.2.val < y.1.sets.val.length) ?_ ?_
      · split
        · go work_charge F.clock 1#usize as ⟨paid,clock⟩ bill
          simp only [uncurry_apply_pair]
          have charged := v.later bill.later
          cases paid
          · exact returns rfl ⟨charged.weaken (by omega),here⟩
          simp only [↓reduceIte]
          go charged.flow.slot_runs (by omega) (o := .At i) (by
            change i.val < F.levels.links.val.length
            rw [v.links,h.wide,h.count]
            exact site) as ⟨y,t⟩ ⟨good,at_,size⟩
          have low : y.val < t.sets.val.length := by omega
          simp only [uncurry_apply_pair]
          go good.flow.row_runs (by omega) (x := y) low as w next
          have both := (charged.then good).then next
          go next.flow.edge_runs (by omega) (i := y) (j := i) low (here.trans_le good.size)
            as u ⟨last,same,_⟩
          exact returns rfl ⟨both.then last,by dsimp only at same ⊢; rw [same]; exact low⟩
        · exact returns rfl ⟨(v.weaken (Nat.le_add_right n 3)).still,here⟩
      · rintro ⟨t,y⟩ ⟨good,low⟩
        dsimp only at good low
        simp only [uncurry_apply_pair]
        go h.expression_runs thin good.flow (by omega) space site low (all x List.mem_cons_self)
          as u more
        have both := good.then more
        obtain ⟨z,run,last⟩ := finishes (ih rest
          (fun y hit => all y (List.mem_cons_of_mem x hit)) both.flow (by omega))
        exact returns run ((both.then last).weaken (by omega))

private theorem Mapped.arms_loop (h : Mapped p g s f map) {i : graph.Instance}
    (site : i.val < p.bodies.val.length) (xs : List graph.Arm) :
    ∀ {it : core.slice.iter.Iter graph.Arm} {F : Access.Flow} {n : Nat}, Rest it xs →
      (∀ x ∈ xs, x.body.val < g.bodies.val.length) → Grows g s paths c F n →
        n + xs.length < Usize.max →
          exposure.collect.Flow.body_loop3 it F i ⦃ t => After g s paths c F (n + xs.length) t ⦄ := by
  induction xs with
  | nil =>
    intro it F n tail _ v _
    rw [exposure.collect.Flow.body_loop3.eq_def,exhausted tail,bind_ok]
    exact returns rfl v.still
  | cons x xs ih =>
    intro it F n tail all v room
    obtain ⟨jt,get,rest⟩ := more tail
    simp only [List.length_cons] at room ⊢
    rw [exposure.collect.Flow.body_loop3.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    go v.edge_runs (by omega) (i := x.body) (j := i)
      ((all x List.mem_cons_self).trans_le v.slots)
      ((h.count ▸ site : i.val < g.bodies.val.length).trans_le v.slots) as t ⟨good,_⟩
    obtain ⟨z,run,last⟩ := finishes (ih rest (fun y hit => all y (List.mem_cons_of_mem x hit))
      good.flow (by omega))
    exact returns run ((good.then last).weaken (by omega))

/-- Every copy of the row loop is the first one. -/
private theorem rows_same :
    @exposure.collect.Flow.body_loop1 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop2 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop4 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop5 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop6 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop7 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop9 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop10 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop11 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop12 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop14 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop15 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop16 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop17 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop19 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop20 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop21 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop22 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop24 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop25 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop26 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop27 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop29 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop30 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop31 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop32 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop34 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop35 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop36 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop37 = @exposure.collect.Flow.body_loop0 ∧
    @exposure.collect.Flow.body_loop39 = @exposure.collect.Flow.body_loop0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · delta exposure.collect.Flow.body_loop1 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop2 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop4 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop5 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop6 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop7 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop9 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop10 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop11 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop12 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop14 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop15 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop16 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop17 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop19 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop20 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop21 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop22 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop24 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop25 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop26 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop27 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop29 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop30 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop31 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop32 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop34 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop35 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop36 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop37 exposure.collect.Flow.body_loop0; rfl
  · delta exposure.collect.Flow.body_loop39 exposure.collect.Flow.body_loop0; rfl

private theorem arms_same :
    @exposure.collect.Flow.body_loop8 = @exposure.collect.Flow.body_loop3 ∧
    @exposure.collect.Flow.body_loop13 = @exposure.collect.Flow.body_loop3 ∧
    @exposure.collect.Flow.body_loop18 = @exposure.collect.Flow.body_loop3 ∧
    @exposure.collect.Flow.body_loop23 = @exposure.collect.Flow.body_loop3 ∧
    @exposure.collect.Flow.body_loop28 = @exposure.collect.Flow.body_loop3 ∧
    @exposure.collect.Flow.body_loop33 = @exposure.collect.Flow.body_loop3 ∧
    @exposure.collect.Flow.body_loop38 = @exposure.collect.Flow.body_loop3 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · delta exposure.collect.Flow.body_loop8 exposure.collect.Flow.body_loop3; rfl
  · delta exposure.collect.Flow.body_loop13 exposure.collect.Flow.body_loop3; rfl
  · delta exposure.collect.Flow.body_loop18 exposure.collect.Flow.body_loop3; rfl
  · delta exposure.collect.Flow.body_loop23 exposure.collect.Flow.body_loop3; rfl
  · delta exposure.collect.Flow.body_loop28 exposure.collect.Flow.body_loop3; rfl
  · delta exposure.collect.Flow.body_loop33 exposure.collect.Flow.body_loop3; rfl
  · delta exposure.collect.Flow.body_loop38 exposure.collect.Flow.body_loop3; rfl

/-- One body adds at most `7*k+5` entries. -/
theorem Mapped.body_runs (h : Mapped p g s f map) (thin : Narrow g k)
    (space : (k + 2) * c + 1 ≤ Usize.max) (v : Grows g s paths c F n)
    (room : n + (7 * k + 5) < Usize.max) {i : graph.Instance} (site : i.val < p.bodies.val.length)
    (aims : ∀ a ys, g.bodies.val[i.val]? = some a → g.rows.val[a.opens.val]? = some ys →
      ∀ x ∈ ys.val, Aim p g map x) (root : Option graph.Instance) :
    exposure.collect.Flow.body F g s f map i root
      ⦃ t => After g s paths c F (n + (7 * k + 5)) t ⦄ := by
  have here : i.val < F.sets.val.length :=
    (h.count ▸ site : i.val < g.bodies.val.length).trans_le v.slots
  unfold exposure.collect.Flow.body
  simp only [rows_same,arms_same]
  go h.body site as a ⟨read,low⟩
  go level_runs h.ground site as l ⟨level,_⟩
  have rows {T : Access.Flow} (good : After g s paths c F (n+4*k) T) :
      (do
        let xs ← graph.Graph.bundle_items g a.output
        let it ← SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter xs
        exposure.collect.Flow.body_loop0 it T g s f map i root i)
        ⦃ t => After g s paths c F (n + (7 * k + 5)) t ⦄ := by
    obtain ⟨ys,row,long,stored⟩ := h.toView.row_read thin low.2.1
    go SourceScheduledChecks.bundle_runs low.2.1 as xs ⟨r,row',eq⟩
    cases Option.some.inj (row.symm.trans row')
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    obtain ⟨t,run,last⟩ := finishes (h.rows_loop thin space site root ys.val (it := ⟨xs,0⟩)
      (by simp [Rest,eq]) stored good.flow (by omega))
    exact returns run ((good.then last).weaken (by omega))
  have arms {T : Access.Flow} (good : After g s paths c F (n+4*k) T) :
      (do
        let it ← core.slice.Slice.iter (alloc.vec.Vec.deref a.arms)
        exposure.collect.Flow.body_loop3 it T i)
        ⦃ t => After g s paths c F (n + (7 * k + 5)) t ⦄ := by
    have long := thin.arms a (List.mem_of_getElem? read)
    simp only [core.slice.Slice.iter,bind_ok]
    obtain ⟨t,run,last⟩ := finishes (h.arms_loop site a.arms.val
      (it := ⟨alloc.vec.Vec.deref a.arms,0⟩) (by simp [Rest])
      (fun x hit => (low.2.2.2.2.2 x hit).1) good.flow (by omega))
    exact returns run ((good.then last).weaken (by omega))
  have through {T : Access.Flow} (good : After g s paths c F (n+4*k) T) {x : graph.Node}
      {b d : Bool} (eq : a.kind = .Alias x b d) :
      (do
        let u ← exposure.collect.Flow.expression T g s f map (i,i) x
        if b then exposure.paths.Flow.reference u g s f map i x else Result.ok u)
        ⦃ t => After g s paths c F (n + (7 * k + 5)) t ⦄ := by
    have target : x.val < g.nodes.val.length := by
      have := low.2.2.2.2.1
      rw [eq] at this
      exact this
    go h.expression_runs thin good.flow (by omega) space site (here.trans_le good.size) target
      as u next
    have both := good.then next
    split
    · obtain ⟨t,run,last⟩ := finishes (h.reference_runs both.flow (by omega) site target)
      exact returns run ((both.then last).weaken (by omega))
    · exact returns rfl (both.weaken (by omega))
  have opened := h.opens_runs thin space v (by omega) site aims
  have seat := h.seats l (List.mem_of_getElem? level)
  unfold Seated at seat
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
        go h.member_read v (by omega) low' here as t good
        cases kind : a.kind
        case Alias x b d =>
          have target : x.val < g.nodes.val.length := by
            have := low.2.2.2.2.1
            rw [kind] at this
            exact this
          dsimp only
          split
          · obtain ⟨t,run,last⟩ := finishes (h.reference_runs good.flow (by omega) site target)
            exact returns run ((good.then last).weaken (by omega))
          · exact returns rfl (good.weaken (by omega))
        all_goals exact returns rfl (good.weaken (by omega))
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

end RustM4.Configured.SourceScheduledChecks
