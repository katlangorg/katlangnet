import Proofs.M4.SourceCollectingRows

/-! The reader of the clauses. A body brings five parts and eight
edges. Its holders and its open targets are paid before the first one is
used, and every other step inside a body is paid too. -/

namespace RustM4.Configured.SourceCollecting.Reader

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks hiding Stored Later
open SourceScheduledReadings (Stored Signed Later Pile Ending known_runs opened_runs list_runs
  infers_runs holders_runs head_runs denoted_runs refused_runs kept_new pile_new propagate_runs)
open exposure.clause (Piece Part)

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {a : exposure.Exposure} {c d : exposure.clause.Clause} {P e r k : Nat} {i j : Usize}
  {id : graph.Instance} {n : graph.Node}

private theorem zero_low : (0#usize : Usize).val < 1 := by decide

/-- The fields of a clause as the loop hands them back. -/
private def spread (c : exposure.clause.Clause) (q : Piece) := (c.changes,c.readers,c.pieces,
  c.targets,c.lists,c.provided,c.modules,c.inside,c.under,c.seen,c.work,c.paths,q)

private theorem declare_loop (few : g.bodies.val.length * 3 < Usize.max) (q : Piece) :
    ∀ (xs : List graph.Instance) it c, Rest it xs → (∀ i ∈ xs, i.val < g.bodies.val.length) →
      Bright g P e (r + 2 * xs.length) (k + 3 * xs.length) c →
        exposure.clause.Clause.declare_loop it c.changes c.readers c.pieces c.targets c.lists
          c.provided c.modules c.inside c.under c.seen c.work c.paths q
            ⦃ x => ∃ d, Bright g P e r k d ∧ x = spread d q ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it c rest _ ok
    rw [exposure.clause.Clause.declare_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨c,ok,rfl⟩
  | cons x xs ih =>
    intro it c rest all ok
    obtain ⟨jt,get,later⟩ := more rest
    have size : (x :: xs).length = xs.length + 1 := rfl
    rw [size] at ok
    rw [exposure.clause.Clause.declare_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go piece_runs (r := r + 2 * xs.length) (k := k + 3 * xs.length + 2)
      (c := c) (ok.weaken le_rfl (by omega) (by omega)) as ⟨t,c1⟩ ⟨one,_⟩
    simp only [uncurry_apply_pair]
    go edge_runs (k := k + 3 * xs.length + 1) one t.text q.text as c2 ⟨two,_⟩
    go edge_runs two t.value q.value as c3 ⟨three,_⟩
    go (SourceScheduledReadings.Clear.pieces three).insert_runs (a := x) (b := 0#usize) t
      (all x List.mem_cons_self) zero_low (by omega) as ⟨_,u⟩ ⟨kept,_⟩
    simp only [uncurry_apply_pair]
    exact ih jt {c3 with pieces := u} later (fun y hit => all y (List.mem_cons_of_mem x hit))
      {(show SourceScheduledReadings.Clear .. from three) with pieces := kept}

private theorem declare_runs (h : Mapped p g s f map) (few : g.bodies.val.length * 3 < Usize.max)
    (low : id.val < p.bodies.val.length) (ok : Bright g P e (r+5) (k+8) c) :
    exposure.clause.Clause.declare c g s id ⦃ d => Bright g P e r k d ⦄ := by
  have low' : id.val < g.bodies.val.length := h.count ▸ low
  unfold exposure.clause.Clause.declare
  go enter_runs (r := r+3) (k := k+5) h.toView ok low as ⟨q,c1⟩ one
  simp only [uncurry_apply_pair]
  go (SourceScheduledReadings.Clear.pieces one).insert_runs (a := id) (b := 0#usize) q low' zero_low
    (by omega) as ⟨_,u⟩ ⟨kept,_⟩
  simp only [uncurry_apply_pair]
  go holders_runs h.toView low as v ⟨_,all⟩
  have base : Bright g P e (r+3) (k+5) {c1 with pieces := u} :=
    {(show SourceScheduledReadings.Clear .. from one) with pieces := kept}
  go spent_runs c1.paths.clock (alloc.vec.Vec.len v) as ⟨b,m⟩ ⟨later,_,less⟩
  simp only [uncurry_apply_pair]
  split
  case isFalse => exact returns rfl ((base.clock later.left).weaken le_rfl (by omega) (by omega))
  next paid =>
  have less := less paid
  have size : (alloc.vec.Vec.len v).val = v.val.length := by simp
  go iter_runs v as it rest
  have two := (base.paid (m := m) (u := v.val.length) (by dsimp only; omega)).weaken
    (e' := e) (r' := r + 3 + 2 * v.val.length) (k' := k + 5 + 3 * v.val.length)
    (by omega) le_rfl le_rfl
  go declare_loop few q v.val it _ rest (fun i hit => h.count ▸ all i hit) two
    as x ⟨c2,three,same⟩
  subst same
  simp only [spread,uncurry_apply_pair]
  go h.body low as b ⟨_,fields⟩
  go bundle_runs fields.1 as ys _
  refine via (fun _ => True) (returns rfl trivial) fun b1 _ => ?_
  refine via (fun x => ∃ d, Bright g P e (r+1) (k+2) d ∧ x = (d.changes,d.readers,d.pieces,
    d.targets,d.lists,d.provided,d.modules,d.inside,d.under,d.seen,d.work,d.paths)) ?_ ?_
  · split
    · exact returns rfl ⟨c2,three.weaken le_rfl (by omega) (by omega),rfl⟩
    · go piece_runs (r := r+1) (k := k+4) (c := c2) three as ⟨t,c3⟩ ⟨four,_⟩
      simp only [uncurry_apply_pair]
      go between_runs (k := k+2) four t q true as c4 ⟨five,_⟩
      go (SourceScheduledReadings.Clear.targets five).insert_runs (a := id) (b := 0#usize) t low'
        zero_low (by omega) as ⟨_,w⟩ ⟨kept,_⟩
      exact returns rfl ⟨{c4 with targets := w},
        {(show SourceScheduledReadings.Clear .. from five) with targets := kept},rfl⟩
  rintro _ ⟨c3,four,rfl⟩
  simp only [uncurry_apply_pair]
  go part_runs (c := c3) four as ⟨t,c4⟩ ⟨five,_⟩
  simp only [uncurry_apply_pair]
  go infers_runs h.toView low as b2 _
  refine via (Bright g P e r (k+1)) ?_ fun c5 six => ?_
  · split
    · obtain ⟨z,run,fine,_⟩ := finishes (edge_runs (k := k+1) five q.value t)
      exact returns run fine
    · exact returns rfl (five.weaken le_rfl le_rfl (by omega))
  go level_runs h.ground low as l _
  refine via (Bright g P e r k) ?_ fun c6 seven => ?_
  · cases l.parent with
    | none => exact returns rfl (six.weaken le_rfl le_rfl (by omega))
    | some y =>
      dsimp only
      go list_runs six y as o _
      cases o with
      | none => exact returns rfl (six.weaken le_rfl le_rfl (by omega))
      | some y =>
        obtain ⟨z,run,fine,_⟩ := finishes (edge_runs six y t)
        exact returns run fine
  go (SourceScheduledReadings.Clear.lists seven).insert_runs (a := id) (b := 0#usize) t low'
    zero_low (by omega) as ⟨_,w⟩ ⟨kept,_⟩
  exact returns rfl {(show SourceScheduledReadings.Clear .. from seven) with lists := kept}

private theorem opens_loop (h : Mapped p g s f map) (ends : Ending g)
    (few : g.bodies.val.length * 3 < Usize.max) (cap : P ≤ Usize.max)
    (low : id.val < p.bodies.val.length) (t : Piece) : ∀ (xs : List graph.Node) it c, Rest it xs →
      (∀ n ∈ xs, Finite g n) → Bright g P (e + xs.length) r (k + 2 * xs.length) c →
        exposure.clause.Clause.opens_loop it c g s f map a id t ⦃ d =>
          Bright g P e r k d ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it c rest _ ok
    rw [exposure.clause.Clause.opens_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ok
  | cons x xs ih =>
    intro it c rest all ok
    obtain ⟨jt,get,later⟩ := more rest
    have size : (x :: xs).length = xs.length + 1 := rfl
    rw [size] at ok
    have all' := fun y hit => all y (List.mem_cons_of_mem x hit)
    have fin := all x List.mem_cons_self
    rw [exposure.clause.Clause.opens_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go follow_runs (a := a) h ends few cap (e := e + xs.length) ok.calm fin .Written false
      as ⟨i,y⟩ ⟨inside,calm,on⟩
    simp only [uncurry_apply_pair]
    obtain ⟨o,run,found⟩ := finishes (calm.base.end_runs inside)
    rw [show exposure.crossing.Crossings.end y i = .ok o from run,bind_ok]
    have moved := ok.crossed calm on
    refine via (Bright g P (e + xs.length) r (k + 2 * (xs.length + 1))) ?_ fun c1 one => ?_
    · cases o with
      | none => exact module_runs h.toView few moved low
      | some q => exact provide_runs h.toView moved (h.count ▸ found q rfl)
    have next : ∀ d, Bright g P (e + xs.length) r (k + 2 * xs.length) d →
        exposure.clause.Clause.opens_loop jt d g s f map a id t ⦃ d =>
          Bright g P e r k d ⦄ := fun d ok => ih jt d later all' ok
    have idle := next c1 (one.weaken le_rfl le_rfl (by omega))
    go head_runs fin as q stored
    go stored_runs stored as b _
    refine via (fun _ => True) (by quick) fun b1 _ => ?_
    split
    · go denoted_runs h stored as o _
      cases o with
      | none => exact idle
      | some q =>
        dsimp only
        go known_runs one q as o _
        cases o with
        | none => exact idle
        | some q =>
          dsimp only
          go between_runs (k := k + 2 * xs.length) one q t true as d ⟨two,_⟩
          exact next d two
    · exact idle

private theorem opens_runs (h : Mapped p g s f map) (ends : Ending g)
    (few : g.bodies.val.length * 3 < Usize.max) (cap : P ≤ Usize.max)
    (low : id.val < p.bodies.val.length) (t : Piece)
    (aimed : ∀ x v, g.bodies.val[id.val]? = some x → g.rows.val[x.opens.val]? = some v →
      ∀ n ∈ v.val, Finite g n) (ok : Bright g P e r k c) :
    exposure.clause.Clause.opens c g ⟨s,f,map⟩ a id t ⦃ d => Bright g P e r k d ⦄ := by
  unfold exposure.clause.Clause.opens
  go h.body low as b ⟨read,fields⟩
  go bundle_runs fields.1 as ys ⟨v,row,list⟩
  dsimp only
  go spent_runs c.paths.clock (Slice.len ys) as ⟨b1,m⟩ ⟨later,_,less⟩
  simp only [uncurry_apply_pair]
  split
  case isFalse => exact returns rfl (ok.clock later.left)
  next paid =>
  have less := less paid
  have size : (Slice.len ys).val = v.val.length := by rw [← list]; simp
  go slice_runs ys as it rest
  rw [list] at rest
  exact opens_loop h ends few cap low t v.val it _ rest (aimed b v read row)
    ((ok.paid (m := m) (u := v.val.length) (by omega)).weaken le_rfl (by omega) (by omega))

private theorem declares (h : Mapped p g s f map) (few : g.bodies.val.length * 3 < Usize.max) :
    ∀ (xs : List graph.Instance) it c, Rest it xs → (∀ i ∈ xs, i.val < p.bodies.val.length) →
      Bright g P e (r + 5 * xs.length) (k + 8 * xs.length) c →
        exposure.clause.read_loop0 it g s.levels s.order s.earlier s.start s.regions
          s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads c
          ⦃ d => Bright g P e r k d ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it c rest _ ok
    rw [exposure.clause.read_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl ok
  | cons x xs ih =>
    intro it c rest all ok
    obtain ⟨jt,get,later⟩ := more rest
    have all' := fun y hit => all y (List.mem_cons_of_mem x hit)
    have low := all x List.mem_cons_self
    rw [List.length_cons] at ok
    rw [exposure.clause.read_loop0.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go level_runs h.ground low as l _
    split
    · go declare_runs (r := r + 5 * xs.length) (k := k + 8 * xs.length) h few low
        (ok.weaken le_rfl (by omega) (by omega)) as d next
      exact ih jt d later all' next
    · exact ih jt c later all' (ok.weaken le_rfl (by omega) (by omega))

private theorem targeted (h : Mapped p g s f map) (ends : Ending g)
    (few : g.bodies.val.length * 3 < Usize.max) (cap : P ≤ Usize.max) :
    ∀ (xs : List graph.Instance) it c, Rest it xs → (∀ i ∈ xs, i.val < p.bodies.val.length) →
      (∀ i ∈ xs, ∀ x v, g.bodies.val[i.val]? = some x → g.rows.val[x.opens.val]? = some v →
        ∀ n ∈ v.val, Finite g n) → Bright g P e r k c →
        exposure.clause.read_loop1 it g s.levels s.order s.earlier s.start s.regions
          s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads f
          map a c ⦃ d => Bright g P e r k d ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it c rest _ _ ok
    rw [exposure.clause.read_loop1.eq_def,exhausted rest,bind_ok]
    exact returns rfl ok
  | cons x xs ih =>
    intro it c rest all aimed ok
    obtain ⟨jt,get,later⟩ := more rest
    have all' := fun y hit => all y (List.mem_cons_of_mem x hit)
    have aimed' := fun y hit => aimed y (List.mem_cons_of_mem x hit)
    rw [exposure.clause.read_loop1.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go opened_runs ok x as o _
    cases o with
    | none => exact ih jt c later all' aimed' ok
    | some q =>
      dsimp only
      go opens_runs (a := a) h ends few cap (all x List.mem_cons_self) q
        (aimed x List.mem_cons_self) ok as d next
      exact ih jt d later all' aimed' next

private theorem bodied (h : Mapped p g s f map) (sign : Signed p f)
    (few : g.bodies.val.length * 3 < Usize.max) (v : signature.Selection) :
    ∀ (xs : List graph.Instance) it c, Rest it xs → (∀ i ∈ xs, i.val < p.bodies.val.length) →
      Bright g P e r k c →
        exposure.clause.read_loop2 it g s.levels s.order s.earlier s.start s.regions
          s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads f
          map v c ⦃ d => Bright g P e r k d ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it c rest _ ok
    rw [exposure.clause.read_loop2.eq_def,exhausted rest,bind_ok]
    exact returns rfl ok
  | cons x xs ih =>
    intro it c rest all ok
    obtain ⟨jt,get,later⟩ := more rest
    have all' := fun y hit => all y (List.mem_cons_of_mem x hit)
    have low := all x List.mem_cons_self
    rw [exposure.clause.read_loop2.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go level_runs h.ground low as l _
    split
    · go refused_runs v l.region as b _
      go body_runs h sign ok low b as d next
      go lose_runs h few next low as d next
      exact ih jt d later all' next
    · exact ih jt c later all' ok

/-- The reader of clauses returns. Its table of pieces is aligned. -/
theorem read_runs (h : Mapped p g s f map) (sign : Signed p f) (ends : Ending g)
    (aimed : ∀ i ∈ s.order.val, ∀ x v, g.bodies.val[i.val]? = some x →
      g.rows.val[x.opens.val]? = some v → ∀ n ∈ v.val, Finite g n)
    (clock : budget.Meter) (work : clock.max_work.val ≤ 171798708224)
    (parts : (5 * s.order.val.length + 2 * clock.max_work.val : Nat) ≤ Usize.max)
    (edges : (8 * s.order.val.length + 3 * clock.max_work.val : Nat) ≤ Usize.max)
    (paths : (3 * g.bodies.val.length + clock.max_work.val : Nat) < Usize.max)
    (a : exposure.Exposure) (v : signature.Selection) :
    exposure.clause.read g ⟨s,f,map⟩ a v clock ⦃ y => Aligned y.1.pieces ⦄ := by
  have all := h.ground.listed
  have few : g.bodies.val.length * 3 < Usize.max := by omega
  unfold exposure.clause.read
  go kept_new Piece g.bodies.val.length 1 as i1 ⟨one,_⟩
  go kept_new Part g.bodies.val.length 1 as i2 ⟨two,_⟩
  go kept_new Unit g.bodies.val.length 1 as i3 ⟨three,none3,_⟩
  go pile_new (fun _ : Part => True) Usize.max as w pile
  refine via (fun y : exposure.clause.Reads => Aligned y.pieces) ?_ fun y0 first => ?_
  · unfold exposure.clause.Reads.none
    go kept_new Piece g.bodies.val.length 1 as i4 ⟨four,_⟩
    exact returns rfl four.aligned
  refine via (fun u : budget.Meter => left u = clock.max_work.val) (by
    unfold budget.Meter.apart
    exact returns rfl (by simp [left])) fun u full => ?_
  refine via (fun x : exposure.crossing.Crossings => left x.clock = clock.max_work.val ∧
    x.limit.val = 0 ∧ SourceScheduledReadings.Calm g Usize.max clock.max_work.val x) ?_
      fun x ⟨rich,limit,calm⟩ => ?_
  · unfold exposure.crossing.Crossings.new
    go kept_new Usize g.bodies.val.length 3 as i4 ⟨four,none4,_⟩
    go kept_new Unit g.bodies.val.length 1 as i5 _
    have size := four.full
    rw [none4] at size
    refine returns rfl ⟨full,rfl,four,by simp [none4],?_,by simp,first,.inl rfl⟩
    simp only [List.length_nil] at size
    simp
    omega
  dsimp only
  have start : Bright g Usize.max 0 (0 + 5 * s.order.val.length) (0 + 8 * s.order.val.length)
      ⟨alloc.vec.Vec.new Bool,alloc.vec.Vec.new (alloc.vec.Vec Part),i1,i1,i2,i3,i3,i3,i3,i3,w,x⟩ :=
    { twin := by simp
      parts := by dsimp only; rw [rich]; simp; omega
      edges := by simp
      fresh := by dsimp only; rw [rich]; omega
      pieces := one, targets := one, lists := two, modules := three, inside := three
      under := three
      provided := ⟨three.aligned,by dsimp only; rw [none3,rich]; scalar_tac⟩
      seen := ⟨three.aligned,by dsimp only; rw [none3,rich]; scalar_tac⟩
      work := ⟨0,pile,by simp [SourceScheduledReadings.still]⟩
      calm := by dsimp only; rw [rich]; exact calm
      limit := limit
      paid := by dsimp only; rw [rich]; exact work }
  go iter_runs s.order as it rest
  go declares h few s.order.val it _ rest all start as c1 first1
  rw [bind_ok]
  go targeted (a := a) h ends few le_rfl s.order.val it c1 rest all aimed first1 as c2 first2
  rw [bind_ok]
  go bodied h sign few v s.order.val it c2 rest all first2 as c3 first3
  go propagate_runs first3 as c4 last
  cases failed : c4.paths.clock.failure with
  | none =>
    simp only [bind_ok,uncurry_apply_pair]
    exact returns rfl last
  | some stop =>
    dsimp only
    unfold budget.Meter.stop
    dsimp only
    split <;> simp only [bind_ok,uncurry_apply_pair] <;> exact returns rfl last

end RustM4.Configured.SourceCollecting.Reader
