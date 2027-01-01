import Proofs.M4.SourceCollectingMoves
import Proofs.M4.SourceScheduledReadingsReader

/-! The state of the planned clause reader. Each unit that its clock still
grants is good for one path, two parts and three edges. The holders, the
targets and the items of a list are paid before the first one is used, so
only a fixed number for each body comes on top. -/

namespace RustM4.Configured.SourceCollecting.Reader

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks hiding Stored Later
open SourceScheduledReadings (Stored Signed Inner Kept Later Onward owed insert_any later_tick
  known_runs opened_runs list_runs)
open exposure.clause (Piece Part)

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {c d : exposure.clause.Clause} {P e r k m : Nat} {i j : Usize} {id : graph.Instance}
  {n : graph.Node}

/-- Room for `e` paths, `r` parts and `k` edges that no unit has paid yet. -/
def Bright (g : graph.Graph) (P e r k : Nat) (c : exposure.clause.Clause) : Prop :=
  SourceScheduledReadings.Clear g P (left c.paths.clock + e) (2 * left c.paths.clock + r)
    (left c.paths.clock + k) c

/-- A state whose clock has not gone up. -/
private theorem dim {e' r' k' : Nat} (h : SourceScheduledReadings.Clear g P e' r' k' c)
    (one : left c.paths.clock + e ≤ e') (two : 2 * left c.paths.clock + r ≤ r')
    (three : left c.paths.clock + k ≤ k') : Bright g P e r k c :=
  {h.weaken two three with
    calm := {h.calm with room := by have := h.calm.room; omega}}

/-- Room that is not used may be given back. -/
theorem Bright.weaken {e' r' k' : Nat} (h : Bright g P e r k c) (one : e' ≤ e) (two : r' ≤ r)
    (three : k' ≤ k) : Bright g P e' r' k' c :=
  dim h (by omega) (by omega) (by omega)

/-- A call that keeps the text of its function keeps the room too. -/
private theorem over {run : Result exposure.clause.Clause}
    (h : run ⦃ d => SourceScheduledReadings.Clear g P (left c.paths.clock + e)
      (2 * left c.paths.clock + r) (left c.paths.clock + k) d ∧ Later c d ⦄) :
    run ⦃ d => Bright g P e r k d ∧ Later c d ⦄ := by
  obtain ⟨d,run,ok,on⟩ := finishes h
  have less := on.left
  exact returns run ⟨dim ok (by omega) (by omega) (by omega),on⟩

private theorem pair_over {α : Type} {run : Result (α × exposure.clause.Clause)}
    (h : run ⦃ _ d => SourceScheduledReadings.Clear g P (left c.paths.clock + e)
      (2 * left c.paths.clock + r) (left c.paths.clock + k) d ∧ Later c d ⦄) :
    run ⦃ _ d => Bright g P e r k d ∧ Later c d ⦄ := by
  obtain ⟨⟨x,d⟩,run,ok,on⟩ := finishes h
  have less := on.left
  exact returns run ⟨dim ok (by omega) (by omega) (by omega),on⟩

/-- `u` paid units grant their share of every table. -/
theorem Bright.paid (h : Bright g P e r k c) {m : budget.Meter} {u : Nat}
    (le : left m + u ≤ left c.paths.clock) :
    Bright g P (e+u) (r+2*u) (k+3*u) {c with paths := {c.paths with clock := m}} := by
  have ok := h.tick (m := m) (u := 0) (by omega)
  exact {ok with
    parts := by have := ok.parts; dsimp only at this ⊢; omega
    edges := fun l hit => by
      have := SourceScheduledReadings.Clear.edges h l hit
      dsimp only
      omega
    fresh := by have := SourceScheduledReadings.Clear.fresh h; dsimp only; omega
    calm := {ok.calm with room := by have := ok.calm.room; dsimp only at this ⊢; omega}}

/-- A later clock grants no more. -/
theorem Bright.clock (h : Bright g P e r k c) {m : budget.Meter}
    (le : left m ≤ left c.paths.clock) :
    Bright g P e r k {c with paths := {c.paths with clock := m}} := h.paid (u := 0) le

/-- One edge between two parts. -/
theorem edge_runs (h : Bright g P e r (k+1) c) (i j : Part) :
    exposure.clause.Clause.edge c i j ⦃ d => Bright g P e r k d ∧ Later c d ⦄ :=
  over (SourceScheduledReadings.edge_runs h i j)

/-- One piece reads another one. This takes two edges. -/
theorem between_runs (h : Bright g P e r (k+2) c) (q t : Piece) (through : Bool) :
    exposure.clause.Clause.read c q t through ⦃ d => Bright g P e r k d ∧ Later c d ⦄ :=
  over (SourceScheduledReadings.between_runs h q t through)

/-- One new part. -/
theorem part_runs (h : Bright g P e (r+1) k c) :
    exposure.clause.Clause.part c ⦃ _ d => Bright g P e r k d ∧ Later c d ⦄ :=
  pair_over (SourceScheduledReadings.part_runs h)

/-- A piece has two parts and an edge between them. -/
theorem piece_runs (h : Bright g P e (r+2) (k+1) c) :
    exposure.clause.Clause.piece c ⦃ _ d => Bright g P e r k d ∧ Later c d ⦄ :=
  pair_over (SourceScheduledReadings.piece_runs h)

/-- A changed part waits once. -/
theorem changed_runs (h : Bright g P e r k c) (i : Part) :
    exposure.clause.Clause.change c i ⦃ d => Bright g P e r k d ∧ Later c d ⦄ :=
  over (SourceScheduledReadings.changed_runs h i)

/-- A parameter in a text adds at most one edge. -/
theorem parameter_runs (h : View p g s f) (ok : Bright g P e r (k+1) c)
    (low : id.val < p.bodies.val.length) (w : graph.Name) (q : Piece) :
    exposure.clause.Clause.parameter c g s id w q ⦃ d => Bright g P e r k d ∧ Later c d ⦄ :=
  over (SourceScheduledReadings.parameter_runs h ok low w q)

/-- A name in a text adds at most two edges. -/
theorem reading_runs (h : Mapped p g s f map) (sign : Signed p f) (ok : Bright g P e r (k+2) c)
    {t : exposure.clause.Text} (low : t.site.val < p.bodies.val.length) (inside : Stored g n)
    (through : Bool) :
    exposure.clause.Clause.reading c g ⟨s,f,map⟩ t n through ⦃ d =>
      Bright g P e r k d ∧ Later c d ⦄ :=
  over (SourceScheduledReadings.reading_runs h sign ok low inside through)

/-- The crossings of a reader record nothing. -/
theorem Bright.calm (h : Bright g P e r k c) : Calm g P e c.paths := by
  have calm := SourceScheduledReadings.Clear.calm h
  exact ⟨⟨calm.known,calm.marks,calm.room,calm.paths,calm.pieces,.inl rfl⟩,
    .inl (SourceScheduledReadings.Clear.limit h)⟩

/-- New paths replace the old ones. -/
theorem Bright.crossed {e' : Nat} (h : Bright g P e' r k c) {y : exposure.crossing.Crossings}
    (calm : Calm g P e y) (on : Onward c.paths y) : Bright g P e r k {c with paths := y} := by
  have less := on.left
  have limit : y.limit.val = 0 := by rw [on.limit]; exact SourceScheduledReadings.Clear.limit h
  have base := calm.base
  have ok := SourceScheduledReadings.Clear.crossed h (y := y) (e := left y.clock + e)
    ⟨base.known,base.marks,base.room,base.paths,base.pieces,.inl limit⟩ on
  exact dim ok le_rfl (by dsimp only; omega) (by dsimp only; omega)

/-- The grid of the tables with one entry for each body. -/
private theorem zero_low : (0#usize : Usize).val < 1 := by decide

/-- A module around a body can change what the body infers. -/
theorem lose_runs (h : Mapped p g s f map) (few : g.bodies.val.length * 3 < Usize.max)
    (ok : Bright g P e r k c) (low : id.val < p.bodies.val.length) :
    exposure.clause.Clause.lose c g ⟨s,f,map⟩ id ⦃ d => Bright g P e r k d ⦄ := by
  have low' : id.val < g.bodies.val.length := h.count ▸ low
  have add : scope.Index.insert c.under id 0#usize () ⦃ _ u =>
      Kept u g.bodies.val.length 1 ⦄ := by
    obtain ⟨⟨b,u⟩,run,kept,_⟩ := finishes
      ((SourceScheduledReadings.Clear.under ok).insert_runs () low' zero_low (by omega))
    exact returns run kept
  unfold exposure.clause.Clause.lose
  go level_runs h.ground low as l _
  refine via (fun x : exposure.clause.Clause × graph.Instance => Bright g P e r k x.1 ∧ x.2 = id)
    ?_ ?_
  · cases l.parent with
    | none => exact returns rfl ⟨ok,rfl⟩
    | some q =>
      dsimp only
      go index_runs (SourceScheduledReadings.Clear.modules ok).aligned q 0#usize as o _
      refine via (fun x : scope.Index Unit × graph.Instance =>
        Kept x.1 g.bodies.val.length 1 ∧ x.2 = id) ?_ ?_
      · split
        · go add as ⟨_,u⟩ kept
          exact returns rfl ⟨kept,rfl⟩
        · go index_runs (SourceScheduledReadings.Clear.under ok).aligned q 0#usize as o _
          split
          · go add as ⟨_,u⟩ kept
            exact returns rfl ⟨kept,rfl⟩
          · exact returns rfl ⟨SourceScheduledReadings.Clear.under ok,rfl⟩
      · rintro ⟨u,j⟩ ⟨kept,same⟩
        exact returns rfl
          ⟨{(show SourceScheduledReadings.Clear .. from ok) with under := kept},same⟩
  rintro ⟨d,j⟩ ⟨fine,same⟩
  dsimp only at fine same
  subst same
  simp only [uncurry_apply_pair]
  have turn : (do
      let o ← exposure.clause.Clause.known d j
      match o with
      | none => .ok d
      | some q => exposure.clause.Clause.change d q.value) ⦃ d => Bright g P e r k d ⦄ := by
    go known_runs fine j as o _
    cases o with
    | none => exact returns rfl fine
    | some q =>
      obtain ⟨z,run,ok,_⟩ := finishes (changed_runs fine q.value)
      exact returns run ok
  go h.body low as b _
  refine via (fun _ => True) (by quick) fun b1 _ => ?_
  split
  · go summary_runs h.held low as y _
    refine via (fun _ => True) (returns rfl trivial) fun b2 _ => ?_
    split
    · exact returns rfl fine
    go index_runs (SourceScheduledReadings.Clear.inside fine).aligned j 0#usize as o _
    split
    · exact turn
    go index_runs (SourceScheduledReadings.Clear.under fine).aligned j 0#usize as o _
    split
    · exact turn
    · exact returns rfl fine
  · exact returns rfl fine

/-- The piece of a body, joined to the piece around it. -/
theorem enter_runs (h : View p g s f) (ok : Bright g P e (r+2) (k+3) c)
    (low : id.val < p.bodies.val.length) :
    exposure.clause.Clause.enter c s id ⦃ _ d => Bright g P e r k d ⦄ := by
  have own : exposure.clause.Clause.piece c ⦃ _ d => Bright g P e r k d ⦄ := by
    obtain ⟨⟨q,d⟩,run,fine,_⟩ := finishes (piece_runs (k := k+2) ok)
    exact returns run (fine.weaken le_rfl le_rfl (by omega))
  unfold exposure.clause.Clause.enter
  go level_runs h.ground low as l _
  cases l.ingress with
  | none => exact own
  | some x =>
    cases x with
    | Prelude => exact own
    | Math => exact own
    | Root => exact own
    | Member _ =>
      dsimp only
      go piece_runs (k := k+2) ok as ⟨q,d⟩ ⟨fine,_⟩
      simp only [uncurry_apply_pair]
      cases l.parent with
      | none => exact returns rfl (fine.weaken le_rfl le_rfl (by omega))
      | some t =>
        dsimp only
        go known_runs fine t as o _
        cases o with
        | none => exact returns rfl (fine.weaken le_rfl le_rfl (by omega))
        | some t =>
          dsimp only
          go edge_runs (k := k+1) fine q.text t.text as d1 ⟨last,_⟩
          exact returns rfl (last.weaken le_rfl le_rfl (by omega))
    | Arm family _ =>
      dsimp only
      go known_runs ok family as o _
      cases o with
      | none => exact own
      | some t => exact returns rfl (ok.weaken le_rfl (by omega) (by omega))
    | Block m =>
      dsimp only
      go piece_runs (k := k+2) ok as ⟨q,d⟩ ⟨fine,_⟩
      simp only [uncurry_apply_pair]
      refine via (fun _ => True) (by
        unfold scope.Scopes.site
        dsimp only
        go get_runs _ _ as o _
        quick) fun o _ => ?_
      cases o with
      | none => exact returns rfl (fine.weaken le_rfl le_rfl (by omega))
      | some t =>
        dsimp only
        go known_runs fine t.container as o _
        cases o with
        | none => exact returns rfl (fine.weaken le_rfl le_rfl (by omega))
        | some t =>
          dsimp only
          go between_runs fine q t true as d1 ⟨last,_⟩
          exact returns rfl last
    | Inline m =>
      dsimp only
      go piece_runs (k := k+2) ok as ⟨q,d⟩ ⟨fine,_⟩
      simp only [uncurry_apply_pair]
      refine via (fun _ => True) (by
        unfold scope.Scopes.site
        dsimp only
        go get_runs _ _ as o _
        quick) fun o _ => ?_
      cases o with
      | none => exact returns rfl (fine.weaken le_rfl le_rfl (by omega))
      | some t =>
        dsimp only
        go opened_runs fine t.owner as o _
        cases o with
        | none => exact returns rfl (fine.weaken le_rfl le_rfl (by omega))
        | some t =>
          dsimp only
          go between_runs fine q t true as d1 ⟨last,_⟩
          exact returns rfl last

private theorem module_loop (h : View p g s f) (few : g.bodies.val.length * 3 < Usize.max) :
    ∀ N (o : Option graph.Instance) (t : scope.Index Unit), Kept t g.bodies.val.length 1 →
      owed t (fun _ _ => 1) g.bodies.val.length 1 < N → Inner p o →
        exposure.clause.Clause.module_loop o t s ⦃ u => Kept u g.bodies.val.length 1 ⦄ := by
  intro N
  induction N with
  | zero => intro o t _ bad; omega
  | succ N ih =>
    intro o t kept fuel inner
    rw [exposure.clause.Clause.module_loop.eq_def]
    cases o with
    | none => exact returns rfl kept
    | some i =>
      have low := inner i rfl
      dsimp only
      go level_runs h.ground low as l ⟨read,_⟩
      have last : ∀ {u : scope.Index Unit}, Kept u g.bodies.val.length 1 →
          exposure.clause.Clause.module_loop none u s ⦃ u => Kept u g.bodies.val.length 1 ⦄ :=
        fun {u} ok => by
          rw [exposure.clause.Clause.module_loop.eq_def]
          exact returns rfl ok
      split
      · go kept.insert_runs (a := i) (b := 0#usize) () (h.count ▸ low) zero_low (by omega)
          as ⟨b,u⟩ ⟨fine,_,new⟩
        simp only [uncurry_apply_pair]
        cases b with
        | false => exact last fine
        | true =>
          have less := (new rfl).2 fun _ _ => 1
          simp only [↓reduceIte]
          rw [bind_ok]
          exact ih _ u fine (by omega) fun j eq => parent_low h.ground low read eq
      · exact last kept

/-- Every level around a module is marked once. -/
theorem module_runs (h : View p g s f) (few : g.bodies.val.length * 3 < Usize.max)
    (ok : Bright g P e r k c) (low : id.val < p.bodies.val.length) :
    exposure.clause.Clause.module c s id ⦃ d => Bright g P e r k d ⦄ := by
  unfold exposure.clause.Clause.module
  go (SourceScheduledReadings.Clear.modules ok).insert_runs (a := id) (b := 0#usize) ()
    (h.count ▸ low) zero_low (by omega) as ⟨_,u⟩ ⟨kept,_⟩
  simp only [uncurry_apply_pair]
  go module_loop h few _ (some id) c.inside (SourceScheduledReadings.Clear.inside ok)
    (Nat.lt_succ_self _) (fun _ same => by cases same; exact low) as w kept'
  exact returns rfl {(show SourceScheduledReadings.Clear .. from ok) with
    modules := kept, inside := kept'}

private theorem provide_loop (h : View p g s f) : ∀ (xs : List graph.Member) it
    (t : scope.Index Unit), Rest it xs → (∀ x ∈ xs, x.val < p.members.val.length) → Aligned t →
      t.entries.val.length + xs.length ≤ m → m ≤ Usize.max →
        exposure.clause.Clause.provide_loop it t g id ⦃ u =>
          Aligned u ∧ u.entries.val.length ≤ m ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it t rest _ ok size _
    rw [exposure.clause.Clause.provide_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨ok,size⟩
  | cons x xs ih =>
    intro it t rest all ok size top
    obtain ⟨jt,get,later⟩ := more rest
    rw [List.length_cons] at size
    have all' := fun y hit => all y (List.mem_cons_of_mem x hit)
    rw [exposure.clause.Clause.provide_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    obtain ⟨q,run⟩ : ∃ q, graph.Graph.property g x = .ok q := by
      obtain ⟨q,run,_⟩ := finishes (h.property (all x List.mem_cons_self))
      exact ⟨q,run⟩
    rw [run,bind_ok]
    split
    · go insert_any ok id q.name () (by omega) as ⟨b,u⟩ ⟨fine,old,new⟩
      simp only [uncurry_apply_pair]
      refine ih jt u later all' fine ?_ top
      cases b with
      | false => rw [old rfl]; omega
      | true =>
        rw [(new rfl).2.1]
        simp
        omega
    · exact ih jt t later all' ok (by omega) top

/-- The public names of an opened body are noted once each. -/
theorem provide_runs (h : View p g s f) (ok : Bright g P e r k c)
    (low : j.val < p.bodies.val.length) :
    exposure.clause.Clause.provide c g id j ⦃ d => Bright g P e r k d ⦄ := by
  unfold exposure.clause.Clause.provide
  go h.body (i := j) low as b ⟨read,_⟩
  dsimp only
  go spent_runs c.paths.clock (alloc.vec.Vec.len b.properties) as ⟨b1,m⟩ ⟨later,_,paid⟩
  simp only [uncurry_apply_pair]
  have plain := ok.clock later.left
  split
  · next yes =>
    have less := paid yes
    have len : (alloc.vec.Vec.len b.properties).val = b.properties.val.length := by simp
    obtain ⟨fine,size⟩ := SourceScheduledReadings.Clear.provided ok
    go iter_runs b.properties as it rest
    go provide_loop (m := c.provided.entries.val.length + b.properties.val.length) h
      b.properties.val it c.provided rest (h.declared b (List.mem_of_getElem? read)) fine
      le_rfl (by omega) as u ⟨fine,few⟩
    exact returns rfl {(show SourceScheduledReadings.Clear .. from plain) with
      provided := ⟨fine,by dsimp only; omega⟩}
  · exact returns rfl plain

end RustM4.Configured.SourceCollecting.Reader
