import Proofs.M4.SourceScheduledReadingsBodies

/-! The bodies of a clause. Each one brings a fixed number of parts and
edges, and some more for each holder that it declares. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks hiding Stored
open exposure.clause (Clause Piece Part)

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {c d : Clause} {P e r k m M : Nat} {i j : Usize} {id : graph.Instance} {n : graph.Node}

/-- How many properties a body declares. -/
def brood (g : graph.Graph) (i : Nat) : Nat :=
  match g.bodies.val[i]? with
  | some b => b.properties.val.length
  | none => 0

private theorem holders_loop (h : View p g s f) (top : m ≤ Usize.max) : ∀ (xs : List graph.Member) it
    (v : alloc.vec.Vec graph.Instance), Rest it xs → (∀ x ∈ xs, x.val < p.members.val.length) →
      (∀ i ∈ v.val, i.val < p.bodies.val.length) → v.val.length + xs.length ≤ m →
        exposure.clause.holders_loop it g v ⦃ w => w.val.length ≤ m ∧
          ∀ i ∈ w.val, i.val < p.bodies.val.length ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it v rest _ low size
    rw [exposure.clause.holders_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨size,low⟩
  | cons x xs ih =>
    intro it v rest all low size
    obtain ⟨jt,get,later⟩ := more rest
    rw [List.length_cons] at size
    have all' := fun y hit => all y (List.mem_cons_of_mem x hit)
    rw [exposure.clause.holders_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go h.property (all x List.mem_cons_self) as q ⟨inside,_⟩
    go h.body inside as b _
    refine via (fun y : core.slice.iter.Iter graph.Member × Bool => y.1 = jt) (by
      cases b.assignment with
      | none => exact returns (x := (jt,false)) rfl rfl
      | some t =>
        cases t
        all_goals
          dsimp only
          rw [bind_ok]
          exact returns rfl rfl) ?_
    rintro ⟨kt,b1⟩ same
    dsimp only at same
    subst same
    simp only [uncurry_apply_pair]
    split
    · obtain ⟨w,push,eq⟩ := RustM2.push v q.body (by omega)
      rw [push,bind_ok]
      refine ih kt w later all' (fun i hit => ?_) (by rw [eq]; simp; omega)
      rw [eq] at hit
      rcases List.mem_append.mp hit with old | new
      · exact low i old
      · cases List.mem_singleton.mp new
        exact inside
    · exact ih kt v later all' low (by omega)

theorem holders_runs (h : View p g s f) (low : id.val < p.bodies.val.length) :
    exposure.clause.holders g id ⦃ v => v.val.length ≤ brood g id.val ∧
      ∀ i ∈ v.val, i.val < p.bodies.val.length ⦄ := by
  unfold exposure.clause.holders
  go h.body low as b ⟨read,_⟩
  dsimp only
  go iter_runs b.properties as it rest
  have size : brood g id.val = b.properties.val.length := by simp [brood,read]
  rw [size]
  exact holders_loop h (by scalar_tac) b.properties.val it _ rest
    (h.declared b (List.mem_of_getElem? read)) (by simp) (by simp)

private theorem body_loop (h : Mapped p g s f map) (sign : Signed p f)
    (broad : Broad g) (low : id.val < p.bodies.val.length) (b : Bool) :
    ∀ (xs : List graph.Instance) it c, Rest it xs → (∀ i ∈ xs, i.val < p.bodies.val.length) →
      Clear g P e r k c → Clause.body_loop it c g s f map id b ⦃ d => Clear g P e r k d ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it c rest _ ok
    rw [Clause.body_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ok
  | cons x xs ih =>
    intro it c rest all ok
    obtain ⟨jt,get,later⟩ := more rest
    have all' := fun y hit => all y (List.mem_cons_of_mem x hit)
    rw [Clause.body_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go known_runs ok x as o _
    cases o with
    | none => exact ih jt c later all' ok
    | some q =>
      dsimp only
      go written_runs h sign broad ok (t := ⟨id,x,q,b⟩) low (all x List.mem_cons_self) as d next
      exact ih jt d later all' next

theorem body_runs (h : Mapped p g s f map) (sign : Signed p f) (broad : Broad g)
    (ok : Clear g P e r k c) (low : id.val < p.bodies.val.length) (b : Bool) :
    Clause.body c g ⟨s,f,map⟩ id b ⦃ d => Clear g P e r k d ⦄ := by
  unfold Clause.body
  go known_runs ok id as o _
  refine via (Clear g P e r k) ?_ fun d ok => ?_
  · cases o with
    | none => exact returns rfl ok
    | some q => exact written_runs h sign broad ok (t := ⟨id,id,q,b⟩) low low
  · go holders_runs h.toView low as v ⟨_,all⟩
    dsimp only
    go iter_runs v as it rest
    exact body_loop h sign broad low b v.val it d rest all ok

/-- The grid of the tables with one entry for each body. -/
private theorem zero_low : (0#usize : Usize).val < 1 := by decide

theorem lose_runs (h : Mapped p g s f map) (few : g.bodies.val.length * 3 < Usize.max)
    (ok : Clear g P e r k c) (low : id.val < p.bodies.val.length) :
    Clause.lose c g ⟨s,f,map⟩ id ⦃ d => Clear g P e r k d ⦄ := by
  have low' : id.val < g.bodies.val.length := h.count ▸ low
  have add : scope.Index.insert c.under id 0#usize () ⦃ _ u =>
      Kept u g.bodies.val.length 1 ⦄ := by
    obtain ⟨⟨b,u⟩,run,kept,_⟩ := finishes (ok.under.insert_runs () low' zero_low (by omega))
    exact returns run kept
  unfold Clause.lose
  go level_runs h.ground low as l _
  refine via (fun x : Clause × graph.Instance => Clear g P e r k x.1 ∧ x.2 = id) ?_ ?_
  · cases l.parent with
    | none => exact returns rfl ⟨ok,rfl⟩
    | some q =>
      dsimp only
      go index_runs ok.modules.aligned q 0#usize as o _
      refine via (fun x : scope.Index Unit × graph.Instance =>
        Kept x.1 g.bodies.val.length 1 ∧ x.2 = id) ?_ ?_
      · split
        · go add as ⟨_,u⟩ kept
          exact returns rfl ⟨kept,rfl⟩
        · go index_runs ok.under.aligned q 0#usize as o _
          split
          · go add as ⟨_,u⟩ kept
            exact returns rfl ⟨kept,rfl⟩
          · exact returns rfl ⟨ok.under,rfl⟩
      · rintro ⟨u,j⟩ ⟨kept,same⟩
        exact returns rfl ⟨{ok with under := kept},same⟩
  rintro ⟨d,j⟩ ⟨fine,same⟩
  dsimp only at fine same
  subst same
  simp only [uncurry_apply_pair]
  have turn : (do
      let o ← Clause.known d j
      match o with
      | none => .ok d
      | some q => Clause.change d q.value) ⦃ d => Clear g P e r k d ⦄ := by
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
    go index_runs fine.inside.aligned j 0#usize as o _
    split
    · exact turn
    go index_runs fine.under.aligned j 0#usize as o _
    split
    · exact turn
    · exact returns rfl fine
  · exact returns rfl fine

theorem enter_runs (h : View p g s f) (ok : Clear g P e (r+2) (k+3) c)
    (low : id.val < p.bodies.val.length) :
    Clause.enter c s id ⦃ _ d => Clear g P e r k d ⦄ := by
  have own : Clause.piece c ⦃ _ d => Clear g P e r k d ⦄ := by
    obtain ⟨⟨q,d⟩,run,fine,_⟩ := finishes (piece_runs (k := k+2) ok)
    exact returns run (fine.weaken le_rfl (by omega))
  unfold Clause.enter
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
      | none => exact returns rfl (fine.weaken le_rfl (by omega))
      | some t =>
        dsimp only
        go known_runs fine t as o _
        cases o with
        | none => exact returns rfl (fine.weaken le_rfl (by omega))
        | some t =>
          dsimp only
          go edge_runs (k := k+1) fine q.text t.text as d1 ⟨last,_⟩
          exact returns rfl (last.weaken le_rfl (by omega))
    | Arm family _ =>
      dsimp only
      go known_runs ok family as o _
      cases o with
      | none => exact own
      | some t => exact returns rfl (ok.weaken (by omega) (by omega))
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
      | none => exact returns rfl (fine.weaken le_rfl (by omega))
      | some t =>
        dsimp only
        go known_runs fine t.container as o _
        cases o with
        | none => exact returns rfl (fine.weaken le_rfl (by omega))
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
      | none => exact returns rfl (fine.weaken le_rfl (by omega))
      | some t =>
        dsimp only
        go opened_runs fine t.owner as o _
        cases o with
        | none => exact returns rfl (fine.weaken le_rfl (by omega))
        | some t =>
          dsimp only
          go between_runs fine q t true as d1 ⟨last,_⟩
          exact returns rfl last

end RustM4.Configured.SourceScheduledReadings
