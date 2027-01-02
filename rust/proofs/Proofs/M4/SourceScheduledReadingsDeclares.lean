import Proofs.M4.SourceScheduledReadingsEntries
import Proofs.M4.SourceReachedSettlementClose

/-! Declarations and opens of a clause. A declaration brings its parts and
edges, and an open target brings one path and two edges. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks hiding Stored
open exposure.clause (Clause Piece Part)
open exposure.crossing (Crossings)

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {a : exposure.Exposure} {c d : Clause} {P e r k m M : Nat} {i j : Usize} {id : graph.Instance}
  {n : graph.Node}

private theorem zero_low : (0#usize : Usize).val < 1 := by decide

/-- The fields of a clause as the loops hand them back. -/
def spread (c : Clause) (q : Piece) := (c.changes,c.readers,c.pieces,c.targets,c.lists,c.provided,
  c.modules,c.inside,c.under,c.seen,c.work,c.paths,q)

private theorem declare_loop (few : g.bodies.val.length * 3 < Usize.max) (q : Piece) :
    ∀ (xs : List graph.Instance) it c, Rest it xs → (∀ i ∈ xs, i.val < g.bodies.val.length) →
      Clear g P e (r + 2 * xs.length) (k + 3 * xs.length) c →
        Clause.declare_loop it c.changes c.readers c.pieces c.targets c.lists c.provided c.modules
          c.inside c.under c.seen c.work c.paths q
            ⦃ x => ∃ d, Clear g P e r k d ∧ x = spread d q ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it c rest _ ok
    rw [Clause.declare_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨c,ok,rfl⟩
  | cons x xs ih =>
    intro it c rest all ok
    obtain ⟨jt,get,later⟩ := more rest
    have size : (x :: xs).length = xs.length + 1 := rfl
    rw [size] at ok
    rw [Clause.declare_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go piece_runs (r := r + 2 * xs.length) (k := k + 3 * xs.length + 2)
      (c := c) (ok.weaken (by omega) (by omega)) as ⟨t,c1⟩ ⟨one,_⟩
    simp only [uncurry_apply_pair]
    go edge_runs (k := k + 3 * xs.length + 1) one t.text q.text as c2 ⟨two,_⟩
    go edge_runs two t.value q.value as c3 ⟨three,_⟩
    go three.pieces.insert_runs (a := x) (b := 0#usize) t (all x List.mem_cons_self) zero_low
      (by omega) as ⟨_,u⟩ ⟨kept,_⟩
    simp only [uncurry_apply_pair]
    exact ih jt {c3 with pieces := u} later (fun y hit => all y (List.mem_cons_of_mem x hit))
      {three with pieces := kept}

theorem declare_runs (h : Mapped p g s f map) (few : g.bodies.val.length * 3 < Usize.max)
    (low : id.val < p.bodies.val.length)
    (ok : Clear g P e (r + (5 + 2 * brood g id.val)) (k + (8 + 3 * brood g id.val)) c) :
    Clause.declare c g s id ⦃ d => Clear g P e r k d ⦄ := by
  have low' : id.val < g.bodies.val.length := h.count ▸ low
  unfold Clause.declare
  go enter_runs (r := r + (3 + 2 * brood g id.val)) (k := k + (5 + 3 * brood g id.val)) h.toView
    (ok.weaken (by omega) (by omega)) low as ⟨q,c1⟩ one
  simp only [uncurry_apply_pair]
  go one.pieces.insert_runs (a := id) (b := 0#usize) q low' zero_low (by omega) as ⟨_,u⟩ ⟨kept,_⟩
  simp only [uncurry_apply_pair]
  go holders_runs h.toView low as v ⟨size,all⟩
  go spends_runs c1.paths.clock (alloc.vec.Vec.len v) as ⟨paid,clock⟩ ⟨le,_⟩
  simp only [uncurry_apply_pair]
  have base : Clear g P e (r + 3 + 2 * v.val.length) (k + 5 + 3 * v.val.length)
      {c1 with pieces := u} :=
    Clear.weaken (c := {c1 with pieces := u}) {one with pieces := kept} (by omega) (by omega)
  have two := base.tick (m := clock) (u := 0) le
  split
  case isFalse => exact returns rfl (two.weaken (by omega) (by omega))
  go iter_runs v as it rest
  go declare_loop few q v.val it _ rest (fun i hit => h.count ▸ all i hit) two as x ⟨c2,three,same⟩
  subst same
  simp only [spread,uncurry_apply_pair]
  go h.body low as b ⟨_,fields⟩
  go bundle_runs fields.1 as ys _
  refine via (fun _ => True) (returns rfl trivial) fun b1 _ => ?_
  refine via (fun x => ∃ d, Clear g P e (r+1) (k+2) d ∧ x = (d.changes,d.readers,d.pieces,d.targets,
    d.lists,d.provided,d.modules,d.inside,d.under,d.seen,d.work,d.paths)) ?_ ?_
  · split
    · exact returns rfl ⟨c2,three.weaken (by omega) (by omega),rfl⟩
    · go piece_runs (r := r+1) (k := k+4) (c := c2) three as ⟨t,c3⟩ ⟨four,_⟩
      simp only [uncurry_apply_pair]
      go between_runs (k := k+2) four t q true as c4 ⟨five,_⟩
      go five.targets.insert_runs (a := id) (b := 0#usize) t low' zero_low (by omega)
        as ⟨_,w⟩ ⟨kept,_⟩
      exact returns rfl ⟨{c4 with targets := w},{five with targets := kept},rfl⟩
  rintro _ ⟨c3,four,rfl⟩
  simp only [uncurry_apply_pair]
  go part_runs (c := c3) four as ⟨t,c4⟩ ⟨five,_⟩
  simp only [uncurry_apply_pair]
  go infers_runs h.toView low as b2 _
  refine via (Clear g P e r (k+1)) ?_ fun c5 six => ?_
  · split
    · obtain ⟨z,run,fine,_⟩ := finishes (edge_runs (k := k+1) five q.value t)
      exact returns run fine
    · exact returns rfl (five.weaken le_rfl (by omega))
  go level_runs h.ground low as l _
  refine via (Clear g P e r k) ?_ fun c6 seven => ?_
  · cases l.parent with
    | none => exact returns rfl (six.weaken le_rfl (by omega))
    | some y =>
      dsimp only
      go list_runs six y as o _
      cases o with
      | none => exact returns rfl (six.weaken le_rfl (by omega))
      | some y =>
        obtain ⟨z,run,fine,_⟩ := finishes (edge_runs six y t)
        exact returns run fine
  go seven.lists.insert_runs (a := id) (b := 0#usize) t low' zero_low (by omega) as ⟨_,w⟩ ⟨kept,_⟩
  exact returns rfl {seven with lists := kept}

private theorem module_loop (h : View p g s f) (few : g.bodies.val.length * 3 < Usize.max) :
    ∀ N (o : Option graph.Instance) (t : scope.Index Unit), Kept t g.bodies.val.length 1 →
      owed t (fun _ _ => 1) g.bodies.val.length 1 < N → Inner p o →
        Clause.module_loop o t s ⦃ u => Kept u g.bodies.val.length 1 ⦄ := by
  intro N
  induction N with
  | zero => intro o t _ bad; omega
  | succ N ih =>
    intro o t kept fuel inner
    have stop : Inner p none := fun _ no => by cases no
    rw [Clause.module_loop.eq_def]
    cases o with
    | none => exact returns rfl kept
    | some i =>
      have low := inner i rfl
      dsimp only
      go level_runs h.ground low as l ⟨read,_⟩
      have last : ∀ {u : scope.Index Unit}, Kept u g.bodies.val.length 1 →
          Clause.module_loop none u s ⦃ u => Kept u g.bodies.val.length 1 ⦄ := fun {u} ok => by
        rw [Clause.module_loop.eq_def]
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

theorem module_runs (h : View p g s f) (few : g.bodies.val.length * 3 < Usize.max)
    (ok : Clear g P e r k c) (low : id.val < p.bodies.val.length) :
    Clause.module c s id ⦃ d => Clear g P e r k d ⦄ := by
  unfold Clause.module
  go ok.modules.insert_runs (a := id) (b := 0#usize) () (h.count ▸ low) zero_low (by omega)
    as ⟨_,u⟩ ⟨kept,_⟩
  simp only [uncurry_apply_pair]
  go module_loop h few _ (some id) c.inside ok.inside (Nat.lt_succ_self _)
    (fun _ same => by cases same; exact low) as w kept'
  exact returns rfl {ok with modules := kept, inside := kept'}

private theorem provide_loop (h : View p g s f) : ∀ (xs : List graph.Member) it
    (t : scope.Index Unit), Rest it xs → (∀ x ∈ xs, x.val < p.members.val.length) → Aligned t →
      t.entries.val.length + xs.length ≤ m → m ≤ Usize.max →
        Clause.provide_loop it t g id ⦃ u => Aligned u ∧ u.entries.val.length ≤ m ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it t rest _ ok size _
    rw [Clause.provide_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨ok,size⟩
  | cons x xs ih =>
    intro it t rest all ok size top
    obtain ⟨jt,get,later⟩ := more rest
    rw [List.length_cons] at size
    have all' := fun y hit => all y (List.mem_cons_of_mem x hit)
    rw [Clause.provide_loop.eq_def,get,bind_ok,uncurry_apply_pair]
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

theorem provide_runs (h : View p g s f) (ok : Clear g P e r k c)
    (low : j.val < p.bodies.val.length) :
    Clause.provide c g id j ⦃ d => Clear g P e r k d ⦄ := by
  unfold Clause.provide
  go h.body (i := j) low as b ⟨read,_⟩
  dsimp only
  go spends_runs c.paths.clock (alloc.vec.Vec.len b.properties) as ⟨b1,m⟩ ⟨le,paid⟩
  simp only [uncurry_apply_pair]
  have plain := ok.tick (m := m) (u := 0) (by omega)
  split
  · next yes =>
    have less := paid yes
    have len : (alloc.vec.Vec.len b.properties).val = b.properties.val.length := by simp
    have size := ok.provided.2
    go iter_runs b.properties as it rest
    go provide_loop (m := c.provided.entries.val.length + b.properties.val.length) h
      b.properties.val it c.provided rest (h.declared b (List.mem_of_getElem? read)) ok.provided.1
      le_rfl (by omega) as u ⟨fine,few⟩
    exact returns rfl {plain with provided := ⟨fine,by dsimp only; omega⟩}
  · exact returns rfl plain

/-- New paths replace the old ones. -/
theorem Clear.crossed {e' : Nat} (h : Clear g P e' r k c) {y : Crossings} (calm : Calm g P e y)
    (on : Onward c.paths y) : Clear g P e r k {c with paths := y} := by
  have less := on.left
  exact {h with
    edges := fun l hit => by have := h.edges l hit; dsimp only; omega
    fresh := by have := h.fresh; dsimp only; omega
    provided := ⟨h.provided.1,by have := h.provided.2; dsimp only; omega⟩
    seen := ⟨h.seen.1,by have := h.seen.2; dsimp only; omega⟩
    calm := calm
    limit := by dsimp only; rw [on.limit]; exact h.limit
    paid := by have := h.paid; dsimp only; omega}

private theorem opens_loop (h : Mapped p g s f map) (ends : Ending g)
    (few : g.bodies.val.length * 3 < Usize.max) (cap : P ≤ Usize.max)
    (low : id.val < p.bodies.val.length) (t : Piece) : ∀ (xs : List graph.Node) it c, Rest it xs →
      (∀ n ∈ xs, Finite g n) → Clear g P (e + xs.length) r (k + 2 * xs.length) c →
        Clause.opens_loop it c g s f map a id t ⦃ d => Clear g P e r k d ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it c rest _ ok
    rw [Clause.opens_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ok
  | cons x xs ih =>
    intro it c rest all ok
    obtain ⟨jt,get,later⟩ := more rest
    have size : (x :: xs).length = xs.length + 1 := rfl
    rw [size] at ok
    have all' := fun y hit => all y (List.mem_cons_of_mem x hit)
    have fin := all x List.mem_cons_self
    rw [Clause.opens_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go follow_runs (a := a) h ends few cap (e := e + xs.length) ok.calm (.inl ok.limit) fin
      .Written false as ⟨i,y⟩ ⟨inside,calm,on⟩
    simp only [uncurry_apply_pair]
    go calm.end_runs inside as o found
    have moved := ok.crossed calm on
    refine via (Clear g P (e + xs.length) r (k + 2 * (xs.length + 1))) ?_ fun c1 one => ?_
    · cases o with
      | none => exact module_runs h.toView few moved low
      | some q => exact provide_runs h.toView moved (h.count ▸ found q rfl)
    have next : ∀ d, Clear g P (e + xs.length) r (k + 2 * xs.length) d →
        Clause.opens_loop jt d g s f map a id t ⦃ d => Clear g P e r k d ⦄ :=
      fun d ok => ih jt d later all' ok
    have idle := next c1 (one.weaken le_rfl (by omega))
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

/-- How many open targets a body writes. -/
def aims (g : graph.Graph) (i : Nat) : Nat :=
  match g.bodies.val[i]? with
  | some b => match g.rows.val[b.opens.val]? with
    | some v => v.val.length
    | none => 0
  | none => 0

theorem opens_runs (h : Mapped p g s f map) (ends : Ending g)
    (few : g.bodies.val.length * 3 < Usize.max) (cap : P ≤ Usize.max)
    (low : id.val < p.bodies.val.length) (t : Piece)
    (aimed : ∀ x v, g.bodies.val[id.val]? = some x → g.rows.val[x.opens.val]? = some v →
      ∀ n ∈ v.val, Finite g n)
    (ok : Clear g P (e + aims g id.val) r (k + 2 * aims g id.val) c) :
    Clause.opens c g ⟨s,f,map⟩ a id t ⦃ d => Clear g P e r k d ⦄ := by
  unfold Clause.opens
  go h.body low as b ⟨read,fields⟩
  go bundle_runs fields.1 as ys ⟨v,row,list⟩
  dsimp only
  go spends_runs c.paths.clock (Slice.len ys) as ⟨paid,clock⟩ ⟨le,_⟩
  simp only [uncurry_apply_pair]
  have next := ok.tick (m := clock) (u := 0) le
  split
  case isFalse =>
    have room := next.weaken (k' := k) le_rfl (by omega)
    exact returns rfl {room with calm := room.calm.spend (Nat.le_add_right _ _)}
  go slice_runs ys as it rest
  rw [list] at rest
  have size : aims g id.val = v.val.length := by simp [aims,read,row]
  rw [size] at next
  exact opens_loop h ends few cap low t v.val it _ rest (aimed b v read row) next

end RustM4.Configured.SourceScheduledReadings
