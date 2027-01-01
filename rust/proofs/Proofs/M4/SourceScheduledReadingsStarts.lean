import Proofs.M4.SourceScheduledReadingsMoves

/-! New paths. A call starts one path, and the run behind it starts one more
for each receiver and view that has none. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks
open exposure.crossing (Crossings Path Selected)

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {a : exposure.Exposure} {x y : Crossings} {P e k M : Nat} {i : Usize} {id : graph.Instance}
  {n : graph.Node} {q : Path}

theorem head_runs (h : Finite g n) : exposure.crossing.head g n ⦃ m => Stored g m ⦄ := by
  unfold exposure.crossing.head
  induction h with
  | @intro n b read next ih =>
    have low := (List.getElem?_eq_some_iff.mp read).choose
    rw [exposure.crossing.head_loop.eq_def,(Admit.expr_iff ..).mpr read,bind_ok]
    cases eq : b.term
    case Dot m q z o c =>
      cases o with
      | some _ => exact returns rfl low
      | none => exact ih m q z c eq
    all_goals exact returns rfl low

private theorem begin_loop (fit : g.nodes.val.length ≤ Usize.max) : ∀ k (n : graph.Node) c
    (w : walk.Pending graph.Node), Drop g k n → Pile (Stored g) g.nodes.val.length c w →
      c + k ≤ g.nodes.val.length →
        Crossings.begin_loop g w n ⦃ z m => (∃ d, Pile (Stored g) g.nodes.val.length d z) ∧
          Stored g m ⦄ := by
  intro k
  induction k with
  | zero =>
    intro n c w drop pile _
    have low := drop.low
    cases drop with
    | @stop _ b read last =>
      rw [Crossings.begin_loop.eq_def,(Admit.expr_iff ..).mpr read,bind_ok]
      cases eq : b.term
      case Dot m q z o r =>
        cases o with
        | some _ => exact returns rfl ⟨⟨c,pile⟩,low⟩
        | none => exact (last m q z r eq).elim
      all_goals exact returns rfl ⟨⟨c,pile⟩,low⟩
  | succ k ih =>
    intro n c w drop pile room
    have low := drop.low
    cases drop with
    | @step _ _ m b q z r read dot rest =>
      rw [Crossings.begin_loop.eq_def,(Admit.expr_iff ..).mpr read,bind_ok,dot]
      dsimp only
      go pile.push_runs (y := n) low (by omega) fit as u next
      exact ih m (c+1) u rest next (by omega)

/-- One path more. -/
theorem begin_runs (h : Mapped p g s f map) (fin : Finite g n)
    (room : x.paths.val.length < Usize.max) (v : exposure.crossing.View) (open_ : Bool) :
    Crossings.begin x g ⟨s,f,map⟩ n v open_ ⦃ j y => ∃ q w, Laid g q ∧ j.val = x.paths.val.length ∧
      y = {x with paths := w} ∧ w.val = x.paths.val ++ [q] ⦄ := by
  have fit : g.nodes.val.length ≤ Usize.max := by scalar_tac
  obtain ⟨k,drop⟩ := drops fin
  unfold Crossings.begin
  go pile_new (Stored g) g.nodes.val.length as w none
  go begin_loop fit k n 0 w drop none (by have := drop.short; omega) as ⟨z,m⟩ ⟨⟨d,pile⟩,low⟩
  simp only [uncurry_apply_pair]
  go denoted_runs h low as o placed
  obtain ⟨w,push,all⟩ := RustM2.push x.paths
    { view := v, «public» := open_, steps := z, «at» := o
      checks := alloc.vec.Vec.new Selected, finished := core.option.Option.is_none o } room
  rw [push,bind_ok]
  exact returns rfl ⟨_,w,⟨⟨_,d,pile⟩,fun i hit => h.count ▸ placed i hit,by simp⟩,by simp,rfl,all⟩

theorem begun_exact (h : Calm g P e x) (id : graph.Instance) (v : exposure.crossing.View) :
    Crossings.begun x id v ⦃ o => (∀ i, o = some i → i.val < x.paths.val.length) ∧
      (o = none → ∀ t, exposure.crossing.tag v = .ok t → ¬ ∃ y, Entry x.known id t y) ⦄ := by
  unfold Crossings.begun
  obtain ⟨t,tag,_⟩ := finishes (tag_runs v)
  rw [tag,bind_ok]
  obtain ⟨o,get,hit⟩ := Ownership.indexed h.known.aligned id t
  rw [get,bind_ok]
  cases o with
  | none =>
    refine returns rfl ⟨by simp,fun _ u same => ?_⟩
    cases Result.ok_injective same
    rintro ⟨y,old⟩
    cases (hit y).mpr old
  | some i =>
    refine returns rfl ⟨fun j eq => ?_,by simp⟩
    obtain ⟨_,_,_,_,_,read⟩ := (hit j).mp eq
    exact h.marks j (List.mem_of_getElem? read)

/-- A path for a call of the walk. -/
theorem Calm.grow (h : Calm g P (e+1) x) {w : alloc.vec.Vec Path} (ok : Laid g q)
    (all : w.val = x.paths.val ++ [q]) : Calm g P e {x with paths := w} ∧
      Onward x {x with paths := w} ∧ w.val.length = x.paths.val.length + 1 := by
  have size : w.val.length = x.paths.val.length + 1 := by rw [all]; simp
  have room := h.room
  refine ⟨⟨h.known,fun i hit => ?_,?_,fun r hit => ?_,h.pieces,h.owners⟩,
    ⟨rfl,rfl,by dsimp only; omega,le_rfl⟩,size⟩
  · have := h.marks i hit
    dsimp only
    omega
  · dsimp only
    omega
  · have hit : r ∈ x.paths.val ++ [q] := all ▸ hit
    rcases List.mem_append.mp hit with hit | hit
    · exact h.paths r hit
    · cases List.mem_singleton.mp hit
      exact ok

/-- A path for a receiver that has none yet. -/
theorem Calm.enter_runs (h : Calm g P e x) {w : alloc.vec.Vec Path} (ok : Laid g q)
    (all : w.val = x.paths.val ++ [q]) (few : g.bodies.val.length * 3 < Usize.max)
    (low : id.val < g.bodies.val.length) {t j : Usize} (tag : t.val < 3)
    (new : ¬ ∃ y, Entry x.known id t y) (last : j.val = x.paths.val.length) :
    scope.Index.insert x.known id t j ⦃ _ u =>
      Calm g P e {x with paths := w, known := u} ∧
        Onward x {x with paths := w, known := u} ∧
        owed u (fun _ _ => 1) g.bodies.val.length 3 + 1 =
          owed x.known (fun _ _ => 1) g.bodies.val.length 3 ∧
        w.val.length = x.paths.val.length + 1 ⦄ := by
  have size : w.val.length = x.paths.val.length + 1 := by rw [all]; simp
  obtain ⟨⟨fresh,u⟩,run,_,old,_⟩ := finishes
    (insert_any h.known.aligned id t j (h.known.size.trans_lt few))
  obtain ⟨⟨fresh',u'⟩,run',kept,_,more⟩ := finishes (h.known.insert_runs j low tag few)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans run'))
  have yes : fresh = true := by
    obtain ⟨b,z,same,_,test,_⟩ := Ownership.insert h.known.aligned id t j (h.known.size.trans_lt few)
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans same))
    exact test.mpr new
  obtain ⟨entries,less⟩ := more yes
  have less := less fun _ _ => 1
  have room := h.room
  refine returns run ⟨⟨kept,fun i hit => ?_,?_,fun r hit => ?_,h.pieces,h.owners⟩,
    ⟨rfl,rfl,by dsimp only; omega,le_rfl⟩,less,size⟩
  · dsimp only at hit ⊢
    rw [entries] at hit
    rcases List.mem_append.mp hit with hit | hit
    · have := h.marks i hit
      omega
    · cases List.mem_singleton.mp hit
      omega
  · dsimp only
    omega
  · have hit : r ∈ x.paths.val ++ [q] := all ▸ hit
    rcases List.mem_append.mp hit with hit | hit
    · exact h.paths r hit
    · cases List.mem_singleton.mp hit
      exact ok

/-- A free pair of the grid leaves room for one path. -/
private theorem Calm.spare (h : Calm g P e x) (few : g.bodies.val.length * 3 < Usize.max)
    (low : id.val < g.bodies.val.length) {t : Usize} (tag : t.val < 3)
    (new : ¬ ∃ y, Entry x.known id t y) : x.paths.val.length < P := by
  have room := h.room
  obtain ⟨⟨fresh,u⟩,run,_,_,more⟩ := finishes (h.known.insert_runs 0#usize low tag few)
  obtain ⟨b,z,same,_,test,_⟩ :=
    Ownership.insert h.known.aligned id t 0#usize (h.known.size.trans_lt few)
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans same))
  have less := (more (test.mpr new)).2 fun _ _ => 1
  omega

theorem referred_runs (h : View p g s f) (ends : Ending g) (low : id.val < p.bodies.val.length) :
    exposure.crossing.referred g id ⦃ o => ∀ t, o = some t → Finite g t ⦄ := by
  unfold exposure.crossing.referred
  go h.body low as b ⟨read,_⟩
  cases eq : b.kind
  case Alias t r w =>
    dsimp only
    split
    · next yes =>
      subst yes
      refine returns rfl fun m same => ?_
      cases same
      exact ends b (List.mem_of_getElem? read) t w eq
    · exact returns rfl (by simp)
  all_goals exact returns rfl (by simp)

private theorem run_loop (h : Mapped p g s f map) (ends : Ending g)
    (few : g.bodies.val.length * 3 < Usize.max) (cap : P ≤ Usize.max) (wide : M ≤ Usize.max) :
    ∀ N (w : walk.Pending Usize) (x : Crossings) c, left x.clock < N → Calm g P e x →
      (x.limit.val = 0 ∨ Owners g a) →
      Pile (fun i : Usize => i.val < x.paths.val.length) M c w →
      c + owed x.known (fun _ _ => 1) g.bodies.val.length 3 ≤ M →
        Crossings.run_loop w x g s f map a ⦃ y => Calm g P e y ∧ Onward x y ⦄ := by
  intro N
  induction N with
  | zero => intro w x c bad; omega
  | succ N ih =>
    intro w x c fuel calm own pile room
    rw [Crossings.run_loop.eq_def]
    go pile.pop_runs as ⟨o,w1⟩ ⟨_,each⟩
    simp only [uncurry_apply_pair]
    cases o with
    | none => exact returns rfl ⟨calm,.refl x⟩
    | some i =>
      obtain ⟨low,d,same,rest⟩ := each i rfl
      dsimp only
      go spend_runs x.clock as ⟨b,m⟩ ⟨_,le,less,_⟩
      simp only [uncurry_apply_pair]
      have calm1 := calm.clock m
      have step1 : Onward x {x with clock := m} := ticked le
      split
      case isFalse => exact returns rfl ⟨calm1,step1⟩
      next paid =>
      have less := less paid
      -- Every way on leaves no more work than it found.
      have next : ∀ (y : Crossings) (v : walk.Pending Usize) c', Calm g P e y → Onward x y →
          left y.clock ≤ left m → Pile (fun i : Usize => i.val < y.paths.val.length) M c' v →
          c' + owed y.known (fun _ _ => 1) g.bodies.val.length 3 ≤ M →
          Crossings.run_loop v y g s f map a ⦃ y => Calm g P e y ∧ Onward x y ⦄ := by
        intro y v c' ok on low' pile' room'
        obtain ⟨z,run,ok',on'⟩ := finishes (ih v y c' (by omega) ok (on.limit ▸ own) pile' room')
        exact returns run ⟨ok',on.trans on'⟩
      -- One step along the path, which waits again unless it has ended.
      have forward : ∀ id : graph.Instance, id.val < p.bodies.val.length → (do
          let (b,y) ← Crossings.advance {x with clock := m} g ⟨s,f,map⟩ a i id
          if b then do
            let v ← walk.Pending.push w1 i
            Crossings.run_loop v y g s f map a
          else Crossings.run_loop w1 y g s f map a) ⦃ y => Calm g P e y ∧ Onward x y ⦄ := by
        intro id inside
        obtain ⟨⟨b,y⟩,run,⟨ok,on,size,same'⟩⟩ := finishes
          (advance_runs (x := {x with clock := m}) h calm1 own low inside)
        rw [run,bind_ok,uncurry_apply_pair]
        have pile' := rest.map (Q := fun i : Usize => i.val < y.paths.val.length)
          fun j low => by rw [size]; exact low
        split
        · go pile'.push_runs (y := i) (by rw [size]; exact low) (by omega) wide as v more
          exact next y v (d+1) ok (step1.trans on) on.left more (by rw [same']; dsimp only; omega)
        · exact next y w1 d ok (step1.trans on) on.left pile' (by rw [same']; dsimp only; omega)
      go path_runs (x := {x with clock := m}) low as q read
      have old := calm.paths q (List.mem_of_getElem? read)
      cases here : q.at with
      | none => exact next _ w1 d calm1 step1 le_rfl rest (by dsimp only; omega)
      | some id =>
        dsimp only
        have inside : id.val < p.bodies.val.length := h.count ▸ old.here id here
        split
        · exact next _ w1 d calm1 step1 le_rfl rest (by dsimp only; omega)
        go referred_runs h.toView ends inside as o fin
        cases o with
        | none => exact forward id inside
        | some t =>
          dsimp only
          go begun_exact calm1 id q.view as o ⟨_,new⟩
          cases o with
          | some j =>
            simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,↓reduceIte]
            exact forward id inside
          | none =>
            simp only [core.option.Option.is_none,Option.isNone_none,↓reduceIte]
            obtain ⟨t',tag,small⟩ := finishes (tag_runs q.view)
            have new := new rfl t' tag
            have low' : id.val < g.bodies.val.length := old.here id here
            have spare := calm1.spare few low' small new
            go begin_runs (x := {x with clock := m}) h (fin t rfl) (spare.trans_le cap) q.view false
              as ⟨j,y⟩ ⟨r,v,laid,last,same1,all⟩
            subst same1
            simp only [uncurry_apply_pair]
            rw [tag,bind_ok]
            go calm1.enter_runs laid all few low' small new last as ⟨_,u⟩ ⟨ok,on,less1,size⟩
            simp only [uncurry_apply_pair]
            have pile' := rest.map (Q := fun i : Usize => i.val < v.val.length)
              fun j low => by rw [size]; exact Nat.lt_succ_of_lt low
            go pile'.push_runs (y := i) (by rw [size]; exact Nat.lt_succ_of_lt low) (by omega)
              wide as w2 more
            have fits := more.low
            go more.push_runs (y := j) (by rw [size,last]; exact Nat.lt_succ_self _)
              (by dsimp only at less1; omega) wide as w3 more
            exact next _ w3 (d+1+1) ok (step1.trans on) le_rfl more
              (by dsimp only at less1 ⊢; omega)

/-- The run behind one start. -/
theorem run_runs (h : Mapped p g s f map) (ends : Ending g)
    (few : g.bodies.val.length * 3 < Usize.max) (cap : P ≤ Usize.max) (calm : Calm g P e x)
    (own : x.limit.val = 0 ∨ Owners g a) (low : i.val < x.paths.val.length) :
    Crossings.run x g ⟨s,f,map⟩ a i ⦃ y => Calm g P e y ∧ Onward x y ⦄ := by
  have full := calm.known.full
  unfold Crossings.run
  go pile_new (fun i : Usize => i.val < x.paths.val.length) (1 + g.bodies.val.length * 3) as w none
  go none.push_runs (y := i) low (by omega) (by omega) as w one
  exact run_loop h ends few cap (by omega) _ w x (0+1) (Nat.lt_succ_self _) calm own one (by omega)

/-- A new path with everything behind it. -/
theorem follow_runs (h : Mapped p g s f map) (ends : Ending g)
    (few : g.bodies.val.length * 3 < Usize.max) (cap : P ≤ Usize.max) (calm : Calm g P (e+1) x)
    (own : x.limit.val = 0 ∨ Owners g a) (fin : Finite g n) (v : exposure.crossing.View)
    (open_ : Bool) :
    Crossings.follow x g ⟨s,f,map⟩ a n v open_ ⦃ j y => j.val < y.paths.val.length ∧
      Calm g P e y ∧ Onward x y ⦄ := by
  have room := calm.room
  unfold Crossings.follow
  go begin_runs (x := x) h fin (by omega) v open_ as ⟨j,y⟩ ⟨q,w,laid,last,same,all⟩
  subst same
  simp only [uncurry_apply_pair]
  obtain ⟨ok,on,size⟩ := calm.grow laid all
  have low : j.val < w.val.length := by omega
  go run_runs (x := {x with paths := w}) h ends few cap ok own low as z ⟨ok',on'⟩
  exact returns rfl ⟨low.trans_le on'.longer,ok',on.trans on'⟩

/-- Where a body leads, once its own receiver has been followed. -/
theorem place_runs (h : Mapped p g s f map) (ends : Ending g)
    (few : g.bodies.val.length * 3 < Usize.max) (cap : P ≤ Usize.max) (calm : Calm g P e x)
    (own : x.limit.val = 0 ∨ Owners g a) (inside : id.val < p.bodies.val.length)
    (v : exposure.crossing.View) :
    Crossings.place x g ⟨s,f,map⟩ a id v ⦃ o y => Placed p o ∧ Calm g P e y ∧ Onward x y ⦄ := by
  have low : id.val < g.bodies.val.length := h.count.symm ▸ inside
  unfold Crossings.place
  go referred_runs h.toView ends inside as o fin
  refine via (fun q : Crossings × graph.Instance => q.2 = id ∧ Calm g P e q.1 ∧ Onward x q.1)
    ?_ fun ⟨y,j⟩ ⟨same,ok,on⟩ => ?_
  · cases o with
    | none => exact returns rfl ⟨rfl,calm,.refl x⟩
    | some t =>
      dsimp only
      go begun_exact calm id v as o ⟨_,new⟩
      cases o with
      | some j =>
        simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,↓reduceIte]
        exact returns rfl ⟨rfl,calm,.refl x⟩
      | none =>
        simp only [core.option.Option.is_none,Option.isNone_none,↓reduceIte]
        obtain ⟨t',tag,small⟩ := finishes (tag_runs v)
        have new := new rfl t' tag
        have spare := calm.spare few low small new
        go begin_runs (x := x) h (fin t rfl) (spare.trans_le cap) v false
          as ⟨j,y⟩ ⟨r,w,laid,last,same1,all⟩
        subst same1
        simp only [uncurry_apply_pair]
        rw [tag,bind_ok]
        go calm.enter_runs laid all few low small new last as ⟨_,u⟩ ⟨ok,on,_,size⟩
        simp only [uncurry_apply_pair]
        go run_runs (i := j) (x := {x with paths := w, known := u}) h ends few cap ok own
          (by dsimp only; omega) as z ⟨ok',on'⟩
        exact returns rfl ⟨rfl,ok',on.trans on'⟩
  · dsimp only at same ok on
    subst same
    simp only [uncurry_apply_pair]
    go structure_runs h.toView ok inside v as o placed
    exact returns rfl ⟨placed,ok,on⟩

end RustM4.Configured.SourceScheduledReadings
