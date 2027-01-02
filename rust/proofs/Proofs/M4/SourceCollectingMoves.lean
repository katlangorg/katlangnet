import Proofs.M4.SourceCollectingGrow
import Proofs.M4.SourceScheduledReadingsStarts

/-! Every metered call that moves a path. A paid unit of work grants one
path, and one owner that a check records. So neither the requirements of
the stored checks nor the owners need a premise. -/

namespace RustM4.Configured.SourceCollecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks
open SourceScheduledReadings (Stored Chosen Laid Pile Placed Onward Ending ticked path_runs
  edit_runs edited placed_none insert_any owed denoted_runs begin_runs pile_new tag_runs
  referred_runs)
open exposure.crossing (Path Selected)

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {a : exposure.Exposure} {x y : exposure.crossing.Crossings} {P e k M : Nat} {i : Usize}
  {id : graph.Instance} {n : graph.Node} {q : Path}

/-- The paths of a clock that still grants `left` starts, and `e` more. No
call that keeps its text reads the limit, so the older facts hold for a
state that records nothing. -/
structure Calm (g : graph.Graph) (P e : Nat) (x : exposure.crossing.Crossings) : Prop where
  base : SourceScheduledReadings.Calm g P (left x.clock + e) {x with limit := 0#usize}
  owners : x.limit.val = 0 ∨
    (Aligned x.owners ∧ x.owners.entries.val.length + left x.clock ≤ Usize.max)

private theorem thin {c : Nat} (h : SourceScheduledReadings.Calm g P e x) (le : c ≤ e) :
    SourceScheduledReadings.Calm g P c x :=
  ⟨h.known,h.marks,by have := h.room; omega,h.paths,h.pieces,h.owners⟩

/-- A payment grants new paths. -/
theorem Calm.paid (h : Calm g P e x) {m : budget.Meter} {k : Nat} (le : left m + k ≤ left x.clock) :
    Calm g P (e+k) {x with clock := m} := by
  refine ⟨(thin h.base (c := left m + (e+k)) (by omega)).clock m,?_⟩
  rcases h.owners with zero | ⟨ok,room⟩
  · exact .inl zero
  · exact .inr ⟨ok,by dsimp only; omega⟩

/-- Only the clock changes. -/
private theorem Calm.clock (h : Calm g P e x) {m : budget.Meter} (le : left m ≤ left x.clock) :
    Calm g P e {x with clock := m} := h.paid (k := 0) le

/-- Room that is not used may be given back. -/
theorem Calm.weaken {c : Nat} (h : Calm g P e x) (le : c ≤ e) : Calm g P c x :=
  ⟨thin h.base (by omega),h.owners⟩

private theorem Calm.edit (h : Calm g P e x) (i : Usize) {r : Path} (ok : Laid g r) :
    Calm g P e {x with paths := RustM3.write x.paths i r} := ⟨h.base.edit i ok,h.owners⟩

/-- Only the paths move, and no new one starts. -/
private structure Moved (g : graph.Graph) (P e : Nat) (x y : exposure.crossing.Crossings) :
    Prop where
  calm : Calm g P e y
  on : Onward x y
  size : y.paths.val.length = x.paths.val.length
  known : y.known = x.known

private theorem Moved.trans {z : exposure.crossing.Crossings} (h : Moved g P e x y)
    (k : Moved g P e y z) : Moved g P e x z :=
  ⟨k.calm,h.on.trans k.on,k.size.trans h.size,k.known.trans h.known⟩

private theorem Moved.refl (h : Calm g P e x) : Moved g P e x x := ⟨h,.refl x,rfl,rfl⟩

private theorem moved_clock (h : Calm g P e x) {m : budget.Meter} (le : left m ≤ left x.clock) :
    Moved g P e x {x with clock := m} := ⟨h.clock le,ticked le,rfl,rfl⟩

private theorem moved_edit (h : Calm g P e x) (i : Usize) {r : Path} (ok : Laid g r) :
    Moved g P e x {x with paths := RustM3.write x.paths i r} :=
  ⟨h.edit i ok,edited i r,by simp [RustM3.write_val],rfl⟩

/-- Every owner of a list has been paid before the first one is stored. -/
private theorem record_loop {b : Nat} : ∀ (xs : List exposure.Requirement) it
    (t : scope.Index Unit) fresh, Rest it xs → Aligned t →
      t.entries.val.length + xs.length + b ≤ Usize.max →
        exposure.crossing.Crossings.record_loop it t i fresh ⦃ u _ =>
          Aligned u ∧ u.entries.val.length + b ≤ Usize.max ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it t fresh rest ok room
    rw [exposure.crossing.Crossings.record_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨ok,by simpa using room⟩
  | cons r xs ih =>
    intro it t fresh rest ok room
    obtain ⟨jt,get,later⟩ := more rest
    rw [List.length_cons] at room
    rw [exposure.crossing.Crossings.record_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go insert_any ok i r.owner () (by omega) as ⟨new,u⟩ ⟨next,same,grown⟩
    simp only [uncurry_apply_pair]
    have room : u.entries.val.length + xs.length + b ≤ Usize.max := by
      cases new with
      | false => rw [same rfl]; omega
      | true =>
        rw [(grown rfl).2.1,List.length_append,List.length_singleton]
        omega
    split
    · exact ih jt u true later next room
    · exact ih jt u fresh later next room

private theorem record_runs (h : Calm g P e x) (low : i.val < x.paths.val.length) {c : Selected}
    (ok : Chosen g c) :
    katlang_kernel.exposure.crossing.Crossings.record x a i c ⦃ y => Moved g P e x y ⦄ := by
  have still : Moved g P e x x := Moved.refl h
  unfold katlang_kernel.exposure.crossing.Crossings.record
  go path_runs low as q read
  dsimp only
  split
  · exact returns rfl still
  next free =>
  have less : q.checks.val.length < x.limit.val := by
    have : ¬ (alloc.vec.Vec.len q.checks).val ≥ x.limit.val := free
    simpa using this
  have positive : x.limit.val ≠ 0 := by omega
  obtain ⟨table,few⟩ := h.owners.resolve_left positive
  go get_runs _ _ as o same
  cases o with
  | none => exact returns rfl still
  | some v =>
    dsimp only
    go spent_runs x.clock (alloc.vec.Vec.len v) as ⟨b,m⟩ ⟨later,_,less'⟩
    simp only [uncurry_apply_pair]
    have le := later.left
    split
    case isFalse => exact returns rfl (moved_clock h le)
    next paid =>
    have fits := less' paid
    have size : (alloc.vec.Vec.len v).val = v.val.length := by simp
    go iter_runs v as it rest
    go record_loop (b := left m) v.val it x.owners false rest table (by omega) as ⟨t,fresh⟩
      ⟨next,room⟩
    simp only [uncurry_apply_pair]
    have base : Calm g P e {x with clock := m, owners := t} := by
      have old := (h.clock le).base
      exact ⟨⟨old.known,old.marks,old.room,old.paths,old.pieces,.inl rfl⟩,.inr ⟨next,room⟩⟩
    have step : Moved g P e x {x with clock := m, owners := t} := ⟨base,⟨rfl,rfl,le_rfl,le⟩,rfl,rfl⟩
    split
    · go edit_runs (x := {x with clock := m, owners := t}) low as ⟨r,back⟩ ⟨again,eq⟩
      simp only [uncurry_apply_pair]
      cases Option.some.inj (read.symm.trans again)
      have top : x.limit.val ≤ Usize.max := by scalar_tac
      obtain ⟨w,push,all⟩ := RustM2.push q.checks c (by omega)
      rw [push,bind_ok,eq]
      have old := h.base.paths q (List.mem_of_getElem? read)
      refine returns rfl (step.trans (moved_edit base i ⟨old.steps,old.here,fun z hit => ?_⟩))
      rw [show ({q with checks := w} : Path).checks.val = q.checks.val ++ [c] from all] at hit
      rcases List.mem_append.mp hit with hit | hit
      · exact old.checks z hit
      · cases List.mem_singleton.mp hit
        exact ok
    · exact returns rfl step

private theorem cross_loop {i j : Usize} : ∀ N (k : Usize) (x : exposure.crossing.Crossings),
    left x.clock < N → Calm g P e x → i.val < x.paths.val.length → j.val < x.paths.val.length →
      katlang_kernel.exposure.crossing.Crossings.cross_loop k x a i j ⦃ y => Moved g P e x y ⦄ := by
  intro N
  induction N with
  | zero => intro k x bad; omega
  | succ N ih =>
    intro k x fuel h low low'
    rw [katlang_kernel.exposure.crossing.Crossings.cross_loop.eq_def]
    obtain ⟨o,run,ok⟩ := finishes (SourceScheduledReadings.check_runs h.base low' k)
    rw [show exposure.crossing.Crossings.check x j k = .ok o from run,bind_ok]
    cases o with
    | none => exact returns rfl (Moved.refl h)
    | some c =>
      dsimp only
      go spend_runs x.clock as ⟨b,m⟩ ⟨_,le,less,_⟩
      simp only [uncurry_apply_pair]
      have one : Moved g P e x {x with clock := m} := moved_clock h le
      split
      · next paid =>
        go record_runs one.calm low (ok c rfl) as y next
        have both := one.trans next
        simp only [lift,bind_ok]
        have less := less paid
        have down : left y.clock ≤ left m := next.on.left
        obtain ⟨z,run,last⟩ := finishes (ih (core.num.Usize.saturating_add k 1#usize) y (by omega)
          both.calm (both.size ▸ low) (both.size ▸ low'))
        exact returns run (both.trans last)
      · exact returns rfl one

private theorem cross_runs {j : Usize} (h : Calm g P e x) (low : i.val < x.paths.val.length)
    (low' : j.val < x.paths.val.length) :
    katlang_kernel.exposure.crossing.Crossings.cross x a i j ⦃ y => Moved g P e x y ⦄ := by
  unfold katlang_kernel.exposure.crossing.Crossings.cross
  go path_runs low' as q _
  split
  · exact cross_loop _ 0#usize x (Nat.lt_succ_self _) h low low'
  · exact returns rfl (Moved.refl h)

private theorem rest_runs {α : Type} {Q : α → Prop} {w : walk.Pending α}
    (h : ∃ m c, Pile Q m c w) :
    walk.Pending.pop w ⦃ o z => (∃ m c, Pile Q m c z) ∧ ∀ y, o = some y → Q y ⦄ := by
  obtain ⟨m,c,pile⟩ := h
  have stack : SourceScheduledSettlement.Stack Q m w := ⟨pile.here ▸ pile.fits,pile.size,pile.all⟩
  obtain ⟨⟨o,z⟩,run,ok,each⟩ := finishes (SourceScheduledSettlement.pop_runs stack)
  exact returns run ⟨⟨m,_,rfl,ok.fits,ok.size,ok.all⟩,fun y hit => (each y hit).1⟩

private theorem structure_runs (h : View p g s f) (c : Calm g P e x)
    (low : id.val < p.bodies.val.length) (v : exposure.crossing.View) :
    exposure.crossing.Crossings.structure x g ⟨s,f,map⟩ id v ⦃ o => Placed p o ⦄ :=
  SourceScheduledReadings.structure_runs (map := map) h c.base low v

private theorem advance_runs (h : Mapped p g s f map) (c : Calm g P e x)
    (low : i.val < x.paths.val.length) (inside : id.val < p.bodies.val.length) :
    katlang_kernel.exposure.crossing.Crossings.advance x g ⟨s,f,map⟩ a i id ⦃ _ y =>
      Moved g P e x y ⦄ := by
  unfold katlang_kernel.exposure.crossing.Crossings.advance
  go path_runs low as q _
  obtain ⟨o,run,from'⟩ := finishes (c.base.begun_runs id q.view)
  rw [show exposure.crossing.Crossings.begun x id q.view = .ok o from run,bind_ok]
  refine via (fun y => Moved g P e x y) ?_ fun y one => ?_
  · cases o with
    | none => exact returns rfl (Moved.refl c)
    | some j => exact cross_runs c low (from' j rfl)
  have low : i.val < y.paths.val.length := one.size ▸ low
  go structure_runs h.toView one.calm inside q.view as z found
  go edit_runs low as ⟨r,back⟩ ⟨read,eq⟩
  simp only [uncurry_apply_pair]
  have old := one.calm.base.paths r (List.mem_of_getElem? read)
  go rest_runs old.steps as ⟨o,w⟩ ⟨steps,each⟩
  simp only [uncurry_apply_pair]
  have popped : Laid g {r with steps := w} := ⟨steps,old.here,old.checks⟩
  have two := one.trans (moved_edit one.calm i popped)
  have low2 : i.val < (RustM3.write y.paths i {r with steps := w}).val.length := by
    rw [RustM3.write_val,List.length_set]
    exact low
  -- The path ends, with an answer or without one.
  have ends : ∀ v : Option graph.Instance, Placed p v → (do
      let (p3,back1) ← exposure.crossing.Crossings.edit
        {y with paths := RustM3.write y.paths i {r with steps := w}} i
      .ok (false,back1 {p3 with «at» := v, finished := true}) :
        Result (Bool × exposure.crossing.Crossings)) ⦃ _ z => Moved g P e x z ⦄ := by
    intro v ok
    go edit_runs (x := {y with paths := RustM3.write y.paths i {r with steps := w}}) low2
      as ⟨r1,back1⟩ ⟨read1,eq1⟩
    simp only [uncurry_apply_pair]
    have old := two.calm.base.paths r1 (List.mem_of_getElem? read1)
    rw [eq1]
    exact returns rfl (two.trans (moved_edit two.calm i
      ⟨old.steps,fun j hit => h.count ▸ ok j hit,old.checks⟩))
  cases o with
  | none =>
    dsimp only
    rw [eq]
    exact ends z found
  | some step =>
    dsimp only
    cases z with
    | none =>
      dsimp only
      rw [eq]
      exact ends none (placed_none p)
    | some owner =>
      dsimp only
      rw [eq]
      obtain ⟨o,run,ok⟩ := finishes
        (SourceScheduledReadings.select_runs h two.calm.base low2 owner (each step rfl))
      rw [show exposure.crossing.Crossings.select
        {y with paths := RustM3.write y.paths i {r with steps := w}} g ⟨s,f,map⟩ i owner step =
          .ok o from run,bind_ok]
      cases o with
      | none =>
        dsimp only
        exact ends none (placed_none p)
      | some z =>
        dsimp only
        have picked := ok z rfl
        go record_runs two.calm low2 picked as u next
        have three := two.trans next
        go h.property (h.members ▸ picked.1) as v ⟨body,_⟩
        have low3 : i.val < u.paths.val.length := next.size.symm ▸ low2
        go edit_runs low3 as ⟨r1,back1⟩ ⟨read1,eq1⟩
        simp only [uncurry_apply_pair]
        have old := three.calm.base.paths r1 (List.mem_of_getElem? read1)
        rw [eq1]
        refine returns rfl (three.trans (moved_edit three.calm i
          ⟨old.steps,fun j hit => ?_,old.checks⟩))
        cases hit
        exact h.count ▸ body

/-- A path for a call that has paid for it. -/
private theorem Calm.grow (h : Calm g P (e+1) x) {w : alloc.vec.Vec Path} (ok : Laid g q)
    (all : w.val = x.paths.val ++ [q]) : Calm g P e {x with paths := w} ∧
      Onward x {x with paths := w} ∧ w.val.length = x.paths.val.length + 1 := by
  obtain ⟨base,on,size⟩ := SourceScheduledReadings.Calm.grow (e := left x.clock + e) h.base ok all
  exact ⟨⟨base,h.owners⟩,⟨rfl,rfl,on.longer,le_rfl⟩,size⟩

private theorem begun_exact (h : Calm g P e x) (id : graph.Instance) (v : exposure.crossing.View) :
    exposure.crossing.Crossings.begun x id v ⦃ o => (∀ i, o = some i → i.val < x.paths.val.length) ∧
      (o = none → ∀ t, exposure.crossing.tag v = .ok t → ¬ ∃ y, Entry x.known id t y) ⦄ :=
  SourceScheduledReadings.begun_exact h.base id v

/-- A path for a receiver that has none yet. -/
private theorem Calm.enter_runs (h : Calm g P e x) {w : alloc.vec.Vec Path} (ok : Laid g q)
    (all : w.val = x.paths.val ++ [q]) (few : g.bodies.val.length * 3 < Usize.max)
    (low : id.val < g.bodies.val.length) {t j : Usize} (tag : t.val < 3)
    (new : ¬ ∃ y, Entry x.known id t y) (last : j.val = x.paths.val.length) :
    scope.Index.insert x.known id t j ⦃ _ u =>
      Calm g P e {x with paths := w, known := u} ∧
        Onward x {x with paths := w, known := u} ∧
        owed u (fun _ _ => 1) g.bodies.val.length 3 + 1 =
          owed x.known (fun _ _ => 1) g.bodies.val.length 3 ∧
        w.val.length = x.paths.val.length + 1 ⦄ := by
  obtain ⟨⟨b,u⟩,run,base,on,less,size⟩ := finishes
    (h.base.enter_runs ok all few low tag new last)
  exact returns run ⟨⟨base,h.owners⟩,⟨rfl,rfl,on.longer,le_rfl⟩,less,size⟩

/-- A free pair of the grid leaves room for one path. -/
private theorem Calm.spare (h : Calm g P e x) (few : g.bodies.val.length * 3 < Usize.max)
    (low : id.val < g.bodies.val.length) {t : Usize} (tag : t.val < 3)
    (new : ¬ ∃ y, Entry x.known id t y) : x.paths.val.length < P := by
  have known := h.base.known
  have room := h.base.room
  dsimp only at known room
  obtain ⟨⟨fresh,u⟩,run,_,_,more⟩ := finishes (known.insert_runs 0#usize low tag few)
  obtain ⟨b,z,same,_,test,_⟩ :=
    Ownership.insert known.aligned id t 0#usize (known.size.trans_lt few)
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans same))
  have less := (more (test.mpr new)).2 fun _ _ => 1
  omega

private theorem run_loop (h : Mapped p g s f map) (ends : Ending g)
    (few : g.bodies.val.length * 3 < Usize.max) (cap : P ≤ Usize.max) (wide : M ≤ Usize.max) :
    ∀ N (w : walk.Pending Usize) (x : exposure.crossing.Crossings) c, left x.clock < N →
      Calm g P e x → Pile (fun i : Usize => i.val < x.paths.val.length) M c w →
      c + owed x.known (fun _ _ => 1) g.bodies.val.length 3 ≤ M →
        katlang_kernel.exposure.crossing.Crossings.run_loop w x g s f map a ⦃ y =>
          Calm g P e y ∧ Onward x y ⦄ := by
  intro N
  induction N with
  | zero => intro w x c bad; omega
  | succ N ih =>
    intro w x c fuel calm pile room
    rw [katlang_kernel.exposure.crossing.Crossings.run_loop.eq_def]
    go pile.pop_runs as ⟨o,w1⟩ ⟨_,each⟩
    simp only [uncurry_apply_pair]
    cases o with
    | none => exact returns rfl ⟨calm,.refl x⟩
    | some i =>
      obtain ⟨low,d,same,rest⟩ := each i rfl
      dsimp only
      go spend_runs x.clock as ⟨b,m⟩ ⟨_,le,less,_⟩
      simp only [uncurry_apply_pair]
      have calm1 := calm.clock le
      have step1 : Onward x {x with clock := m} := ticked le
      split
      case isFalse => exact returns rfl ⟨calm1,step1⟩
      next paid =>
      have less := less paid
      -- Every way on leaves no more work than it found.
      have next : ∀ (y : exposure.crossing.Crossings) (v : walk.Pending Usize) c', Calm g P e y →
          Onward x y → left y.clock ≤ left m →
          Pile (fun i : Usize => i.val < y.paths.val.length) M c' v →
          c' + owed y.known (fun _ _ => 1) g.bodies.val.length 3 ≤ M →
          katlang_kernel.exposure.crossing.Crossings.run_loop v y g s f map a ⦃ y =>
            Calm g P e y ∧ Onward x y ⦄ := by
        intro y v c' ok on low' pile' room'
        obtain ⟨z,run,ok',on'⟩ := finishes (ih v y c' (by omega) ok pile' room')
        exact returns run ⟨ok',on.trans on'⟩
      -- One step along the path, which waits again unless it has ended.
      have forward : ∀ id : graph.Instance, id.val < p.bodies.val.length → (do
          let (b,y) ← katlang_kernel.exposure.crossing.Crossings.advance {x with clock := m} g ⟨s,f,map⟩ a
            i id
          if b then do
            let v ← walk.Pending.push w1 i
            katlang_kernel.exposure.crossing.Crossings.run_loop v y g s f map a
          else katlang_kernel.exposure.crossing.Crossings.run_loop w1 y g s f map a) ⦃ y =>
            Calm g P e y ∧ Onward x y ⦄ := by
        intro id inside
        obtain ⟨⟨b,y⟩,run,⟨ok,on,size,same'⟩⟩ := finishes
          (advance_runs (a := a) (x := {x with clock := m}) h calm1 low inside)
        rw [run,bind_ok,uncurry_apply_pair]
        have pile' := rest.map (Q := fun i : Usize => i.val < y.paths.val.length)
          fun j low => by rw [size]; exact low
        split
        · go pile'.push_runs (y := i) (by rw [size]; exact low) (by omega) wide as v more
          exact next y v (d+1) ok (step1.trans on) on.left more (by rw [same']; dsimp only; omega)
        · exact next y w1 d ok (step1.trans on) on.left pile' (by rw [same']; dsimp only; omega)
      go path_runs (x := {x with clock := m}) low as q read
      have old := calm.base.paths q (List.mem_of_getElem? read)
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
private theorem run_runs (h : Mapped p g s f map) (ends : Ending g)
    (few : g.bodies.val.length * 3 < Usize.max) (cap : P ≤ Usize.max) (calm : Calm g P e x)
    (low : i.val < x.paths.val.length) :
    katlang_kernel.exposure.crossing.Crossings.run x g ⟨s,f,map⟩ a i ⦃ y =>
      Calm g P e y ∧ Onward x y ⦄ := by
  have full := calm.base.known.full
  dsimp only at full
  unfold katlang_kernel.exposure.crossing.Crossings.run
  go pile_new (fun i : Usize => i.val < x.paths.val.length) (1 + g.bodies.val.length * 3) as w none
  go none.push_runs (y := i) low (by omega) (by omega) as w one
  exact run_loop h ends few cap (by omega) _ w x (0+1) (Nat.lt_succ_self _) calm one (by omega)

/-- A new path with everything behind it, with or without records. -/
theorem follow_runs (h : Mapped p g s f map) (ends : Ending g)
    (few : g.bodies.val.length * 3 < Usize.max) (cap : P ≤ Usize.max) (calm : Calm g P (e+1) x)
    (fin : Finite g n) (v : exposure.crossing.View) (open_ : Bool) :
    katlang_kernel.exposure.crossing.Crossings.follow x g ⟨s,f,map⟩ a n v open_ ⦃ j y =>
      j.val < y.paths.val.length ∧ Calm g P e y ∧ Onward x y ⦄ := by
  have room := calm.base.room
  dsimp only at room
  unfold katlang_kernel.exposure.crossing.Crossings.follow
  go begin_runs (x := x) h fin (by omega) v open_ as ⟨j,y⟩ ⟨q,w,laid,last,same,all⟩
  subst same
  simp only [uncurry_apply_pair]
  obtain ⟨ok,on,size⟩ := calm.grow laid all
  have low : j.val < w.val.length := by omega
  go run_runs (x := {x with paths := w}) h ends few cap ok low as z ⟨ok',on'⟩
  exact returns rfl ⟨low.trans_le on'.longer,ok',on.trans on'⟩

/-- Where a body leads, once its own receiver has been followed. -/
theorem place_runs (h : Mapped p g s f map) (ends : Ending g)
    (few : g.bodies.val.length * 3 < Usize.max) (cap : P ≤ Usize.max) (calm : Calm g P e x)
    (inside : id.val < p.bodies.val.length) (v : exposure.crossing.View) :
    katlang_kernel.exposure.crossing.Crossings.place x g ⟨s,f,map⟩ a id v ⦃ o y =>
      Placed p o ∧ Calm g P e y ∧ Onward x y ⦄ := by
  have low : id.val < g.bodies.val.length := h.count.symm ▸ inside
  unfold katlang_kernel.exposure.crossing.Crossings.place
  go referred_runs h.toView ends inside as o fin
  refine via (fun q : exposure.crossing.Crossings × graph.Instance =>
    q.2 = id ∧ Calm g P e q.1 ∧ Onward x q.1) ?_ fun ⟨y,j⟩ ⟨same,ok,on⟩ => ?_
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
        go run_runs (i := j) (x := {x with paths := w, known := u}) h ends few cap ok
          (by dsimp only; omega) as z ⟨ok',on'⟩
        exact returns rfl ⟨rfl,ok',on.trans on'⟩
  · dsimp only at same ok on
    subst same
    simp only [uncurry_apply_pair]
    go structure_runs h.toView ok inside v as o placed
    exact returns rfl ⟨placed,ok,on⟩

end RustM4.Configured.SourceCollecting
