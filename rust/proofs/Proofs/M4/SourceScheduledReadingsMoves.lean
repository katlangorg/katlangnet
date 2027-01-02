import Proofs.M4.SourceScheduledReadingsPicks
import Proofs.M4.SourceReachedSettlementClose

/-! Every call that moves a path. The clock ends the loops. A path for a
receiver is started once for each view, which bounds the paths and the
work that waits. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks
open exposure.crossing (Crossings Path Selected)

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {a : exposure.Exposure} {x y : Crossings} {P e k M : Nat} {i : Usize} {id : graph.Instance}
  {n : graph.Node} {q : Path}

/-- Every requirement names a stored owner. -/
def Owners (g : graph.Graph) (a : exposure.Exposure) : Prop :=
  ∀ v ∈ a.members.val, ∀ r ∈ v.val, r.owner.val < g.bodies.val.length

/-- The receiver chain of every alias that is a reference ends. -/
def Ending (g : graph.Graph) : Prop :=
  ∀ b ∈ g.bodies.val, ∀ t w, b.kind = .Alias t true w → Finite g t

/-- Only the paths move, and no new one starts. -/
structure Moved (g : graph.Graph) (P e : Nat) (x y : Crossings) : Prop where
  calm : Calm g P e y
  on : Onward x y
  size : y.paths.val.length = x.paths.val.length
  known : y.known = x.known

theorem Moved.trans {z : Crossings} (h : Moved g P e x y) (k : Moved g P e y z) :
    Moved g P e x z :=
  ⟨k.calm,h.on.trans k.on,k.size.trans h.size,k.known.trans h.known⟩

theorem Moved.refl (h : Calm g P e x) : Moved g P e x x := ⟨h,.refl x,rfl,rfl⟩

private theorem moved_edit (h : Calm g P e x) (i : Usize) {r : Path} (ok : Laid g r) :
    Moved g P e x {x with paths := RustM3.write x.paths i r} :=
  ⟨h.edit i ok,edited i r,by simp [RustM3.write_val],rfl⟩

theorem Calm.low (h : Calm g P e x) (low : i.val < x.paths.val.length) : i.val < P := by
  have := h.room
  omega

private theorem record_loop {B : Nat} (few : P * B < Usize.max) (low : i.val < P) :
    ∀ (xs : List exposure.Requirement) it (t : scope.Index Unit) fresh, Rest it xs →
      (∀ r ∈ xs, r.owner.val < B) → Kept t P B →
        Crossings.record_loop it t i fresh ⦃ u _ => Kept u P B ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it t fresh rest _ ok
    rw [Crossings.record_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ok
  | cons r xs ih =>
    intro it t fresh rest inside ok
    obtain ⟨jt,get,later⟩ := more rest
    rw [Crossings.record_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go ok.insert_runs () low (inside r List.mem_cons_self) few as ⟨b,u⟩ ⟨next,_⟩
    simp only [uncurry_apply_pair]
    have inside := fun y hit => inside y (List.mem_cons_of_mem _ hit)
    split
    · exact ih jt u true later inside next
    · exact ih jt u fresh later inside next

/-- A paid call lowers the clock by its amount. -/
theorem spends_runs (m : budget.Meter) (i : Usize) : budget.Meter.spend m i ⦃ b u =>
    left u ≤ left m ∧ (b = true → left u + i.val ≤ left m) ⦄ := by
  obtain ⟨⟨b,u⟩,run,ok,paid,_⟩ := finishes (SourceReachedSettlement.Agreed.spend_runs m i)
  have work := ok.work
  refine returns run ⟨?_,fun yes => ?_⟩
  · simp only [left,ok.cap]
    omega
  · obtain ⟨_,eq,le⟩ := paid yes
    simp only [left,ok.cap]
    omega

theorem Calm.spend {z : exposure.crossing.Crossings} {j : Nat} (h : Calm g P e z) (le : j ≤ e) :
    Calm g P j z :=
  ⟨h.known,h.marks,by have := h.room; omega,h.paths,h.pieces,h.owners⟩

theorem record_runs (h : Calm g P e x) (own : x.limit.val = 0 ∨ Owners g a)
    (low : i.val < x.paths.val.length) {c : Selected} (ok : Chosen g c) :
    Crossings.record x a i c ⦃ y => Moved g P e x y ⦄ := by
  have still : Moved g P e x x := Moved.refl h
  unfold Crossings.record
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
  have own := own.resolve_left positive
  go get_runs _ _ as o same
  cases o with
  | none => exact returns rfl still
  | some v =>
    dsimp only
    rw [deref_val] at same
    go spends_runs x.clock (alloc.vec.Vec.len v) as ⟨paid,m⟩ ⟨le,_⟩
    simp only [uncurry_apply_pair]
    have charged : Moved g P e x {x with clock := m} := ⟨h.clock m,ticked le,rfl,rfl⟩
    split
    case isFalse => exact returns rfl charged
    go iter_runs v as it rest
    go record_loop few (h.low low) v.val it x.owners false rest
      (own v (List.mem_of_getElem? same.symm)) table as ⟨t,fresh⟩ next
    simp only [uncurry_apply_pair]
    have base : Calm g P e {x with clock := m, owners := t} :=
      ⟨h.known,h.marks,h.room,h.paths,h.pieces,.inr ⟨next,few⟩⟩
    have step : Moved g P e x {x with clock := m, owners := t} :=
      ⟨base,⟨rfl,rfl,le_rfl,le⟩,rfl,rfl⟩
    split
    · go edit_runs (x := {x with clock := m, owners := t}) low as ⟨r,back⟩ ⟨again,eq⟩
      simp only [uncurry_apply_pair]
      cases Option.some.inj (read.symm.trans again)
      have top : x.limit.val ≤ Usize.max := by scalar_tac
      obtain ⟨w,push,all⟩ := RustM2.push q.checks c (by omega)
      rw [push,bind_ok,eq]
      have old := h.paths q (List.mem_of_getElem? read)
      refine returns rfl (step.trans (moved_edit base i ⟨old.steps,old.here,fun z hit => ?_⟩))
      rw [show ({q with checks := w} : Path).checks.val = q.checks.val ++ [c] from all] at hit
      rcases List.mem_append.mp hit with hit | hit
      · exact old.checks z hit
      · cases List.mem_singleton.mp hit
        exact ok
    · exact returns rfl step

theorem check_runs (h : Calm g P e x) (low : i.val < x.paths.val.length) (k : Usize) :
    Crossings.check x i k ⦃ o => ∀ c, o = some c → Chosen g c ⦄ := by
  unfold Crossings.check
  go path_runs low as q read
  dsimp only
  go get_runs _ _ as o same
  cases o with
  | none => exact returns rfl (by simp)
  | some c =>
    refine returns rfl fun d eq => ?_
    cases eq
    rw [deref_val] at same
    exact (h.paths q (List.mem_of_getElem? read)).checks c (List.mem_of_getElem? same.symm)

private theorem cross_loop {i j : Usize} : ∀ N (k : Usize) (x : Crossings), left x.clock < N →
    Calm g P e x → (x.limit.val = 0 ∨ Owners g a) → i.val < x.paths.val.length →
      j.val < x.paths.val.length →
        Crossings.cross_loop k x a i j ⦃ y => Moved g P e x y ⦄ := by
  intro N
  induction N with
  | zero => intro k x bad; omega
  | succ N ih =>
    intro k x fuel h own low low'
    rw [Crossings.cross_loop.eq_def]
    go check_runs h low' k as o ok
    cases o with
    | none => exact returns rfl (Moved.refl h)
    | some c =>
      dsimp only
      go spend_runs x.clock as ⟨b,m⟩ ⟨_,le,less,_⟩
      simp only [uncurry_apply_pair]
      have one : Moved g P e x {x with clock := m} := ⟨h.clock m,ticked le,rfl,rfl⟩
      split
      · next paid =>
        go record_runs (h.clock m) own low (ok c rfl) as y next
        have both := one.trans next
        simp only [lift,bind_ok]
        have less := less paid
        have down : left y.clock ≤ left m := next.on.left
        obtain ⟨z,run,last⟩ := finishes (ih (core.num.Usize.saturating_add k 1#usize) y (by omega)
          both.calm (by rw [both.on.limit]; exact own) (both.size ▸ low) (both.size ▸ low'))
        exact returns run (both.trans last)
      · exact returns rfl one

theorem cross_runs {j : Usize} (h : Calm g P e x) (own : x.limit.val = 0 ∨ Owners g a)
    (low : i.val < x.paths.val.length) (low' : j.val < x.paths.val.length) :
    Crossings.cross x a i j ⦃ y => Moved g P e x y ⦄ := by
  unfold Crossings.cross
  go path_runs low' as q _
  split
  · exact cross_loop _ 0#usize x (Nat.lt_succ_self _) h own low low'
  · exact returns rfl (Moved.refl h)

private theorem rest_runs {α : Type} {Q : α → Prop} {w : walk.Pending α}
    (h : ∃ m c, Pile Q m c w) :
    walk.Pending.pop w ⦃ o z => (∃ m c, Pile Q m c z) ∧ ∀ y, o = some y → Q y ⦄ := by
  obtain ⟨m,c,pile⟩ := h
  have stack : SourceScheduledSettlement.Stack Q m w := ⟨pile.here ▸ pile.fits,pile.size,pile.all⟩
  obtain ⟨⟨o,z⟩,run,ok,each⟩ := finishes (SourceScheduledSettlement.pop_runs stack)
  exact returns run ⟨⟨m,_,rfl,ok.fits,ok.size,ok.all⟩,fun y hit => (each y hit).1⟩

theorem advance_runs (h : Mapped p g s f map) (c : Calm g P e x)
    (own : x.limit.val = 0 ∨ Owners g a) (low : i.val < x.paths.val.length)
    (inside : id.val < p.bodies.val.length) :
    Crossings.advance x g ⟨s,f,map⟩ a i id ⦃ _ y => Moved g P e x y ⦄ := by
  unfold Crossings.advance
  go path_runs low as q _
  go c.begun_runs id q.view as o from'
  refine via (fun y => Moved g P e x y) ?_ fun y one => ?_
  · cases o with
    | none => exact returns rfl (Moved.refl c)
    | some j => exact cross_runs c own low (from' j rfl)
  have low : i.val < y.paths.val.length := one.size ▸ low
  have own : y.limit.val = 0 ∨ Owners g a := one.on.limit ▸ own
  go structure_runs h.toView one.calm inside q.view as z found
  go edit_runs low as ⟨r,back⟩ ⟨read,eq⟩
  simp only [uncurry_apply_pair]
  have old := one.calm.paths r (List.mem_of_getElem? read)
  go rest_runs old.steps as ⟨o,w⟩ ⟨steps,each⟩
  simp only [uncurry_apply_pair]
  have popped : Laid g {r with steps := w} := ⟨steps,old.here,old.checks⟩
  have two := one.trans (moved_edit one.calm i popped)
  have low2 : i.val < (RustM3.write y.paths i {r with steps := w}).val.length := by
    rw [RustM3.write_val,List.length_set]
    exact low
  -- The path ends, with an answer or without one.
  have ends : ∀ v : Option graph.Instance, Placed p v → (do
      let (p3,back1) ← Crossings.edit {y with paths := RustM3.write y.paths i {r with steps := w}} i
      .ok (false,back1 {p3 with «at» := v, finished := true}) :
        Result (Bool × Crossings)) ⦃ _ z => Moved g P e x z ⦄ := by
    intro v ok
    go edit_runs (x := {y with paths := RustM3.write y.paths i {r with steps := w}}) low2
      as ⟨r1,back1⟩ ⟨read1,eq1⟩
    simp only [uncurry_apply_pair]
    have old := two.calm.paths r1 (List.mem_of_getElem? read1)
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
      go select_runs h two.calm low2 owner (each step rfl) as o ok
      cases o with
      | none =>
        dsimp only
        exact ends none (placed_none p)
      | some z =>
        dsimp only
        have picked := ok z rfl
        go record_runs two.calm own low2 picked as u next
        have three := two.trans next
        go h.property (h.members ▸ picked.1) as v ⟨body,_⟩
        have low3 : i.val < u.paths.val.length := next.size.symm ▸ low2
        go edit_runs low3 as ⟨r1,back1⟩ ⟨read1,eq1⟩
        simp only [uncurry_apply_pair]
        have old := three.calm.paths r1 (List.mem_of_getElem? read1)
        rw [eq1]
        refine returns rfl (three.trans (moved_edit three.calm i ⟨old.steps,fun j hit => ?_,old.checks⟩))
        cases hit
        exact h.count ▸ body

end RustM4.Configured.SourceScheduledReadings
