import Proofs.M4.SourceScheduledChecksQuery
import Proofs.M4.SourceScheduledChecksGrow

/-! Names, crossings and trails of the collection. The clock pays for each
level and for each step of a path. What is pushed after the last paid step
is counted. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {paths : Access.Site} {F T : Access.Flow} {c n : Nat}

theorem Grows.include_runs (h : Grows g s paths c F n) (room : n + 1 < Usize.max)
    {i : exposure.Slot} (low : i.val < F.sets.val.length) (x : exposure.Need) :
    exposure.settle.Flow.include F i x ⦃ t => After g s paths c F (n+1) t ⦄ := by
  obtain ⟨k,small,fits⟩ := h.low
  have here := small.accepted
  obtain ⟨t,run,good,same,more⟩ := finishes (h.toFlowing.include_runs (by omega) low x)
  have less := same.spent
  have fewer := same.seen
  refine returns run ⟨{good with
    shared := by rw [same.bundles]; exact h.shared
    known := by rw [same.bundles,same.size]; exact h.known
    joint := by rw [same.joined]; exact h.joint
    low := ⟨k+1,⟨by rw [same.size]; exact small.sets.trans (Nat.le_succ k),?_,
      by rw [same.slots]; exact small.slots.trans (Nat.le_succ k),
      by rw [same.bundles]; exact small.bundles.trans (Nat.le_succ k),
      by rw [same.joined]; exact small.joined.trans (Nat.le_succ k),by omega⟩,?_⟩
    cap := less.trans h.cap},same.size.ge,less,fewer⟩
  · intro q hit
    obtain ⟨r,old,eq⟩ := same.readers q hit
    rw [eq]
    exact (small.readers r old).trans (Nat.le_succ k)
  · unfold due at *
    omega

theorem Mapped.member_read (h : Mapped p g s f map) (v : Grows g s paths c F n)
    (room : n < Usize.max) {m : graph.Member} (low : m.val < p.members.val.length)
    {j : exposure.Slot} (inside : j.val < F.sets.val.length) :
    exposure.Flow.read F g m j ⦃ t => After g s paths c F (n+1) t ⦄ := by
  unfold exposure.Flow.read
  go h.property low as q ⟨body,_⟩
  obtain ⟨t,run,ok,_⟩ := finishes (v.edge_runs room
    ((h.count ▸ body : q.body.val < g.bodies.val.length).trans_le v.slots) inside)
  exact returns run ok

theorem Mapped.place_runs (h : Mapped p g s f map) (v : Grows g s paths c F n) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) :
    exposure.Flow.place F i ⦃ w => w.consult.val < F.sets.val.length ∧
      w.crossed.val < F.sets.val.length ∧ w.opened.val < F.sets.val.length ⦄ := by
  have read := List.getElem?_eq_getElem
    (by rw [v.places,h.count]; exact low : i.val < F.places.val.length)
  exact returns (x := F.places.val[i.val]'(by rw [v.places,h.count]; exact low))
    (by simp [exposure.Flow.place,fetch,read]) (v.located _ (List.mem_of_getElem? read))

/-- A transparent reference adds one edge. -/
theorem Mapped.crossing_runs (h : Mapped p g s f map) (v : Grows g s paths c F n)
    (room : n < Usize.max) {i : graph.Instance} (low : i.val < p.bodies.val.length)
    {j : exposure.Slot} (inside : j.val < F.sets.val.length) (mode : exposure.paths.Trail) :
    exposure.paths.Flow.crossing F g i j mode ⦃ t => After g s paths c F (n+1) t ⦄ := by
  unfold exposure.paths.Flow.crossing
  go h.body low as a _
  refine via (fun _ => True) (by quick) fun b _ => ?_
  split
  · go h.place_runs v low as w ⟨_,one,two⟩
    refine via (fun _ => True) (by quick) fun d _ => ?_
    refine via (fun x : exposure.Slot => x.val < F.sets.val.length)
      (by split; exacts [returns rfl one,returns rfl two]) fun x at_ => ?_
    obtain ⟨t,run,ok,_⟩ := finishes (v.edge_runs room at_ inside)
    exact returns run ok
  · exact returns rfl (v.weaken (Nat.le_succ n)).still

/-- An opened name charges the levels up to the one that opens it. -/
theorem Mapped.levels_runs (h : Mapped p g s f map) {k : Nat} {o : Option graph.Instance}
    (up : Climb s k o) : ∀ {F : Access.Flow} {n : Nat}, Grows g s paths c F n → n + 1 < Usize.max →
      ∀ {j : exposure.Slot}, j.val < F.sets.val.length → ∀ (i : graph.Instance) {m : graph.Member},
        m.val < p.members.val.length →
          exposure.paths.Flow.opened_name_loop o F g s j i m ⦃ t => After g s paths c F (n+1) t ⦄ := by
  induction up with
  | top =>
    intro F n v room j inside i m low
    rw [exposure.paths.Flow.opened_name_loop.eq_def]
    exact h.member_read v (by omega) low inside
  | @up k x l read rest ih =>
    intro F n v room j inside i m low
    have body : x.val < p.bodies.val.length :=
      h.ground.levels ▸ (List.getElem?_eq_some_iff.mp read).choose
    rw [exposure.paths.Flow.opened_name_loop.eq_def]
    dsimp only
    obtain ⟨⟨paid,u⟩,run,next,more⟩ := finishes v.read_runs
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    cases paid with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      exact returns rfl (next.weaken (Nat.le_succ n))
    | true =>
    obtain ⟨_,_,b,free,step⟩ := more rfl
    simp only [↓reduceIte]
    go h.body body as a ⟨_,bounds⟩
    go bundle_runs bounds.1 as r _
    simp only [core.slice.Slice.is_empty,bind_ok]
    refine via (fun t => After g s paths c F (b+1) t) ?_ fun t ok => ?_
    · split
      · exact returns rfl (step.weaken (Nat.le_succ b))
      · go h.place_runs step.flow body as w ⟨one,_⟩
        obtain ⟨t,last,ok,_⟩ := finishes (step.flow.edge_runs (by omega) (i := w.consult) one inside)
        exact returns last (step.then ok)
    · have still := inside.trans_le ok.size
      split
      · obtain ⟨z,last,good⟩ := finishes (h.member_read ok.flow (by omega) low still)
        exact returns last ((ok.then good).weaken (by omega))
      · rw [(SourceScheduledTables.level_iff (s := s) (i := x) l).mpr read,bind_ok]
        obtain ⟨z,last,good⟩ := finishes (ih ok.flow (by omega) still i low)
        exact returns last ((ok.then good).weaken (by omega))

theorem Mapped.name_runs (h : Mapped p g s f map) (v : Grows g s paths c F n)
    (room : n + 1 < Usize.max) {i : graph.Instance} (low : i.val < p.bodies.val.length)
    {j : exposure.Slot} (inside : j.val < F.sets.val.length) {r : «structure».Resolution}
    (ok : Selected p r) :
    exposure.paths.Flow.opened_name F g s i j r ⦃ t => After g s paths c F (n+1) t ⦄ := by
  unfold exposure.paths.Flow.opened_name
  cases r
  case Opened x m => exact h.levels_runs (h.ground.climb i low) v room inside x ok
  all_goals exact returns rfl (v.weaken (Nat.le_succ n)).still

/-- A parameter charges the levels up to its binder. -/
theorem Mapped.parameter_runs (h : Mapped p g s f map) {k : Nat} {o : Option graph.Instance}
    (up : Climb s k o) : ∀ {F : Access.Flow} {n : Nat}, Grows g s paths c F n → n + 1 < Usize.max →
      ∀ {j : exposure.Slot}, j.val < F.sets.val.length → ∀ m : graph.Name,
        exposure.collect.Flow.parameter_loop o F g s j m ⦃ t => After g s paths c F (n+1) t ⦄ := by
  induction up with
  | top =>
    intro F n v room j inside m
    rw [exposure.collect.Flow.parameter_loop.eq_def]
    exact returns rfl (v.weaken (Nat.le_succ n)).still
  | @up k x l read rest ih =>
    intro F n v room j inside m
    have body : x.val < p.bodies.val.length :=
      h.ground.levels ▸ (List.getElem?_eq_some_iff.mp read).choose
    rw [exposure.collect.Flow.parameter_loop.eq_def]
    dsimp only
    obtain ⟨⟨paid,u⟩,run,next,more⟩ := finishes v.read_runs
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    cases paid with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      exact returns rfl (next.weaken (Nat.le_succ n))
    | true =>
    obtain ⟨_,_,b,free,step⟩ := more rfl
    simp only [↓reduceIte]
    go h.completed_runs body m as q _
    split
    · obtain ⟨t,last,ok⟩ := finishes (step.flow.include_runs (by omega) inside _)
      exact returns last ((step.then ok).weaken (by omega))
    · rw [(SourceScheduledTables.level_iff (s := s) (i := x) l).mpr read,bind_ok]
      obtain ⟨t,last,ok⟩ := finishes (ih step.flow (by omega) inside m)
      exact returns last ((step.then ok).weaken (by omega))

end RustM4.Configured.SourceScheduledChecks
