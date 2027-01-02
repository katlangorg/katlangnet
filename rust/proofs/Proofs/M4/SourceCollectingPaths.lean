import Proofs.M4.SourceCollectingGrow
import Proofs.M4.SourceScheduledChecksChildren

/-! Names, crossings and trails of the metered collection. Every edge pays
for itself, and the reads of the clock bound each walk. -/

namespace RustM4.Configured.SourceCollecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {paths : Access.Site} {F T : Access.Flow} {N j d : Nat}

/-- The three slots of a body are stored. -/
theorem Grows.place_runs (v : Grows g s paths N F j d) {i : graph.Instance}
    (low : i.val < g.bodies.val.length) :
    exposure.Flow.place F i ⦃ w => w.consult.val < F.sets.val.length ∧
      w.crossed.val < F.sets.val.length ∧ w.opened.val < F.sets.val.length ⦄ := by
  have read := List.getElem?_eq_getElem (v.places ▸ low : i.val < F.places.val.length)
  exact returns (x := F.places.val[i.val]'(v.places ▸ low))
    (by simp [exposure.Flow.place,fetch,read]) (v.located _ (List.mem_of_getElem? read))

/-- The graph holds every body of the program. -/
theorem body_low (h : Mapped p g s f map) {i : graph.Instance} (low : i.val < p.bodies.val.length) :
    i.val < g.bodies.val.length := h.count ▸ low

/-- The first slot of a body is its own. -/
theorem Grows.own (v : Grows g s paths N F j d) (h : Mapped p g s f map) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) : i.val < F.sets.val.length :=
  (body_low h low).trans_le v.slots

/-- A member that is read gets one more reader. -/
theorem member_read (h : Mapped p g s f map) (v : Grows g s paths N F j d) {m : graph.Member}
    (low : m.val < p.members.val.length) {r : exposure.Slot} (inside : r.val < F.sets.val.length) :
    katlang_kernel.exposure.Flow.read F g m r ⦃ t => After g s paths N F j d t ⦄ := by
  unfold katlang_kernel.exposure.Flow.read
  go h.property low as q ⟨body,_⟩
  exact v.edge_runs (v.own h body) inside

/-- A transparent reference adds one edge. -/
theorem crossing_runs (h : Mapped p g s f map) (v : Grows g s paths N F j d) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) {r : exposure.Slot} (inside : r.val < F.sets.val.length)
    (mode : exposure.paths.Trail) :
    katlang_kernel.exposure.paths.Flow.crossing F g i r mode ⦃ t => After g s paths N F j d t ⦄ := by
  unfold katlang_kernel.exposure.paths.Flow.crossing
  go h.body low as a _
  refine via (fun _ => True) (by quick) fun b _ => ?_
  split
  · go v.place_runs (body_low h low) as w ⟨_,one,two⟩
    refine via (fun _ => True) (by quick) fun e _ => ?_
    refine via (fun x : exposure.Slot => x.val < F.sets.val.length)
      (by split; exacts [returns rfl one,returns rfl two]) fun x at_ => ?_
    exact v.edge_runs at_ inside
  · exact returns rfl v.still

/-- An opened name charges the levels up to the one that opens it. -/
private theorem levels_runs (h : Mapped p g s f map) {k : Nat} {o : Option graph.Instance}
    (up : Climb s k o) : ∀ {F : Access.Flow}, Grows g s paths N F j d →
      ∀ {r : exposure.Slot}, r.val < F.sets.val.length → ∀ (i : graph.Instance) {m : graph.Member},
        m.val < p.members.val.length →
          katlang_kernel.exposure.paths.Flow.opened_name_loop o F g s r i m
            ⦃ t => After g s paths N F j d t ⦄ := by
  induction up with
  | top =>
    intro F v r inside i m low
    rw [katlang_kernel.exposure.paths.Flow.opened_name_loop.eq_def]
    exact member_read h v low inside
  | @up k x l read rest ih =>
    intro F v r inside i m low
    have body : x.val < p.bodies.val.length :=
      h.ground.levels ▸ (List.getElem?_eq_some_iff.mp read).choose
    rw [katlang_kernel.exposure.paths.Flow.opened_name_loop.eq_def]
    dsimp only
    obtain ⟨⟨paid,u⟩,run,next,more⟩ := finishes v.read_runs
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    cases paid with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      exact returns rfl next
    | true =>
    simp only [↓reduceIte]
    go h.body body as a ⟨_,bounds⟩
    go bundle_runs bounds.1 as xs _
    simp only [core.slice.Slice.is_empty,bind_ok]
    refine via (fun t => After g s paths N F j d t) ?_ fun t ok => ?_
    · split
      · exact returns rfl next
      · go next.flow.place_runs (body_low h body) as w ⟨one,_⟩
        obtain ⟨t,last,ok⟩ := finishes (next.flow.edge_runs (i := w.consult) one inside)
        exact returns last (next.then ok)
    · have still := inside.trans_le ok.size
      split
      · obtain ⟨z,last,good⟩ := finishes (member_read h ok.flow low still)
        exact returns last (ok.then good)
      · rw [(SourceScheduledTables.level_iff (s := s) (i := x) l).mpr read,bind_ok]
        obtain ⟨z,last,good⟩ := finishes (ih ok.flow still i low)
        exact returns last (ok.then good)

/-- An opened name reads the opens on its way up, and its member. -/
theorem name_runs (h : Mapped p g s f map) (v : Grows g s paths N F j d) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) {r : exposure.Slot} (inside : r.val < F.sets.val.length)
    {x : «structure».Resolution} (ok : Selected p x) :
    katlang_kernel.exposure.paths.Flow.opened_name F g s i r x ⦃ t => After g s paths N F j d t ⦄ := by
  unfold katlang_kernel.exposure.paths.Flow.opened_name
  cases x
  case Opened y m => exact levels_runs h (h.ground.climb i low) v inside y ok
  all_goals exact returns rfl v.still

/-- A parameter charges the levels up to its binder. -/
theorem parameter_runs (h : Mapped p g s f map) {k : Nat} {o : Option graph.Instance}
    (up : Climb s k o) : ∀ {F : Access.Flow}, Grows g s paths N F j 0 →
      ∀ {r : exposure.Slot}, r.val < F.sets.val.length → ∀ m : graph.Name,
        exposure.collect.Flow.parameter_loop o F g s r m ⦃ t => After g s paths N F j 0 t ⦄ := by
  induction up with
  | top =>
    intro F v r inside m
    rw [exposure.collect.Flow.parameter_loop.eq_def]
    exact returns rfl v.still
  | @up k x l read rest ih =>
    intro F v r inside m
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
      exact returns rfl next
    | true =>
    obtain ⟨_,step⟩ := more rfl
    simp only [↓reduceIte]
    go h.completed_runs body m as q _
    split
    · obtain ⟨t,last,ok⟩ := finishes ((step.flow.weaken le_rfl
        (by decide : 0 + 1 ≤ max 0 4096)).include_runs inside _)
      exact returns last (next.then ok)
    · rw [(SourceScheduledTables.level_iff (s := s) (i := x) l).mpr read,bind_ok]
      obtain ⟨t,last,ok⟩ := finishes (ih next.flow inside m)
      exact returns last (next.then ok)

private theorem step_runs (h : Mapped p g s f map) {x : graph.Node}
    (low : x.val < g.nodes.val.length) (mode : exposure.paths.Trail) :
    exposure.paths.step g s f map x mode ⦃ o => ∀ m, o = some m →
      m.val < p.members.val.length ⦄ := by
  unfold exposure.paths.step
  refine via (fun _ => True) (by quick) fun b _ => ?_
  split
  · unfold exposure.paths.open_step
    go stored_runs low as e read
    cases eq : e.term
    case Dot =>
      dsimp only
      go h.source_runs (h.dot_low read eq).1 as o found
      cases o with
      | none => exact returns rfl (by simp)
      | some raw =>
        dsimp only
        go reference_low h.held (found raw rfl).1 as r _
        cases r.open
        case Provider i => exact h.named_runs i _
        all_goals exact returns rfl (by simp)
    all_goals exact returns rfl (by simp)
  · go h.at_runs low as q read
    cases eq : q.route
    case Declared m =>
      exact returns rfl (by
        rintro x ⟨⟩
        exact h.routes q (List.mem_of_getElem? read) _ eq)
    all_goals exact returns rfl (by simp)

private theorem repeated_runs (h : Mapped p g s f map) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) {x : graph.Node} (at_ : x.val < g.nodes.val.length) :
    exposure.paths.repeated_terminal g s f map i x ⦃ _ => True ⦄ := by
  unfold exposure.paths.repeated_terminal
  go level_runs h.ground low as l ⟨read,_⟩
  have seat := h.seats l (List.mem_of_getElem? read)
  unfold SourceScheduledChecks.Seated at seat
  cases eq : l.ingress with
  | none => quick
  | some y =>
    rw [eq] at seat
    cases y
    case Member m =>
      dsimp only at seat ⊢
      go h.recovered_runs seat as r _
      split
      · go stored_runs at_ as e _
        refine via (fun _ => True) (by quick) fun b _ => ?_
        split
        · go h.selection_runs at_ as r _
          quick
        · quick
      · quick
    all_goals quick

private theorem trail_loop (h : Mapped p g s f map) {i : graph.Instance}
    (site : i.val < p.bodies.val.length) (mode : exposure.paths.Trail) (k : Nat) :
    ∀ {F : Access.Flow}, Grows g s paths N F j d → unread F.clock < k →
      ∀ {r : exposure.Slot}, r.val < F.sets.val.length →
        ∀ {x : graph.Node} (cross : Bool), x.val < g.nodes.val.length →
          katlang_kernel.exposure.paths.Flow.trail_loop1 F g s f map i r mode x cross
            ⦃ t => After g s paths N F j d t ⦄ := by
  induction k with
  | zero => exact fun _ bound => absurd bound (Nat.not_lt_zero _)
  | succ k ih =>
    intro F v bound r inside x cross low
    rw [katlang_kernel.exposure.paths.Flow.trail_loop1.eq_def]
    go stored_runs low as e read
    cases eq : e.term
    case Read a =>
      dsimp only
      go h.selection_runs low as q ok
      refine via (fun _ => True) (by quick) fun b _ => ?_
      refine via (fun t => After g s paths N F j d t) ?_ fun t good => ?_
      · split
        · exact name_runs h v site inside ok
        · exact returns rfl v.still
      · go member_of q ok as o found
        cases o with
        | none => exact returns rfl good
        | some m =>
          dsimp only
          split
          · go h.property (found m rfl) as q ⟨body,_⟩
            obtain ⟨z,last,more⟩ := finishes (crossing_runs h good.flow body
              (inside.trans_le good.size) mode)
            exact returns last (good.then more)
          · exact returns rfl good
    case Block b =>
      dsimp only
      exact crossing_runs h v (h.block_low read eq) inside mode
    case Dot m a y o b =>
      dsimp only
      obtain ⟨⟨paid,u⟩,run,next,more⟩ := finishes v.read_runs
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      cases paid with
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte]
        exact returns rfl next
      | true =>
      obtain ⟨less,_⟩ := more rfl
      have down := (h.dot_low read eq).1
      simp only [↓reduceIte]
      go step_runs h low mode as o found
      have onto {t : Access.Flow} (good : After g s paths N {F with clock := u} j d t) :
          katlang_kernel.exposure.paths.Flow.trail_loop1 t g s f map i r mode m true
            ⦃ t => After g s paths N F j d t ⦄ := by
        have seen := good.seen
        obtain ⟨z,last,rest⟩ := finishes (ih good.flow (by dsimp only at seen; omega)
          (inside.trans_le good.size) true down)
        exact returns last ((next.then good).then rest)
      cases o with
      | none => exact onto next.flow.still
      | some q =>
        dsimp only
        go member_read h next.flow (found q rfl) (r := r) inside as t good
        split
        · go h.property (found q rfl) as w ⟨body,_⟩
          go crossing_runs h good.flow body (inside.trans_le good.size) mode as z extra
          exact onto (good.then extra)
        · exact onto good
    all_goals exact returns rfl v.still

private theorem loops_same :
    @katlang_kernel.exposure.paths.Flow.trail_loop0 = @katlang_kernel.exposure.paths.Flow.trail_loop1 := by
  delta katlang_kernel.exposure.paths.Flow.trail_loop0 katlang_kernel.exposure.paths.Flow.trail_loop1
  rfl

/-- A path reads each member that it names. -/
theorem trail_runs (h : Mapped p g s f map) (v : Grows g s paths N F j d) {i : graph.Instance}
    (site : i.val < p.bodies.val.length) {r : exposure.Slot} (inside : r.val < F.sets.val.length)
    {x : graph.Node} (low : x.val < g.nodes.val.length) (mode : exposure.paths.Trail) :
    katlang_kernel.exposure.paths.Flow.trail F g s f map i r x mode
      ⦃ t => After g s paths N F j d t ⦄ := by
  have walk (cross : Bool) := trail_loop h site mode _ v (Nat.lt_succ_self _) inside cross low
  unfold katlang_kernel.exposure.paths.Flow.trail
  rw [loops_same]
  refine via (fun _ => True) (by quick) fun b _ => ?_
  split
  · go repeated_runs h site low as q _
    split
    · exact v.edge_runs (i := i) (v.own h site) inside
    · refine via (fun _ => True) (by quick) fun b _ => ?_
      exact walk _
  · refine via (fun _ => True) (by quick) fun b _ => ?_
    exact walk _

/-- What reads a transparent reference by name or by its opens. -/
theorem reference_runs (h : Mapped p g s f map) (v : Grows g s paths N F j d) {i : graph.Instance}
    (site : i.val < p.bodies.val.length) {x : graph.Node} (low : x.val < g.nodes.val.length) :
    katlang_kernel.exposure.paths.Flow.reference F g s f map i x
      ⦃ t => After g s paths N F j d t ⦄ := by
  unfold katlang_kernel.exposure.paths.Flow.reference
  go v.place_runs (body_low h site) as w ⟨_,one,two⟩
  go trail_runs h v site (r := w.crossed) one low .Through as t good
  obtain ⟨z,last,more⟩ := finishes (trail_runs h good.flow site (r := w.opened)
    (two.trans_le good.size) low .Reference)
  exact returns last (good.then more)

end RustM4.Configured.SourceCollecting
