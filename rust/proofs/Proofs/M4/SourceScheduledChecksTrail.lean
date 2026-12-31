import Proofs.M4.SourceScheduledChecksGather

/-! The trails of the collection. Each step of a path is paid, and at most
two edges follow the last one. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {paths : Access.Site} {F T : Access.Flow} {c n : Nat}

theorem View.dot_low (v : View p g s f) {x : graph.Node} {e : graph.Expression}
    {m k a o b} (read : g.nodes.val[x.val]? = some e) (eq : e.term = .Dot m k a o b) :
    m.val < g.nodes.val.length ∧ b.val < g.nodes.val.length ∧
      ∀ r ∈ o, r.val < g.rows.val.length := by
  have term := v.terms e (List.mem_of_getElem? read)
  rw [eq] at term
  cases term with
  | ordinary t => exact ⟨t.1,t.2.2.1,t.2.2.2⟩

theorem View.block_low (v : View p g s f) {x : graph.Node} {e : graph.Expression}
    {i : graph.Instance} (read : g.nodes.val[x.val]? = some e) (eq : e.term = .Block i) :
    i.val < p.bodies.val.length := by
  have term := v.terms e (List.mem_of_getElem? read)
  rw [eq] at term
  cases term with
  | ordinary t => exact v.count ▸ t

private theorem Mapped.step_runs (h : Mapped p g s f map) {x : graph.Node}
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

private theorem Mapped.repeated_runs (h : Mapped p g s f map) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) {x : graph.Node} (at_ : x.val < g.nodes.val.length) :
    exposure.paths.repeated_terminal g s f map i x ⦃ _ => True ⦄ := by
  unfold exposure.paths.repeated_terminal
  go level_runs h.ground low as l ⟨read,_⟩
  have seat := h.seats l (List.mem_of_getElem? read)
  unfold Seated at seat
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

private theorem Mapped.trail_loop (h : Mapped p g s f map) {i : graph.Instance}
    (site : i.val < p.bodies.val.length) (mode : exposure.paths.Trail) (k : Nat) :
    ∀ {F : Access.Flow} {n : Nat}, Grows g s paths c F n → n + 2 < Usize.max →
      unread F.clock < k → ∀ {j : exposure.Slot}, j.val < F.sets.val.length →
        ∀ {x : graph.Node} (cross : Bool), x.val < g.nodes.val.length →
          exposure.paths.Flow.trail_loop1 F g s f map i j mode x cross
            ⦃ t => After g s paths c F (n+2) t ⦄ := by
  induction k with
  | zero => exact fun _ _ bound => absurd bound (Nat.not_lt_zero _)
  | succ k ih =>
    intro F n v room bound j inside x cross low
    have still := (v.weaken (Nat.le_add_right n 2)).still
    rw [exposure.paths.Flow.trail_loop1.eq_def]
    go stored_runs low as e read
    cases eq : e.term
    case Read a =>
      dsimp only
      go h.selection_runs low as r ok
      refine via (fun _ => True) (by quick) fun b _ => ?_
      refine via (fun t => After g s paths c F (n+1) t) ?_ fun t good => ?_
      · split
        · exact h.name_runs v (by omega) site inside ok
        · exact returns rfl (v.weaken (Nat.le_succ n)).still
      · go member_of r ok as o found
        cases o with
        | none => exact returns rfl (good.weaken (Nat.le_succ _))
        | some m =>
          dsimp only
          split
          · go h.property (found m rfl) as q ⟨body,_⟩
            obtain ⟨z,last,more⟩ := finishes (h.crossing_runs good.flow (by omega) body
              (inside.trans_le good.size) mode)
            exact returns last (good.then more)
          · exact returns rfl (good.weaken (Nat.le_succ _))
    case Block b =>
      dsimp only
      obtain ⟨z,last,more⟩ := finishes (h.crossing_runs v (by omega) (h.block_low read eq) inside mode)
      exact returns last (more.weaken (Nat.le_succ _))
    case Dot m a y o b =>
      dsimp only
      obtain ⟨⟨paid,u⟩,run,next,more⟩ := finishes v.read_runs
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      cases paid with
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte]
        exact returns rfl (next.weaken (Nat.le_add_right n 2))
      | true =>
      obtain ⟨_,less,q,free,step⟩ := more rfl
      have down := (h.dot_low read eq).1
      simp only [↓reduceIte]
      go h.step_runs low mode as o found
      have onto {t : Access.Flow} {l : Nat} (good : After g s paths c {F with clock := u} l t)
          (le : l ≤ n) : exposure.paths.Flow.trail_loop1 t g s f map i j mode m true
            ⦃ t => After g s paths c F (n+2) t ⦄ := by
        have seen := good.seen
        obtain ⟨z,last,rest⟩ := finishes (ih (good.flow.weaken le) room
          (by dsimp only at seen; omega) (inside.trans_le good.size) true down)
        exact returns last ((step.then good).then rest)
      cases o with
      | none => exact onto step.flow.still (by omega)
      | some r =>
        dsimp only
        go h.member_read step.flow (by omega) (found r rfl) (j := j) inside as t good
        split
        · go h.property (found r rfl) as w ⟨body,_⟩
          go h.crossing_runs good.flow (by omega) body (inside.trans_le good.size) mode as z extra
          exact onto (good.then extra) (by omega)
        · exact onto good (by omega)
    all_goals exact returns rfl still

private theorem loops_same : @exposure.paths.Flow.trail_loop0 = @exposure.paths.Flow.trail_loop1 := by
  delta exposure.paths.Flow.trail_loop0 exposure.paths.Flow.trail_loop1
  rfl

/-- A whole trail adds at most two unpaid edges. -/
theorem Mapped.trail_runs (h : Mapped p g s f map) (v : Grows g s paths c F n)
    (room : n + 2 < Usize.max) {i : graph.Instance} (site : i.val < p.bodies.val.length)
    {j : exposure.Slot} (inside : j.val < F.sets.val.length) {x : graph.Node}
    (low : x.val < g.nodes.val.length) (mode : exposure.paths.Trail) :
    exposure.paths.Flow.trail F g s f map i j x mode ⦃ t => After g s paths c F (n+2) t ⦄ := by
  have walk (cross : Bool) := h.trail_loop site mode _ v room (Nat.lt_succ_self _) inside cross low
  unfold exposure.paths.Flow.trail
  rw [loops_same]
  refine via (fun _ => True) (by quick) fun b _ => ?_
  split
  · go h.repeated_runs site low as r _
    split
    · obtain ⟨z,last,more,_⟩ := finishes (v.edge_runs (by omega) (i := i)
        ((h.count ▸ site : i.val < g.bodies.val.length).trans_le v.slots) inside)
      exact returns last (more.weaken (Nat.le_succ _))
    · refine via (fun _ => True) (by quick) fun b _ => ?_
      exact walk _
  · refine via (fun _ => True) (by quick) fun b _ => ?_
    exact walk _

/-- What reads a transparent reference by name or by its opens. -/
theorem Mapped.reference_runs (h : Mapped p g s f map) (v : Grows g s paths c F n)
    (room : n + 4 < Usize.max) {i : graph.Instance} (site : i.val < p.bodies.val.length)
    {x : graph.Node} (low : x.val < g.nodes.val.length) :
    exposure.paths.Flow.reference F g s f map i x ⦃ t => After g s paths c F (n+4) t ⦄ := by
  unfold exposure.paths.Flow.reference
  go h.place_runs v site as w ⟨_,one,two⟩
  go h.trail_runs v (by omega) site (j := w.crossed) one low .Through as t good
  obtain ⟨z,last,more⟩ := finishes (h.trail_runs good.flow (by omega) site (j := w.opened)
    (two.trans_le good.size) low .Reference)
  exact returns last (good.then more)

end RustM4.Configured.SourceScheduledChecks
