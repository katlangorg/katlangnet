import Proofs.M4.SourceScheduledReadingsPaths

/-! What one path finds. These calls read the facts and the known paths
and answer with stored handles. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks
open exposure.crossing (Crossings Path Selected)

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {x y : Crossings} {P e k : Nat} {i : Usize} {id : graph.Instance} {n : graph.Node} {q : Path}

/-- An answer of a stored body. -/
def Placed (p : graph.Graph) (o : Option graph.Instance) : Prop :=
  ∀ i, o = some i → i.val < p.bodies.val.length

theorem placed_none (p : graph.Graph) : Placed p none := fun _ no => by cases no

theorem placed_some (low : id.val < p.bodies.val.length) : Placed p (some id) := fun _ same => by
  cases same
  exact low

theorem denoted_runs (h : Mapped p g s f map) (low : Stored g n) :
    exposure.crossing.denoted g ⟨s,f,map⟩ n ⦃ o => Placed p o ⦄ := by
  unfold exposure.crossing.denoted
  go stored_runs low as e read
  cases eq : e.term
  case Block i => exact returns rfl (placed_some (h.block_low read eq))
  case Read w =>
    simp only [bind_ok,↓reduceIte]
    go h.selection_runs low as r ok
    cases r
    case Direct m =>
      dsimp only
      go h.property ok as q ⟨low,_⟩
      exact returns rfl (placed_some low)
    all_goals exact returns rfl (placed_none p)
  all_goals
    simp only [bind_ok,Bool.false_eq_true,↓reduceIte]
    exact returns rfl (placed_none p)

theorem usable_runs (h : Mapped p g s f map) (c : Calm g P e x) {m : graph.Member}
    (low : m.val < p.members.val.length) (v : exposure.crossing.View) :
    Crossings.usable x g ⟨s,f,map⟩ m v ⦃ _ => True ⦄ := by
  unfold Crossings.usable
  go h.property low as q ⟨_,owner⟩
  cases v
  case Fixed =>
    dsimp only
    go level_runs h.ground owner as l _
    split
    · quick
    · exact c.fixed_runs q.body
  all_goals quick

theorem select_runs (h : Mapped p g s f map) (c : Calm g P e x) (low : i.val < x.paths.val.length)
    (owner : graph.Instance) (ok : Stored g n) :
    Crossings.select x g ⟨s,f,map⟩ i owner n ⦃ o => ∀ c, o = some c → Chosen g c ⦄ := by
  unfold Crossings.select
  go stored_runs ok as a read
  cases eq : a.term
  case Dot r m _ _ _ =>
    dsimp only
    go path_runs low as q _
    refine via (fun o : Option graph.Member => ∀ m, o = some m → m.val < p.members.val.length)
      ?_ fun o inside => ?_
    · split
      · exact h.named_runs owner m
      · exact member_runs h.ground owner m
    cases o with
    | none => exact returns rfl (by simp)
    | some m =>
      dsimp only
      go usable_runs h c (inside m rfl) q.view as b _
      split
      · refine returns rfl fun c same => ?_
        cases same
        exact ⟨h.members ▸ inside m rfl,(h.dot_low read eq).1⟩
      · exact returns rfl (by simp)
  all_goals exact returns rfl (by simp)

/-- A lone row of a body that is no alias is followed in the final program. -/
theorem unresolved_runs (h : View p g s f) (low : id.val < p.bodies.val.length) :
    «structure».deferred.Facts.unresolved f g id ⦃ _ => True ⦄ := by
  unfold «structure».deferred.Facts.unresolved
  go h.body low as a ⟨at_,ok⟩
  refine via (fun _ => True) (by quick) fun b _ => ?_
  split
  · quick
  go h.lone low as o ⟨y,read,same,_⟩
  subst same
  cases row : y.row with
  | none => quick
  | some m =>
    dsimp only [core.option.Option.is_none]
    simp only [Option.isNone_some,Bool.false_eq_true,↓reduceIte]
    go h.unbraced low as b _
    split
    · go items_runs ok.2.2.1 as xs _
      refine via (fun _ => True) (returns rfl trivial) fun b _ => ?_
      split
      · go SourceScheduledChecks.only_runs ok.2.1 as o mem
        cases o with
        | none => quick
        | some n =>
          dsimp only
          obtain ⟨r,rows,hit⟩ := mem n rfl
          have low := h.rows r (List.mem_of_getElem? rows) n hit
          have chain := h.finite id y a r read (by rw [row]; simp) at_ rows n hit
          go stored_runs low as e _
          refine via (fun _ => True) (by unfold «structure».referring; quick) fun b _ => ?_
          split
          · go static_path_runs chain as b _
            split
            · quick
            · unfold «structure».deferred.Facts.algorithm
              go stored_runs low as e _
              quick
          · quick
      · quick
    · quick

/-- A body that only loads a module. -/
theorem holding_runs (h : View p g s f) (low : id.val < p.bodies.val.length) (w : graph.Name) :
    modules.discover.holding g id w ⦃ _ => True ⦄ := by
  unfold modules.discover.holding
  go h.body low as a ⟨_,ok⟩
  refine via (fun _ => True) (by quick) fun b _ => ?_
  split
  · dsimp only
    split
    · go items_runs ok.2.2.1 as xs _
      refine via (fun _ => True) (returns rfl trivial) fun b _ => ?_
      split
      · go bundle_runs ok.1 as ys _
        refine via (fun _ => True) (returns rfl trivial) fun b _ => ?_
        split
        · refine via (fun _ => True) (returns rfl trivial) fun b _ => ?_
          split
          · go SourceScheduledChecks.only_runs ok.2.1 as o mem
            cases o with
            | none => quick
            | some n =>
              dsimp only
              obtain ⟨r,rows,hit⟩ := mem n rfl
              have low := h.rows r (List.mem_of_getElem? rows) n hit
              unfold modules.directive
              go stored_runs low as e get
              have term := h.terms e (List.mem_of_getElem? get)
              refine via (fun _ => True) ?_ fun _ _ => by quick
              cases eq : e.term
              case Call c args =>
                rw [eq] at term
                have low : c.val < g.nodes.val.length := by
                  cases term with
                  | ordinary t => exact t.1
                dsimp only
                go stored_runs low as e1 _
                quick
              all_goals quick
          · quick
        · quick
      · quick
    · quick
  · quick

private theorem surface_runs (h : View p g s f) (low : id.val < p.bodies.val.length) : (do
      let s ← «structure».Facts.summary f id
      match s.surface with
      | .Pending => .ok none
      | .Known found => .ok (some found)
      | .Runtime _ => .ok none
      | .Value => .ok none
      | .Failure => .ok none) ⦃ o => Placed p o ⦄ := by
  go summary_runs h.held low as y ⟨_,ok⟩
  have found := ok.surface
  cases eq : y.surface <;> rw [eq] at found
  case Known i => exact returns rfl (placed_some found)
  all_goals exact returns rfl (placed_none p)

theorem structure_runs (h : View p g s f) (c : Calm g P e x) (low : id.val < p.bodies.val.length)
    (v : exposure.crossing.View) :
    Crossings.structure x g ⟨s,f,map⟩ id v ⦃ o => Placed p o ⦄ := by
  unfold Crossings.structure
  refine via (fun _ => True) (by quick) fun b _ => ?_
  split
  · exact surface_runs h low
  go c.begun_runs id v as o inside
  cases o with
  | some i =>
    dsimp only
    have ends := c.end_runs (inside i rfl)
    simp only [h.count] at ends
    exact ends
  | none =>
    dsimp only
    go h.property h.directive as q _
    go holding_runs h low q.name as b _
    split
    · exact returns rfl (placed_none p)
    go level_runs h.ground low as l _
    split
    · go unresolved_runs h low as b _
      split
      · exact returns rfl (placed_none p)
      · exact returns rfl (placed_some low)
    · exact surface_runs h low

end RustM4.Configured.SourceScheduledReadings
