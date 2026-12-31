import Proofs.M4.SourceScheduledResolutionVerdict

/-! The marks that the last pass of a settlement sets on its levels. -/

namespace RustM4.Configured.SourceScheduledResolution

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {g : graph.Graph} {s u : scope.Scopes} {f : «structure».Facts} {d k : Nat}
  {site i : graph.Instance} {n : graph.Node} {p : prelude.Prelude}

/-- The scopes differ at most in the marks for uncertain open targets. -/
structure Flagged (s u : scope.Scopes) : Prop where
  same : u = {s with levels := u.levels}
  size : u.levels.val.length = s.levels.val.length
  rows : ∀ (i : Nat) b, u.levels.val[i]? = some b →
    ∃ a, s.levels.val[i]? = some a ∧ b = {a with uncertain_open := b.uncertain_open}

theorem Flagged.refl (s : scope.Scopes) : Flagged s s := ⟨rfl,rfl,fun _ b hit => ⟨b,hit,rfl⟩⟩

theorem Flagged.row (h : Flagged s u) {i : Nat} {a : scope.Level} (read : s.levels.val[i]? = some a) :
    ∃ b, u.levels.val[i]? = some b ∧ b = {a with uncertain_open := b.uncertain_open} := by
  have low : i < u.levels.val.length := h.size ▸ (List.getElem?_eq_some_iff.mp read).choose
  obtain ⟨c,hit,same⟩ := h.rows i _ (List.getElem?_eq_getElem low)
  cases Option.some.inj (read.symm.trans hit)
  exact ⟨_,List.getElem?_eq_getElem low,same⟩

theorem Flagged.mem (h : Flagged s u) {b : scope.Level} (hit : b ∈ u.levels.val) :
    ∃ a ∈ s.levels.val, b = {a with uncertain_open := b.uncertain_open} := by
  obtain ⟨i,low,rfl⟩ := List.mem_iff_getElem.mp hit
  obtain ⟨a,read,same⟩ := h.rows i _ (List.getElem?_eq_getElem low)
  exact ⟨a,List.mem_of_getElem? read,same⟩

theorem Flagged.set (h : Flagged s u) {i : graph.Instance} {b : scope.Level}
    (read : u.levels.val[i.val]? = some b) :
    Flagged s {u with levels := RustM3.write u.levels i {b with uncertain_open := true}} := by
  refine ⟨?_,?_,?_⟩
  · have := h.same
    dsimp only
    rw [this]
  · simpa [RustM3.write_val] using h.size
  · intro j c hit
    simp only [RustM3.write_val] at hit
    rcases eq_or_ne i.val j with rfl | other
    · rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose] at hit
      cases Option.some.inj hit
      obtain ⟨a,old,same⟩ := h.rows _ _ read
      refine ⟨a,old,?_⟩
      rw [same]
    · rw [List.getElem?_set_ne other] at hit
      exact h.rows j c hit

private theorem Flagged.climb (h : Flagged s u) {o : Option graph.Instance} (up : Climb s k o) :
    Climb u k o := by
  induction up with
  | top k => exact .top k
  | up read _ ih =>
    obtain ⟨b,hit,same⟩ := h.row read
    refine .up hit ?_
    rw [same]
    exact ih

private theorem Flagged.rising (h : Flagged s u) (up : Rising g s n) : Rising g u n := by
  have sites : u.sites = s.sites := by rw [h.same]
  induction up with
  | top free => exact .top fun r hit => free r (sites ▸ hit)
  | up read above held _ ih => exact .up (sites ▸ read) above held ih

theorem Flagged.ground (h : Flagged s u) (q : Ground g s d) : Ground g u d := by
  have same := h.same
  have order : u.order = s.order := by rw [same]
  refine {
    levels := h.size.trans q.levels
    climb := fun i low => h.climb (q.climb i low)
    occurrences := ?_
    opens := by rw [order]; exact q.opens
    outputs := q.outputs
    members := q.members
    properties := by rw [same]; exact q.properties
    stored := by rw [same]; exact q.stored
    captures := by rw [same]; exact q.captures
    inferred := by rw [same]; exact q.inferred
    excluded := by rw [same]; exact q.excluded
    sites := fun n => h.rising (q.sites n)
    listed := by rw [order]; exact q.listed
    written := ?_ }
  · intro l hit
    obtain ⟨a,old,eq⟩ := h.mem hit
    rw [eq]
    exact q.occurrences a old
  · intro i hit l read
    obtain ⟨a,old,eq⟩ := h.rows _ _ read
    rw [eq]
    exact q.written i (order ▸ hit) a old

theorem Flagged.deep (h : Flagged s u) (q : Deep g s) : Deep g u := by
  have sites : u.sites = s.sites := by rw [h.same]
  refine ⟨?_,by rw [sites]; exact q.above,?_,q.properties⟩
  · intro l hit
    obtain ⟨a,old,eq⟩ := h.mem hit
    rw [eq]
    exact q.uses a old
  · intro l hit
    obtain ⟨a,old,eq⟩ := h.mem hit
    rw [eq]
    exact q.entrances a old

theorem Flagged.stored (h : Flagged s u) (q : Stored g s p) : Stored g u p := by
  refine ⟨q.links,q.owners,q.directive,?_⟩
  intro i l read
  obtain ⟨a,old,eq⟩ := h.rows _ _ read
  rw [eq]
  exact q.rows i a old

theorem Flagged.path (h : Flagged s u) (w : Path g s f p d site) : Path g u f p d site :=
  ⟨h.ground w.ground,w.small,h.deep w.deep,h.stored w.stored,w.held,w.same,w.room,w.inside⟩

private theorem uncertain_loop_runs (w : Path g s f p d site) {l : scope.Level}
    (read : s.levels.val[site.val]? = some l) : ∀ r (i : Usize) b, l.occurrences.val.length < i.val + r →
    «structure».deferred.Facts.uncertain_loop f g s site i b ⦃ _b => True ⦄ := by
  intro r
  induction r with
  | zero =>
    intro i b less
    have level := (SourceScheduledTables.level_iff (s := s) (i := site) l).mpr read
    rw [«structure».deferred.Facts.uncertain_loop.eq_def]
    split
    case isFalse => exact returns rfl trivial
    simp only [level,bind_ok,fetch,deref_val]
    rw [List.getElem?_eq_none (by omega)]
    exact returns rfl trivial
  | succ r ih =>
    intro i b less
    have level := (SourceScheduledTables.level_iff (s := s) (i := site) l).mpr read
    rw [«structure».deferred.Facts.uncertain_loop.eq_def]
    split
    case isFalse => exact returns rfl trivial
    simp only [level,bind_ok,fetch,deref_val]
    cases hit : l.occurrences.val[i.val]? with
    | none => exact returns rfl trivial
    | some n =>
      have low := (List.getElem?_eq_some_iff.mp hit).choose
      have most := l.occurrences.property
      dsimp only
      refine via _ (truly (site_reads s n)) (fun o _ => ?_)
      refine via (fun _ : Bool => True) ?_ (fun b _ => ?_)
      · cases o with
        | none => exact returns rfl trivial
        | some r =>
          dsimp only
          cases r.position
          case Open =>
            simp only [bind_ok,↓reduceIte]
            refine via _ (fixed_runs w (w.ground.occurrences l (List.mem_of_getElem? read) n
              (List.mem_of_getElem? hit))) (fun b _ => ?_)
            split <;> exact returns rfl trivial
          all_goals ends trivial
      · simp only [lift,bind_ok]
        refine ih _ b ?_
        have one : (1#usize : Usize).val = 1 := rfl
        rw [RustM3.add_val _ _ (by omega),one]
        omega

theorem uncertain_runs (w : Path g s f p d site) :
    «structure».deferred.Facts.uncertain f g s site ⦃ _b => True ⦄ := by
  have low : site.val < s.levels.val.length := w.ground.levels ▸ w.inside
  unfold «structure».deferred.Facts.uncertain
  refine via _ (uncertain_loop_runs w (List.getElem?_eq_getElem low)
    (s.levels.val[site.val].occurrences.val.length+1) 0#usize true (by omega))
    (fun _ _ => returns rfl trivial)

/-- One deferred region is marked when an opened path of it is uncertain. -/
private theorem flag_runs (w : Path g u f p d site) (h : Flagged s u) {l : scope.Level}
    (read : u.levels.val[site.val]? = some l) :
    WP.spec (if l.region != 0#usize
      then do
        let b ← «structure».deferred.Facts.uncertain f g u site
        if b
        then do
          let (s1,deref_mut_back) ← lift (alloc.vec.Vec.deref_mut u.levels)
          let (o1,get_mut_back) ←
            core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice scope.Level) s1 site
          match o1 with
          | none => let s2 := get_mut_back none
                    .ok (deref_mut_back s2)
          | some level =>
            let s2 := get_mut_back (some {level with uncertain_open := true})
            .ok (deref_mut_back s2)
        else .ok u.levels
      else .ok u.levels) (fun v => Flagged s {u with levels := v}) := by
  split
  case isFalse => exact returns rfl h
  refine via _ (uncertain_runs w) (fun b _ => ?_)
  split
  case isFalse => exact returns rfl h
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice scope.Level)
      u.levels.slice site = .ok (u.levels.val[site.val]?,u.levels.slice.set_opt site) :=
    RustM3.update _ _
  refine returns (x := RustM3.write u.levels site {l with uncertain_open := true}) ?_ (h.set read)
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,write,read,uncurry_apply_pair]
  rfl

private theorem opened_loop (w : ∀ i ∈ s.order.val, Path g s f p d i) : ∀ r (i : Usize) u,
    s.order.val.length < i.val + r → Flagged s u →
    «structure».deferred.Facts.opened_verdicts_loop f g u i
      ⦃ (v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6) => Flagged s
        ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ ⦄ := by
  intro r
  induction r with
  | zero =>
    intro i u less h
    have order : u.order = s.order := by rw [h.same]
    rw [«structure».deferred.Facts.opened_verdicts_loop.eq_def]
    simp only [fetch,deref_val,bind_ok]
    rw [List.getElem?_eq_none (by rw [order]; omega)]
    exact returns rfl h
  | succ r ih =>
    intro i u less h
    have order : u.order = s.order := by rw [h.same]
    rw [«structure».deferred.Facts.opened_verdicts_loop.eq_def]
    simp only [fetch,deref_val,bind_ok]
    cases hit : u.order.val[i.val]? with
    | none => exact returns rfl h
    | some id =>
      rw [order] at hit
      have low := (List.getElem?_eq_some_iff.mp hit).choose
      have most := s.order.property
      have here := h.path (w id (List.mem_of_getElem? hit))
      dsimp only
      refine via _ (level_runs here.ground here.inside) (fun l level => ?_)
      refine via _ (flag_runs here h level.1) (fun v next => ?_)
      simp only [lift,bind_ok]
      refine ih _ _ ?_ next
      have one : (1#usize : Usize).val = 1 := rfl
      rw [RustM3.add_val _ _ (by omega),one]
      omega

/-- The last pass of a settlement returns and changes marks only. -/
theorem opened_verdicts_runs (w : ∀ i ∈ s.order.val, Path g s f p d i) :
    «structure».deferred.Facts.opened_verdicts f g s ⦃ u => Flagged s u ⦄ := by
  unfold «structure».deferred.Facts.opened_verdicts
  obtain ⟨⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩,run,ok⟩ := finishes
    (opened_loop w (s.order.val.length+1) 0#usize s (by omega) (.refl s))
  rw [run,bind_ok]
  exact returns rfl ok

end RustM4.Configured.SourceScheduledResolution
