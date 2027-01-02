import Proofs.M4.SourceGainingPropagate

/-! The search for the modules that can supply a name. Every step is paid,
and the chain of targets goes down. So the two loops end, and after a stop
they end at once. -/

namespace RustM4.Configured.SourceGaining

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution SourceScheduledReports

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {z : budget.Meter}
  {b n : Nat} {u : katlang_kernel.«structure».gain.Uses} {e : «structure».gain.Evidence}
  {site : graph.Instance}

private theorem raised (i : Usize) (low : i.val < Usize.max) :
    (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := by
  have : (1#usize : Usize).val = 1 := rfl
  have := RustM3.add_val i 1#usize
  omega

private theorem targets (v : Detector g p s f) (limit : z.max_storage.val ≤ 16777216)
    (one : site.val < g.bodies.val.length) (claim : Usize) : ∀ (k : Nat) (next : Option Usize)
    (u : katlang_kernel.«structure».gain.Uses) (e : «structure».gain.Evidence) (supplied : Bool),
    (∀ j, next = some j → j.val < k) → Ready g s z b n u e →
    katlang_kernel.«structure».gain.Facts.offers_at_loop0_loop0 f p s u e claim site supplied next
      ⦃ r => Ready g s z b n r.1 r.2.1 ⦄ := by
  intro k
  induction k with
  | zero =>
    intro next u e supplied low h
    rw [katlang_kernel.«structure».gain.Facts.offers_at_loop0_loop0.eq_def]
    refine via _ (known_runs e claim) (fun c _ => ?_)
    split
    · exact returns rfl h
    cases next with
    | none => exact returns rfl h
    | some j => exact (Nat.not_lt_zero _ (low j rfl)).elim
  | succ k ih =>
    intro next u e supplied low h
    rw [katlang_kernel.«structure».gain.Facts.offers_at_loop0_loop0.eq_def]
    refine via _ (known_runs e claim) (fun c _ => ?_)
    split
    · exact returns rfl h
    cases next with
    | none => exact returns rfl h
    | some j =>
      dsimp only
      rw [fetch,deref_val,bind_ok]
      cases read : u.targets.val[j.val]? with
      | none => exact returns rfl h
      | some t =>
        obtain ⟨target,following⟩ := t
        have here : Written g target := h.uses.filed.targets.holds _ (List.mem_of_getElem? read)
        have down : ∀ i, following = some i → i.val < k := by
          intro i eq
          have := h.uses.filed.targets.down j.val _ read i eq
          have := low j rfl
          omega
        simp only [uncurry_apply_pair]
        refine via _ h.spend ?_
        rintro ⟨c,m⟩ ⟨h1,_⟩
        simp only [uncurry_apply_pair]
        split
        case isFalse => exact returns rfl h1
        refine via _ (level_runs v.ground one) (fun l _ => ?_)
        split
        · refine via _ (h1.support limit claim (alloc.vec.Vec.deref
            (alloc.vec.Vec.new «structure».gain.Check)) (by simp)) ?_
          rintro ⟨e1,m1⟩ h2
          simp only [uncurry_apply_pair]
          exact ih following _ e1 true down h2
        · refine via _ (v.route one here false) ?_
          rintro ⟨c,needs⟩ need
          simp only [uncurry_apply_pair]
          split
          · refine via _ (h1.support limit claim (alloc.vec.Vec.deref needs) need.asked) ?_
            rintro ⟨e1,m1⟩ h2
            simp only [uncurry_apply_pair]
            exact ih following _ e1 true down h2
          · exact ih following _ e true down h1

private theorem providers (v : Detector g p s f) (few : total occurrences s.levels.val ≤ Usize.max)
    (limit : z.max_storage.val ≤ 16777216) (one : site.val < g.bodies.val.length) (claim : Usize)
    (word : graph.Name) (spelled : word.val < g.names.words.val.length) (last : Usize) :
    ∀ (k : Nat) (i : Usize) (u : katlang_kernel.«structure».gain.Uses) (e : «structure».gain.Evidence)
      (supplied : Bool), last.val - i.val ≤ k → Ready g s z b n u e →
    katlang_kernel.«structure».gain.Facts.offers_at_loop0 f p s u e claim site word supplied i last
      ⦃ r => Ready g s z b n r.2.1 r.2.2 ⦄ := by
  have top := Nat.le_sub_one_of_lt last.hBounds
  have wide : last.val ≤ Usize.max := by simpa only [Usize.max,Usize.numBits] using top
  intro k
  induction k with
  | zero =>
    intro i u e supplied left h
    rw [katlang_kernel.«structure».gain.Facts.offers_at_loop0.eq_def]
    refine via _ (known_runs e claim) (fun c _ => ?_)
    split
    · exact returns rfl h
    have done : ¬ i < last := by
      rw [UScalar.lt_equiv]
      omega
    rw [ite_eq_right done]
    exact returns rfl h
  | succ k ih =>
    intro i u e supplied left h
    rw [katlang_kernel.«structure».gain.Facts.offers_at_loop0.eq_def]
    refine via _ (known_runs e claim) (fun c _ => ?_)
    split
    · exact returns rfl h
    split
    case isFalse => exact returns rfl h
    rename_i more
    rw [UScalar.lt_equiv] at more
    have next : last.val - (core.num.Usize.saturating_add i 1#usize).val ≤ k := by
      rw [raised i (by omega)]
      omega
    refine via _ h.spend ?_
    rintro ⟨c,m⟩ ⟨h1,_⟩
    simp only [uncurry_apply_pair]
    split
    case isFalse => exact returns rfl h1
    refine via _ (candidate_runs v.held one spelled i) (fun o _ => ?_)
    cases o with
    | none =>
      dsimp only
      simp only [lift,bind_ok]
      exact ih _ _ e supplied next h1
    | some provider =>
      dsimp only
      refine via _ (v.exported provider word) (fun o1 _ => ?_)
      split
      · refine via _ (h1.index v few one) (fun u1 ok => ?_)
        refine via _ (ok.1.uses.first_target site provider) (fun first low => ?_)
        refine via _ (targets v limit one claim _ first u1 e supplied low ok.1) ?_
        rintro ⟨u2,e1,supplied1⟩ h2
        simp only [uncurry_apply_pair,lift,bind_ok]
        exact ih _ u2 e1 supplied1 next h2
      · simp only [lift,bind_ok]
        exact ih _ _ e supplied next h1

/-- One level offers a name through its opens. -/
private theorem Ready.offers (h : Ready g s z b n u e) (v : Detector g p s f)
    (few : total occurrences s.levels.val ≤ Usize.max) (limit : z.max_storage.val ≤ 16777216)
    (one : site.val < g.bodies.val.length) (claim : Usize) (word : graph.Name)
    (spelled : word.val < g.names.words.val.length) :
    katlang_kernel.«structure».gain.Facts.offers_at f p s u e (claim,site,word)
      ⦃ r => Ready g s z b n r.2.1 r.2.2 ⦄ := by
  unfold katlang_kernel.«structure».gain.Facts.offers_at
  simp only [uncurry_apply_pair]
  refine via _ (breadth_runs v.held one spelled) (fun last _ => ?_)
  exact providers v few limit one claim word spelled last _ 0#usize u e false le_rfl h

private theorem upward (v : Detector g p s f) (few : total occurrences s.levels.val ≤ Usize.max)
    (limit : z.max_storage.val ≤ 16777216) (claim : Usize) (word : graph.Name)
    (spelled : word.val < g.names.words.val.length) {d : Nat} {o : Option graph.Instance}
    (up : Climb s d o) : ∀ (u : katlang_kernel.«structure».gain.Uses) (e : «structure».gain.Evidence)
      (supplied : Bool), Ready g s z b n u e →
    katlang_kernel.«structure».gain.Facts.supplies_loop f p s u e claim word o supplied
      ⦃ r => Ready g s z b n r.2.1 r.2.2 ⦄ := by
  induction up with
  | top =>
    intro u e supplied h
    rw [katlang_kernel.«structure».gain.Facts.supplies_loop.eq_def]
    refine via _ (known_runs e claim) (fun c _ => ?_)
    split <;> exact returns rfl h
  | @up d i l read rest ih =>
    intro u e supplied h
    have low := Climb.inside v.ground (.up read rest)
    rw [katlang_kernel.«structure».gain.Facts.supplies_loop.eq_def]
    refine via _ (known_runs e claim) (fun c _ => ?_)
    split
    · exact returns rfl h
    dsimp only
    refine via _ h.spend ?_
    rintro ⟨c,m⟩ ⟨h1,_⟩
    simp only [uncurry_apply_pair]
    split
    case isFalse => exact returns rfl h1
    refine via _ (h1.offers v few limit low claim word spelled) ?_
    rintro ⟨c,u1,e1⟩ h2
    simp only [uncurry_apply_pair]
    refine via (fun _ : Bool => True) (by choices) (fun supplied1 _ => ?_)
    rw [(SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read,bind_ok]
    exact ih u1 e1 supplied1 h2

/-- All levels around a body offer a name. -/
theorem Ready.supplies (h : Ready g s z b n u e) (v : Detector g p s f)
    (few : total occurrences s.levels.val ≤ Usize.max) (limit : z.max_storage.val ≤ 16777216)
    (one : site.val < g.bodies.val.length) (claim : Usize) (word : graph.Name)
    (spelled : word.val < g.names.words.val.length) :
    katlang_kernel.«structure».gain.Facts.supplies f p s u e (claim,site,word)
      ⦃ r => Ready g s z b n r.2.1 r.2.2 ⦄ := by
  unfold katlang_kernel.«structure».gain.Facts.supplies
  simp only [uncurry_apply_pair]
  exact upward v few limit claim word spelled (v.ground.climb site one) u e false h

end RustM4.Configured.SourceGaining
