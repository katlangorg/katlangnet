import Proofs.M4.SourceScheduledReportsGain

/-! The reasons of a marker and the certain misses of a closed body. Each of
them asks the evidence at most once and leaves it ready for the next one. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution
open katlang_kernel.«structure».deferred (View Place Shape Question)

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {clock : budget.Meter}

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {site i : graph.Instance}
  {n m : graph.Node} {Fit : «structure».gain.Gains → Prop} {x : «structure».gain.Gains} {k : Nat}

private theorem ask_free (e : Settling g p s f clock Fit) (fit : Fit x)
    {w : alloc.vec.Vec «structure».gain.Check} (h : Needs g k w) :
    WP.spec (do
      let s1 := alloc.vec.Vec.deref w
      let (b2,y,u) ← «structure».gain.Evidence.settle x.free p s f x.uses false s1
      .ok (b2,({x with free := y, uses := u} : «structure».gain.Gains))) (fun z => Fit z.2) := by
  obtain ⟨b,y,u,run,ok⟩ := e.free x fit _ h.asked
  dsimp only
  rw [run,bind_ok]
  exact returns rfl ok

private theorem ask_behind (e : Settling g p s f clock Fit) (fit : Fit x)
    {w : alloc.vec.Vec «structure».gain.Check} (h : Needs g k w) :
    WP.spec (do
      let s1 := alloc.vec.Vec.deref w
      let (b2,y,u) ← «structure».gain.Evidence.settle x.behind p s f x.uses true s1
      .ok (b2,({x with behind := y, uses := u} : «structure».gain.Gains))) (fun z => Fit z.2) := by
  obtain ⟨b,y,u,run,ok⟩ := e.behind x fit _ h.asked
  dsimp only
  rw [run,bind_ok]
  exact returns rfl ok

private theorem upward (v : Sight g p s f) (word : graph.Name) {d : Nat}
    {o : Option graph.Instance} (up : Climb s d o) :
    «structure».deferred.Facts.fixed_lookup_loop o f s word ⦃ _ => True ⦄ := by
  induction up with
  | top =>
    rw [«structure».deferred.Facts.fixed_lookup_loop.eq_def]
    exact returns rfl trivial
  | @up d i l read rest ih =>
    rw [«structure».deferred.Facts.fixed_lookup_loop.eq_def]
    dsimp only
    rw [(SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read,bind_ok]
    split
    · exact returns rfl trivial
    split
    · exact returns rfl trivial
    refine via _ (truly (index_runs v.held.candidates i word)) (fun o _ => ?_)
    split
    · exact returns rfl trivial
    · exact ih

private theorem looked (v : Sight g p s f) (one : site.val < g.bodies.val.length) (word : graph.Name)
    (through : Option graph.Instance) (far : ∀ l, through = some l → l.val < g.bodies.val.length) :
    «structure».deferred.Facts.fixed_lookup f s site word through ⦃ _ => True ⦄ := by
  unfold «structure».deferred.Facts.fixed_lookup
  refine via _ (v.opened one through) (fun b _ => ?_)
  split
  · cases through with
    | none =>
      simp only [bind_ok]
      exact upward v word (v.ground.climb site one)
    | some o =>
      have low := far o rfl
      dsimp only
      refine via (fun c => ∃ d, Climb s d c) ?_ (fun c up => upward v word up.choose_spec)
      refine via _ (level_runs v.ground low) (fun l read => ?_)
      exact returns rfl ⟨_,v.outside low read.1⟩
  · exact returns rfl trivial

/-- Whether the lookup of a name stays as it is. -/
theorem Detector.settled (v : Detector g p s f) (e : Settling g p s f clock Fit) (fit : Fit x)
    (one : site.val < g.bodies.val.length) (word : graph.Name)
    (spelled : word.val < g.names.words.val.length) (through : Option graph.Instance)
    (far : ∀ l, through = some l → l.val < g.bodies.val.length) :
    «structure».gain.Gains.settled x p s f site word through ⦃ z => Fit z.2 ⦄ := by
  have cap : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  unfold «structure».gain.Gains.settled «structure».gain.Gains.stopped
  rw [bind_ok]
  dsimp only
  split
  · exact returns rfl fit
  refine via _ (looked v.toSight one word through far) (fun b _ => ?_)
  split
  · exact returns rfl fit
  refine via _ (v.opened one through) (fun b _ => ?_)
  split
  · cases through with
    | none =>
      dsimp only
      refine via _ (v.owning word spelled (v.ground.climb site one) (Needs.new g) (by omega)) (fun w h => ?_)
      exact ask_free e fit h
    | some o =>
      have low := far o rfl
      dsimp only
      refine via _ (level_runs v.ground low) (fun l read => ?_)
      refine via _ (v.owning word spelled (v.outside low read.1) (Needs.new g) (by omega)) (fun w h => ?_)
      exact ask_behind e fit h
  · exact returns rfl fit

theorem Detector.enclosing (v : Detector g p s f) (e : Settling g p s f clock Fit) (fit : Fit x)
    (one : i.val < g.bodies.val.length) (word : graph.Name)
    (spelled : word.val < g.names.words.val.length) :
    «structure».gain.Gains.enclosing_reason x p s f i word ⦃ z => Fit z.2 ⦄ := by
  have cap : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  unfold «structure».gain.Gains.enclosing_reason
  refine via _ (v.binding one) (fun b _ => ?_)
  split
  · exact returns rfl fit
  refine via _ (v.opened one none) (fun b _ => ?_)
  split
  · refine via _ ((Needs.new g).push (by omega) (c := .Bound i word) ⟨one,spelled⟩) (fun w h => ?_)
    exact ask_free e fit h
  · exact returns rfl fit

/-- Whether the receiver keeps an input of the body. -/
theorem Detector.retains (v : Detector g p s f) (one : site.val < g.bodies.val.length)
    (at_ : Written g n) (r : «structure».Route) :
    «structure».deferred.Facts.retains_input f p s site n r ⦃ _ => True ⦄ := by
  unfold «structure».deferred.Facts.retains_input
  refine via (fun _ : Bool => True) (by choices) (fun b _ => ?_)
  split
  · exact v.fixed one at_ _ (.inr (.inl rfl))
  · exact returns rfl trivial

theorem Detector.marked (v : Detector g p s f) (e : Settling g p s f clock Fit) (fit : Fit x)
    (one : site.val < g.bodies.val.length) (at_ : Written g n) (r : «structure».Route) :
    «structure».gain.Gains.marker_miss x p s f site n r ⦃ z => Fit z.2 ⦄ := by
  unfold «structure».gain.Gains.marker_miss
  refine via _ (v.retains one at_ r) (fun b _ => ?_)
  split
  · exact returns rfl fit
  refine via (fun _ : Bool => True) (by choices) (fun b _ => ?_)
  split
  · refine via _ (v.route one at_ false) ?_
    rintro ⟨b2,w⟩ h
    simp only [uncurry_apply_pair]
    split
    · exact ask_free e fit h
    · exact returns rfl fit
  · exact returns rfl fit

theorem Detector.opens (v : Detector g p s f) (e : Settling g p s f clock Fit) (fit : Fit x)
    (one : site.val < g.bodies.val.length) (word : graph.Name)
    (spelled : word.val < g.names.words.val.length) (two : i.val < g.bodies.val.length) :
    «structure».gain.Gains.opened_reason x p s f site word i ⦃ z => Fit z.2 ⦄ := by
  have cap : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  unfold «structure».gain.Gains.opened_reason
  refine via _ (v.opened one (some i)) (fun b _ => ?_)
  split
  · exact v.settled e fit one word spelled _ fun l eq => by cases eq; exact two
  refine via _ (v.owning word spelled (v.ground.climb site one) (Needs.new g) (by omega)) (fun w h => ?_)
  refine via _ (h.push (by omega) (c := .Supplied site word) ⟨one,spelled⟩) (fun w h => ?_)
  exact ask_behind e fit h

/-- The receiver of a written path step. -/
theorem below (at_ : Written g n) {e : graph.Expression} (read : g.nodes.val[n.val]? = some e)
    {r word y o c} (eq : e.term = .Dot r word y o c) : Written g r :=
  Tall.weaken (receiver_tall (h := 1023) at_ read eq) (by omega)

theorem Sight.independent (v : Sight g p s f) (one : i.val < g.bodies.val.length) :
    scope.deferred.Scopes.independent s i ⦃ _ => True ⦄ := by
  unfold scope.deferred.Scopes.independent
  refine via _ (level_runs v.ground one) (fun l _ => ?_)
  split
  · exact returns rfl trivial
  simp only [lift,bind_ok,fetch,deref_val]
  split
  · exact returns rfl trivial
  · split <;> exact returns rfl trivial

/-- Whether an open name certainly stays without a declaration. -/
theorem Detector.certain (v : Detector g p s f) (e : Settling g p s f clock Fit) (fit : Fit x)
    (one : site.val < g.bodies.val.length) (o : Option graph.Node)
    (at_ : ∀ n, o = some n → Written g n) :
    «structure».gain.Gains.certain_miss x p s f site o ⦃ z => Fit z.2 ⦄ := by
  unfold «structure».gain.Gains.certain_miss
  cases o with
  | none => exact returns rfl fit
  | some n =>
    have deep := at_ n rfl
    dsimp only
    refine via _ (level_runs v.ground one) (fun l _ => ?_)
    split
    · exact returns rfl fit
    refine via _ (truly (reference_runs v.held deep)) (fun r _ => ?_)
    refine via _ (v.expr deep) (fun e1 read => ?_)
    cases eq : e1.term
    case Dot q word y o c =>
      have low := below deep read.1 eq
      dsimp only
      refine via (fun _ => True) (by choices) ?_
      rintro ⟨way,b⟩ _
      simp only [uncurry_apply_pair]
      split
      · refine via _ (v.head low) (fun hd under => ?_)
        refine via _ (truly (v.expr under)) (fun e2 _ => ?_)
        refine via (fun _ : Bool => True) (by choices) (fun b _ => ?_)
        split
        · refine via _ (v.independent one) (fun b _ => ?_)
          split
          · exact returns rfl fit
          · exact v.marked e fit one low way
        · refine via _ (truly (v.property v.directive)) (fun q _ => ?_)
          refine via _ (v.module_read under q.name) (fun o _ => ?_)
          exact returns rfl fit
      · exact returns rfl fit
    all_goals exact returns rfl fit

/-- The dot whose miss selects a name. Its receiver and its fallback are written. -/
theorem Detector.guard (v : Detector g p s f) (n : graph.Node) :
    «structure».fallback p s n ⦃ o => ∀ m, o = some m → SourceScheduledResolution.Whole g m ⦄ := by
  have up := v.ground.sites n
  unfold «structure».fallback
  induction up with
  | @top n free =>
    rw [«structure».fallback_loop.eq_def]
    refine via _ (site_reads s n) (fun o read => ?_)
    cases o with
    | none => exact returns rfl (by simp)
    | some r =>
      have known : s.sites.val[n.val]? = some (some r) := by
        cases site : s.sites.val[n.val]? <;> simp_all
      have none := free r known
      refine via (fun _ : Bool => True) (by choices) (fun b _ => ?_)
      split
      · exact returns rfl (by simp [none])
      rw [none]
      exact returns rfl (by simp)
  | @up n m r known above held _ ih =>
    rw [«structure».fallback_loop.eq_def]
    refine via _ (site_reads s n) (fun o read => ?_)
    obtain rfl : o = some r := by rw [read,known]; rfl
    refine via (fun _ : Bool => True) (by choices) (fun b _ => ?_)
    split
    · refine returns rfl fun p hit => ?_
      exact v.deep.above n r p known hit
    simp only [above]
    refine via _ (truly (v.expr held)) (fun e _ => ?_)
    refine via (fun _ : Bool => True) (by choices) (fun b _ => ?_)
    split
    · exact ih
    exact returns rfl (by simp)

/-- Whether no module decides the miss that leads to a name. -/
theorem Detector.missed (v : Detector g p s f) (one : site.val < g.bodies.val.length)
    (o : Option graph.Node) (at_ : ∀ n, o = some n → SourceScheduledResolution.Whole g n) :
    «structure».deferred.Facts.fixed_miss f p s site o ⦃ _ => True ⦄ := by
  unfold «structure».deferred.Facts.fixed_miss
  cases o with
  | none => exact returns rfl trivial
  | some n =>
    have whole := at_ n rfl
    dsimp only
    refine via _ (v.expr whole.written) (fun e read => ?_)
    cases eq : e.term
    case Dot q word y o c =>
      dsimp only
      refine via _ (truly (reference_runs v.held whole.written)) (fun r _ => ?_)
      refine via _ (v.plain 1024 c le_rfl (whole.receiver read.1 eq).2.written) (fun c1 low => ?_)
      refine via _ (truly (reference_runs v.held (show Written g c1 from low))) (fun r1 _ => ?_)
      refine via (fun q : Question => q = .Receiver ∨ q = .ClosedMiss) ?_ (fun q early => ?_)
      · unfold «structure».deferred.receiver_question
        refine via (fun _ : Bool => True) (by choices) (fun b _ => ?_)
        split
        · split <;> try exact returns rfl (by simp)
          split <;> exact returns rfl (by simp)
        · exact returns rfl (by simp)
      · exact v.fixed one (below whole.written read.1 eq) _ (by rcases early with h | h <;> simp [h])
    all_goals exact returns rfl trivial

end RustM4.Configured.SourceScheduledReports
