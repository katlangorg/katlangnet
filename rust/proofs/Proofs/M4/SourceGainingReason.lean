import Proofs.M4.SourceGainingStates
import Proofs.M4.SourceScheduledReportsReason

/-! The reasons of a marker and the certain misses of a closed body. Each of them asks the evidence at most once
and leaves it ready for the next one. -/

namespace RustM4.Configured.SourceGaining

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution SourceScheduledReports

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {z : budget.Meter}
  {site i : graph.Instance} {n : graph.Node} {Fit : katlang_kernel.«structure».gain.Gains → Prop}
  {x : katlang_kernel.«structure».gain.Gains} {k : Nat}

private theorem ask_free (e : Settling g p s f z Fit) (fit : Fit x)
    {w : alloc.vec.Vec «structure».gain.Check} (h : Needs g k w) :
    WP.spec (do
      let s1 := alloc.vec.Vec.deref w
      let (b2,y,u) ← katlang_kernel.«structure».gain.Evidence.settle x.free p s f x.uses false s1
      .ok (b2,({x with free := y, uses := u} : katlang_kernel.«structure».gain.Gains))) (fun z => Fit z.2) := by
  obtain ⟨b,y,u,run,ok⟩ := e.free x fit _ h.asked
  dsimp only
  rw [run,bind_ok]
  exact returns rfl ok

private theorem ask_behind (e : Settling g p s f z Fit) (fit : Fit x)
    {w : alloc.vec.Vec «structure».gain.Check} (h : Needs g k w) :
    WP.spec (do
      let s1 := alloc.vec.Vec.deref w
      let (b2,y,u) ← katlang_kernel.«structure».gain.Evidence.settle x.behind p s f x.uses true s1
      .ok (b2,({x with behind := y, uses := u} : katlang_kernel.«structure».gain.Gains))) (fun z => Fit z.2) := by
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
theorem Settling.settled (e : Settling g p s f z Fit) (v : Detector g p s f) (fit : Fit x)
    (one : site.val < g.bodies.val.length) (word : graph.Name)
    (spelled : word.val < g.names.words.val.length) (through : Option graph.Instance)
    (far : ∀ l, through = some l → l.val < g.bodies.val.length) :
    katlang_kernel.«structure».gain.Gains.settled x p s f site word through ⦃ z => Fit z.2 ⦄ := by
  have cap : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  unfold katlang_kernel.«structure».gain.Gains.settled katlang_kernel.«structure».gain.Gains.stopped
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

theorem Settling.enclosing (e : Settling g p s f z Fit) (v : Detector g p s f) (fit : Fit x)
    (one : i.val < g.bodies.val.length) (word : graph.Name)
    (spelled : word.val < g.names.words.val.length) :
    katlang_kernel.«structure».gain.Gains.enclosing_reason x p s f i word ⦃ z => Fit z.2 ⦄ := by
  have cap : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  unfold katlang_kernel.«structure».gain.Gains.enclosing_reason
  refine via _ (v.binding one) (fun b _ => ?_)
  split
  · exact returns rfl fit
  refine via _ (v.opened one none) (fun b _ => ?_)
  split
  · refine via _ ((Needs.new g).push (by omega) (c := .Bound i word) ⟨one,spelled⟩) (fun w h => ?_)
    exact ask_free e fit h
  · exact returns rfl fit

theorem Settling.marked (e : Settling g p s f z Fit) (v : Detector g p s f) (fit : Fit x)
    (one : site.val < g.bodies.val.length) (at_ : Written g n) (r : «structure».Route) :
    katlang_kernel.«structure».gain.Gains.marker_miss x p s f site n r ⦃ z => Fit z.2 ⦄ := by
  unfold katlang_kernel.«structure».gain.Gains.marker_miss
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

theorem Settling.opens (e : Settling g p s f z Fit) (v : Detector g p s f) (fit : Fit x)
    (one : site.val < g.bodies.val.length) (word : graph.Name)
    (spelled : word.val < g.names.words.val.length) (two : i.val < g.bodies.val.length) :
    katlang_kernel.«structure».gain.Gains.opened_reason x p s f site word i ⦃ z => Fit z.2 ⦄ := by
  have cap : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  unfold katlang_kernel.«structure».gain.Gains.opened_reason
  refine via _ (v.opened one (some i)) (fun b _ => ?_)
  split
  · exact e.settled v fit one word spelled _ fun l eq => by cases eq; exact two
  refine via _ (v.owning word spelled (v.ground.climb site one) (Needs.new g) (by omega)) (fun w h => ?_)
  refine via _ (h.push (by omega) (c := .Supplied site word) ⟨one,spelled⟩) (fun w h => ?_)
  exact ask_behind e fit h

/-- Whether an open name certainly stays without a declaration. -/
theorem Settling.certain (e : Settling g p s f z Fit) (v : Detector g p s f) (fit : Fit x)
    (one : site.val < g.bodies.val.length) (o : Option graph.Node)
    (at_ : ∀ n, o = some n → Written g n) :
    katlang_kernel.«structure».gain.Gains.certain_miss x p s f site o ⦃ z => Fit z.2 ⦄ := by
  unfold katlang_kernel.«structure».gain.Gains.certain_miss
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
          · exact e.marked v fit one low way
        · refine via _ (truly (v.property v.directive)) (fun q _ => ?_)
          refine via _ (v.module_read under q.name) (fun o _ => ?_)
          exact returns rfl fit
      · exact returns rfl fit
    all_goals exact returns rfl fit

end RustM4.Configured.SourceGaining
