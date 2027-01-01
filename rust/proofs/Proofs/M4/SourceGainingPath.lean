import Proofs.M4.SourceGainingMeter
import Proofs.M4.SourceScheduledReportsReason

/-! The questions of one path, added to questions that are known already. A
scan of the uses of a name collects the questions of several paths. -/

namespace RustM4.Configured.SourceGaining

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution SourceScheduledReports

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {site i : graph.Instance}
  {n : graph.Node} {w : alloc.vec.Vec «structure».gain.Check} {k : Nat}

private theorem body_runs (v : Sight g p s f) (low : i.val < g.bodies.val.length) (chase : Bool)
    (h : Needs g k w) (room : k < Usize.max) :
    «structure».gain.Facts.fixed_body f p s i chase w ⦃ z => Needs g (k+1) z.2 ⦄ := by
  have stay := h.weaken (Nat.le_succ k)
  unfold «structure».gain.Facts.fixed_body
  refine via _ (level_runs v.ground low) (fun l _ => ?_)
  split
  · exact returns rfl stay
  unfold «structure».deferred.Facts.load_value
  refine via _ (v.loads low .Written (by simp)) (fun b _ => ?_)
  split
  · exact returns rfl stay
  refine via _ (truly (lone_runs v.held low)) (fun o _ => ?_)
  dsimp only
  have ask := h.push room (c := .Row i) low
  split
  · split
    · exact via _ ask fun z more => returns rfl more
    · refine via _ (truly (unbraced_body v low)) (fun b _ => ?_)
      split
      · exact via _ ask fun z more => returns rfl more
      · exact returns rfl stay
  · exact returns rfl stay

private theorem head_runs (v : Detector g p s f) (one : site.val < g.bodies.val.length)
    (at_ : Written g n) (word : graph.Name) (spelled : word.val < g.names.words.val.length)
    (chase : Bool) (h : Needs g k w) (room : k + 304 ≤ Usize.max) :
    «structure».gain.Facts.fixed_head f p s (site,n,word) chase w ⦃ z => Needs g (k+304) z.2 ⦄ := by
  have stay := h.weaken (Nat.le_add_right k 304)
  unfold «structure».gain.Facts.fixed_head
  simp only [uncurry_apply_pair]
  refine via _ (reference_runs v.held at_) (fun r ok => ?_)
  have known := v.located r (List.mem_of_getElem? ok.1)
  have picked := ok.2.resolution
  cases way : r.resolution
  case Parameter o =>
    rw [way] at known
    dsimp only
    refine via _ (v.binding known) (fun b _ => ?_)
    split
    · exact returns rfl stay
    refine via _ (v.opened known none) (fun b _ => ?_)
    split
    · refine via _ (h.push (by omega) (c := .Bound o word) ⟨known,spelled⟩) (fun z more => ?_)
      split
      · refine via _ (level_runs v.ground known) (fun l read => ?_)
        refine via _ (v.owning word spelled (v.outside known read.1) more (by omega)) (fun y ok => ?_)
        exact returns rfl (ok.weaken (by omega))
      · exact returns rfl (more.weaken (by omega))
    · exact returns rfl stay
  case Direct m =>
    rw [way] at picked
    dsimp only
    refine via _ (v.property picked) (fun q low => ?_)
    obtain ⟨z,run,ok⟩ := finishes (body_runs v.toSight low chase h (by omega))
    exact returns run (ok.weaken (by omega))
  case Opened o m =>
    rw [way] at known picked
    dsimp only
    refine via _ (v.opened one (some o)) (fun b _ => ?_)
    split
    · refine via _ (level_runs v.ground known) (fun l read => ?_)
      refine via _ (v.owning word spelled (v.outside known read.1) h (by omega)) (fun y more => ?_)
      refine via _ (v.property picked) (fun q low => ?_)
      obtain ⟨z,run,ok⟩ := finishes (body_runs v.toSight low chase more (by omega))
      exact returns run (ok.weaken (by omega))
    · exact returns rfl stay
  case Ambiguous o =>
    rw [way] at known
    dsimp only
    refine via _ (v.opened one (some o)) (fun b _ => ?_)
    split
    · refine via _ (level_runs v.ground known) (fun l read => ?_)
      refine via _ (v.owning word spelled (v.outside known read.1) h (by omega)) (fun y more => ?_)
      exact returns rfl (more.weaken (by omega))
    · exact returns rfl stay
  all_goals exact returns rfl stay

private theorem route_loop (v : Detector g p s f) : ∀ h (n : graph.Node) (follow stable : Bool) {k w},
    h ≤ 1024 → Tall g h n → Needs g k w → k + h ≤ Usize.max →
    «structure».gain.Facts.fixed_route_loop f p s w n follow stable
      ⦃ z => Needs g (k+h) z.1 ∧ Written g z.2.1 ⦄ := by
  intro h
  induction h with
  | zero => intro n _ _ _ _ _ t; cases t
  | succ h ih =>
    intro n follow stable k w le t need room
    have whole : Written g n := t.weaken le
    have stay : Needs g (k+(h+1)) w ∧ Written g n := ⟨need.weaken (Nat.le_add_right _ _),whole⟩
    rw [«structure».gain.Facts.fixed_route_loop.eq_def]
    split
    case isFalse => exact returns rfl stay
    refine via _ (v.expr whole) (fun e read => ?_)
    cases eq : e.term
    case Dot r word y o c =>
      have down := receiver_tall t read.1 eq
      cases o with
      | some _ => exact returns rfl stay
      | none =>
        dsimp only
        refine via _ (truly (site_runs s n)) (fun o1 _ => ?_)
        refine via (fun _ : Bool => True) (by choices) (fun b _ => ?_)
        refine via (fun z : Bool × Option graph.Member =>
          ∀ m, z.2 = some m → m.val < g.members.val.length) ?_ ?_
        · split
          · have under : Written g r := down.weaken (by omega)
            refine via _ (truly (reference_runs v.held under)) (fun q _ => ?_)
            cases q.open
            case Provider i =>
              dsimp only
              refine via _ (v.exported i word) (fun o low => ?_)
              exact returns rfl low
            all_goals exact returns rfl (by simp)
          · refine via _ (reference_runs v.held whole) (fun q ok => ?_)
            have routed := ok.2.route
            cases way : q.route
            case Declared m =>
              rw [way] at routed
              refine returns rfl fun y hit => ?_
              cases Option.some.inj hit
              exact routed
            all_goals exact returns rfl (by simp)
        rintro ⟨stable1,selected⟩ low
        simp only [uncurry_apply_pair]
        refine via (fun z : alloc.vec.Vec «structure».gain.Check × Bool => Needs g (k+1) z.1) ?_ ?_
        · cases selected with
          | none => exact returns rfl (need.weaken (Nat.le_succ k))
          | some m =>
            dsimp only
            refine via _ (v.property (low m rfl)) (fun q inside => ?_)
            refine via _ (body_runs v.toSight inside follow need (by omega)) ?_
            rintro ⟨b,z⟩ ok
            exact returns rfl ok
        rintro ⟨z,stable2⟩ more
        simp only [uncurry_apply_pair]
        refine via _ (v.plain h r (by omega) down) (fun a lower => ?_)
        obtain ⟨y,run,ok,deep⟩ := finishes (ih a false stable2 (by omega) lower more (by omega))
        exact returns run ⟨ok.weaken (by omega),deep⟩
    all_goals exact returns rfl stay

/-- One path adds at most 1328 questions to the known ones. -/
theorem paths (v : Detector g p s f) (one : site.val < g.bodies.val.length)
    (at_ : Written g n) (chase : Bool) (h : Needs g k w) (room : k + 1328 ≤ Usize.max) :
    «structure».gain.Facts.fixed_route f p s site n chase w ⦃ z => Needs g (k+1328) z.2 ⦄ := by
  unfold «structure».gain.Facts.fixed_route
  refine via _ (v.plain 1024 n le_rfl at_) (fun a low => ?_)
  refine via _ (route_loop v 1024 a chase true le_rfl low h (by omega)) ?_
  rintro ⟨z,a1,follow,stable⟩ ⟨need,deep⟩
  simp only [uncurry_apply_pair]
  have stay := need.weaken (show k + 1024 ≤ k + 1328 by omega)
  split
  case isFalse => exact returns rfl stay
  refine via _ (v.expr deep) (fun e read => ?_)
  cases eq : e.term
  case Read word =>
    have spelled : word.val < g.names.words.val.length := by
      have := read.2
      rwa [eq] at this
    obtain ⟨y,run,ok⟩ := finishes (head_runs v one deep word spelled follow need (by omega))
    exact returns run (ok.weaken (by omega))
  case Block i =>
    have low : i.val < g.bodies.val.length := by
      have := read.2
      rwa [eq] at this
    obtain ⟨y,run,ok⟩ := finishes (body_runs v.toSight low follow need (by omega))
    exact returns run (ok.weaken (by omega))
  all_goals exact returns rfl stay

end RustM4.Configured.SourceGaining
