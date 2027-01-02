import Proofs.M4.SourceScheduledReportsFault
import Proofs.M4.SourceScheduledResolutionLead
import Proofs.M4.SourceScheduledSettlementOffers

/-! Whether a pending module can change an enclosing parameter list.
The evidence starts from the actual operation meter. The queries below
preserve the predicate supplied for that run. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution
open katlang_kernel.«structure».deferred (View Place Shape Question)
open SourceScheduledChecks (stored_runs)

local infixl:65 (priority := high) " + " => HAdd.hAdd

/-- The level that a resolution names is stored. -/
def Stands (g : graph.Graph) (r : «structure».Resolution) : Prop :=
  match r with
  | .Parameter i => i.val < g.bodies.val.length
  | .Opened i _ => i.val < g.bodies.val.length
  | .Ambiguous i => i.val < g.bodies.val.length
  | _ => True

/-- What the detection reports read beside the settled facts. -/
structure Detector (g p : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) : Prop
    extends Sight g p s f where
  deep : Deep g s
  located : ∀ r ∈ f.references.val, Stands g r.resolution

/-- A question about a stored body and a stored name. One program has finitely
many of them. -/
def Asked (g : graph.Graph) : «structure».gain.Check → Prop
  | .Absent i k => i.val < g.bodies.val.length ∧ k.val < g.names.words.val.length
  | .Bound i k => i.val < g.bodies.val.length ∧ k.val < g.names.words.val.length
  | .Row i => i.val < g.bodies.val.length
  | .Supplied i k => i.val < g.bodies.val.length ∧ k.val < g.names.words.val.length

/-- The evidence answers every question about stored bodies and names and can
answer the next one. -/
structure Settling (g p : graph.Graph) (s : scope.Scopes) (f : «structure».Facts)
    (clock : budget.Meter) (Fit : «structure».gain.Gains → Prop) : Prop where
  new : ∀ x, «structure».gain.Gains.new clock = .ok x → Fit x
  free : ∀ x, Fit x → ∀ needs : Slice «structure».gain.Check, (∀ c ∈ needs.val, Asked g c) →
    ∃ b e u, «structure».gain.Evidence.settle x.free p s f x.uses false needs = .ok (b,e,u) ∧
      Fit {x with free := e, uses := u}
  behind : ∀ x, Fit x → ∀ needs : Slice «structure».gain.Check, (∀ c ∈ needs.val, Asked g c) →
    ∃ b e u, «structure».gain.Evidence.settle x.behind p s f x.uses true needs = .ok (b,e,u) ∧
      Fit {x with behind := e, uses := u}

/-- At most `n` questions about stored bodies and names. -/
def Needs (g : graph.Graph) (n : Nat) (v : alloc.vec.Vec «structure».gain.Check) : Prop :=
  (∀ c ∈ v.val, Asked g c) ∧ v.val.length ≤ n

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {site i : graph.Instance}
  {n : graph.Node} {Fit : «structure».gain.Gains → Prop} {x : «structure».gain.Gains}
  {w : alloc.vec.Vec «structure».gain.Check} {k : Nat}

theorem Needs.new (g : graph.Graph) : Needs g 0 (alloc.vec.Vec.new «structure».gain.Check) := by
  constructor <;> simp

theorem Needs.weaken (h : Needs g k w) {j : Nat} (le : k ≤ j) : Needs g j w := ⟨h.1,h.2.trans le⟩

theorem Needs.push (h : Needs g k w) (room : k < Usize.max) {c : «structure».gain.Check}
    (ok : Asked g c) : alloc.vec.Vec.push w c ⦃ z => Needs g (k+1) z ⦄ := by
  have len := h.2
  obtain ⟨z,run,eq⟩ := RustM2.push w c (by omega)
  refine returns run ⟨?_,?_⟩
  · intro y hit
    rw [eq] at hit
    rcases List.mem_append.mp hit with old | new
    · exact h.1 y old
    · rw [List.mem_singleton.mp new]
      exact ok
  · rw [eq,List.length_append,List.length_singleton]
    omega

theorem Needs.asked (h : Needs g k w) : ∀ c ∈ (alloc.vec.Vec.deref w).val, Asked g c := by
  rw [deref_val]
  exact h.1

theorem Sight.expr (v : Sight g p s f) (at_ : Written g n) :
    graph.Graph.expr p n ⦃ e => g.nodes.val[n.val]? = some e ∧ Sound g e.term ⦄ := by
  obtain ⟨e,read,sound⟩ := at_.sound
  exact returns ((Admit.expr_iff ..).mpr (ahead v.nodes read)) ⟨read,sound⟩

/-- Whether a list is fixed. -/
theorem Sight.binding (v : Sight g p s f) (low : i.val < g.bodies.val.length) :
    scope.deferred.Scopes.fixed_binding s p i ⦃ _ => True ⦄ := by
  unfold scope.deferred.Scopes.fixed_binding
  refine via _ (level_runs v.ground low) (fun l _ => ?_)
  split
  · exact returns rfl trivial
  refine via _ (v.body low) fun a _ => ?_
  choices

theorem Sight.exported (v : Sight g p s f) (i : graph.Instance) (w : graph.Name) :
    «structure».Facts.public_member f p s i w
      ⦃ o => ∀ m, o = some m → m.val < g.members.val.length ⦄ := by
  have same : graph.Graph.property p = graph.Graph.property g := by
    funext m
    unfold graph.Graph.property
    rw [v.same.members]
  have run := exported_runs v.ground v.held i w
  unfold «structure».Facts.public_member at run ⊢
  rw [same]
  exact run

theorem Sight.property (v : Sight g p s f) {m : graph.Member} (low : m.val < g.members.val.length) :
    graph.Graph.property p m ⦃ q => q.body.val < g.bodies.val.length ⦄ := by
  have read : p.members.val[m.val]? = some g.members.val[m.val] := by
    rw [v.same.members]
    exact List.getElem?_eq_getElem low
  exact returns ((Admit.property_iff ..).mpr read) (v.ground.members _ (List.getElem_mem low))

theorem Sight.owning (v : Sight g p s f) (word : graph.Name)
    (spelled : word.val < g.names.words.val.length) {d : Nat} {o : Option graph.Instance}
    (up : Climb s d o) : ∀ {k w}, Needs g k w → k + d ≤ Usize.max →
      «structure».gain.Facts.owners f s o word w ⦃ z => Needs g (k+d) z ⦄ := by
  unfold «structure».gain.Facts.owners
  induction up with
  | top d =>
    intro k w h _
    rw [«structure».gain.Facts.owners_loop.eq_def]
    exact returns rfl (h.weaken (Nat.le_add_right _ _))
  | @up d i l read rest ih =>
    intro k w h room
    have low := Climb.inside v.ground (.up read rest)
    rw [«structure».gain.Facts.owners_loop.eq_def]
    dsimp only
    rw [(SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read,bind_ok]
    split
    · exact returns rfl (h.weaken (by omega))
    split
    · exact returns rfl (h.weaken (by omega))
    refine via _ (truly (index_runs v.held.candidates i word)) (fun o _ => ?_)
    split
    · refine via _ (h.push (by omega) (c := .Absent i word) ⟨low,spelled⟩) (fun z more => ?_)
      obtain ⟨y,run,ok⟩ := finishes (ih more (by omega))
      exact returns run (ok.weaken (by omega))
    · obtain ⟨y,run,ok⟩ := finishes (ih h (by omega))
      exact returns run (ok.weaken (by omega))

theorem Sight.outside (v : Sight g p s f) (low : i.val < g.bodies.val.length) {l}
    (read : s.levels.val[i.val]? = some l) : Climb s 302 l.parent := by
  cases v.ground.climb i low with
  | up read' rest =>
    cases Option.some.inj (read.symm.trans read')
    exact rest.weaken (by omega)

theorem Sight.module_read (v : Sight g p s f) (at_ : Written g n) (word : graph.Name) :
    modules.directive p word n ⦃ _ => True ⦄ := by
  obtain ⟨_,stored,_⟩ := (show SourceScheduledSettlement.Written p n from v.wide at_).sound
  exact directive_of v.handles _ (List.getElem?_eq_some_iff.mp stored).choose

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
          · refine via _ (truly (reference_runs v.held (show Written g r from down.weaken (by omega)))) (fun q _ => ?_)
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

/-- The path of a receiver asks about at most one body per step and about the
owners around its head. -/
theorem Detector.route (v : Detector g p s f) (one : site.val < g.bodies.val.length)
    (at_ : Written g n) (chase : Bool) :
    «structure».gain.Facts.fixed_route f p s site n chase (alloc.vec.Vec.new «structure».gain.Check)
      ⦃ z => Needs g 1328 z.2 ⦄ := by
  have cap : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  unfold «structure».gain.Facts.fixed_route
  refine via _ (v.plain 1024 n le_rfl at_) (fun a low => ?_)
  refine via _ (route_loop v 1024 a chase true le_rfl low (Needs.new g) (by omega)) ?_
  rintro ⟨z,a1,follow,stable⟩ ⟨need,deep⟩
  simp only [uncurry_apply_pair]
  have stay := need.weaken (show 0 + 1024 ≤ 1328 by omega)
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

end RustM4.Configured.SourceScheduledReports
