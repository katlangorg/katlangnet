import Proofs.M4.SourceScheduleHandles
import Proofs.M4.SourceScheduledReportsHandle
import Proofs.M4.SourceScheduledResolutionVerdict

/-! The question whether the source of a fault stays as it is. It follows a
written path of the loaded program, and reads the rewritten one. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution
open katlang_kernel.«structure».deferred (View Place Shape Question)

local infixl:65 (priority := high) " + " => HAdd.hAdd

/-- The loaded program `g` beside the rewritten program `p`. -/
structure Sight (g p : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) : Prop where
  ground : Ground g s 302
  held : Held g f
  nodes : g.nodes.val <+: p.nodes.val
  same : Access.Placement.Stable g p
  small : g.bodies.val.length < Usize.max
  owners : ∀ m ∈ g.members.val, m.owner.val < g.bodies.val.length
  handles : Schedule.Handles p
  directive : f.prelude.directive.val < g.members.val.length
  entrances : ∀ l ∈ s.levels.val, ∀ m, l.ingress = some (.Member m) → m.val < g.members.val.length
  rows : ∀ (i : graph.Instance) l, s.levels.val[i.val]? = some l →
    ((∃ m, l.ingress = some (.Member m)) ∨
      ∀ a, g.bodies.val[i.val]? = some a → a.properties.val = []) →
    ∀ r ∈ l.written.val, Written g r.value

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {site i : graph.Instance}
  {n : graph.Node} {x : Place}

theorem Sight.wide (v : Sight g p s f) {k : Nat} (h : Tall g k n) : Tall p k n :=
  taller v.nodes v.same.names v.same.fixed.length h

theorem Sight.body (v : Sight g p s f) (low : i.val < g.bodies.val.length) :
    graph.Graph.body p i ⦃ _ => True ⦄ := by
  have read := List.getElem?_eq_getElem (v.same.fixed.length ▸ low : i.val < p.bodies.val.length)
  exact returns ((Admit.body_iff ..).mpr read) trivial

private theorem around {k : Nat} {o : Option graph.Instance} (up : Climb s k o) :
    ∀ t : scope.Index Unit, Aligned t → t.entries.val.length + k ≤ Usize.max →
      «structure».deferred.held_loop0 o s t ⦃ u => Aligned u ⦄ := by
  induction up with
  | top =>
    intro t ok _
    rw [«structure».deferred.held_loop0.eq_def]
    exact returns rfl ok
  | @up j i l read rest ih =>
    intro t ok room
    have here := (SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read
    rw [«structure».deferred.held_loop0.eq_def]
    simp only [here,bind_ok]
    split
    · obtain ⟨fresh,u,put,good,_,size⟩ := Ownership.insert ok i 0#usize () (by omega)
      simp only [put,bind_ok,uncurry_apply_pair,here]
      apply ih u good
      split at size
      · rw [size.1,List.length_append,List.length_singleton]
        omega
      · subst size
        omega
    · simp only [bind_ok,uncurry_apply_pair,here]
      exact ih t ok (by omega)

private theorem within (v : Sight g p s f) {t : scope.Index Unit} (ok : Aligned t) {k : Nat}
    {o : Option graph.Instance} (up : Climb s k o) : ∀ b : Bool,
      «structure».deferred.held_loop1 o p s t b ⦃ _ => True ⦄ := by
  induction up with
  | top =>
    intro b
    rw [«structure».deferred.held_loop1.eq_def]
    exact returns rfl trivial
  | @up j i l read rest ih =>
    intro b
    have low := Climb.inside v.ground (.up read rest)
    rw [«structure».deferred.held_loop1.eq_def]
    dsimp only
    refine via _ (truly (index_runs ok i 0#usize)) (fun o _ => ?_)
    split
    · exact returns rfl trivial
    refine via _ (v.body low) (fun a _ => ?_)
    split
    · exact returns rfl trivial
    simp only [(SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read,bind_ok]
    exact ih true

private theorem held_place (v : Sight g p s f) (one : site.val < g.bodies.val.length)
    (two : i.val < g.bodies.val.length) :
    «structure».deferred.held p s site i ⦃ _b => True ⦄ := by
  have wide : 1025 ≤ Usize.max := small_max
  obtain ⟨t,new,good,none⟩ := Ownership.empty Unit
  unfold «structure».deferred.held
  refine via _ (level_runs v.ground two) (fun l _ => ?_)
  split
  · exact returns rfl trivial
  rw [new,bind_ok]
  refine via _ (around (v.ground.climb site one) t good (by simp [none]; omega)) (fun u ok => ?_)
  exact within v ok (v.ground.climb i two) false

theorem signed (v : Sight g p s f) (one : site.val < g.bodies.val.length) (at_ : Sits g x) :
    «structure».deferred.signature p s site x ⦃ _b => True ⦄ := by
  unfold «structure».deferred.signature
  refine via _ (v.body at_.1) (fun a _ => ?_)
  refine via (fun _ : Bool => True) (by choices) (fun b _ => ?_)
  split
  · exact returns rfl trivial
  refine via _ (level_runs v.ground at_.1) (fun l _ => ?_)
  split
  · refine via _ (held_place v one at_.2) (fun _ _ => returns rfl trivial)
  · choices

theorem unbraced_body (v : Sight g p s f) (low : i.val < g.bodies.val.length) :
    «structure».unbraced p i
      ⦃ b => b = true → ∀ a, g.bodies.val[i.val]? = some a → a.properties.val = [] ⦄ := by
  rcases body_same v.same i with ⟨a,b,one,two,fields⟩ | ⟨one,_⟩
  case inr =>
    simp [(Admit.body_iff ..).mpr (List.getElem?_eq_getElem low)] at one
  have props := congrArg graph.Algorithm.properties fields
  change b.properties = a.properties at props
  have mem := List.mem_of_getElem? ((Admit.body_iff ..).mp two)
  have read := (Admit.body_iff ..).mp one
  unfold «structure».unbraced
  rw [two,bind_ok]
  split
  · exact returns rfl (by simp)
  dsimp only
  split
  case isFalse => exact returns rfl (by simp)
  refine via (fun c => c = true → a.properties.val = []) ?_ (fun c ok => ?_)
  · refine returns rfl fun empty => ?_
    rw [← props]
    simpa [alloc.vec.Vec.is_empty,alloc.vec.Vec.length] using empty
  split
  · next yes =>
    have inside : b.opens.val < p.rows.val.length := (v.handles.bodies b mem).1
    have row := List.getElem?_eq_getElem inside
    rw [show graph.Graph.bundle_items p b.opens = .ok (alloc.vec.Vec.deref p.rows.val[b.opens.val]) by
      simp [graph.Graph.bundle_items,fetch,deref_val,row],bind_ok]
    refine returns rfl fun _ a' hit => ?_
    cases Option.some.inj (read.symm.trans hit)
    exact ok yes
  · exact returns rfl (by simp)

theorem Sight.plain (v : Sight g p s f) : ∀ h (n : graph.Node), h ≤ 1024 → Tall g h n →
    «structure».plain p n ⦃ m => Tall g h m ⦄ := by
  unfold «structure».plain
  intro h
  induction h with
  | zero => intro n _ t; cases t
  | succ h ih =>
    intro n le t
    have whole := t
    obtain ⟨e,read,_⟩ := t.sound le
    rw [«structure».plain_loop.eq_def,(Admit.expr_iff ..).mpr (ahead v.nodes read),bind_ok]
    cases t with
    | intro read' grace _ _ _ _ =>
      cases Option.some.inj (read.symm.trans read')
      cases eq : e.term
      case Grace m a b =>
        obtain ⟨z,run,ok⟩ := finishes (ih m (by omega) (grace m a b eq))
        exact returns run (ok.weaken (Nat.le_succ h))
      all_goals exact returns rfl whole

private theorem head_from (v : Sight g p s f) : ∀ h (n : graph.Node), h ≤ 1024 → Tall g h n →
    «structure».queries.head_loop p true n ⦃ m => Written g m ⦄ := by
  intro h
  induction h with
  | zero => intro n _ t; cases t
  | succ h ih =>
    intro n le t
    have whole : Written g n := t.weaken le
    obtain ⟨e,read,_⟩ := whole.sound
    rw [«structure».queries.head_loop.eq_def,(Admit.expr_iff ..).mpr (ahead v.nodes read),bind_ok]
    cases eq : e.term
    case Dot r k y o c =>
      have down := receiver_tall t read eq
      cases o with
      | some _ => exact returns rfl whole
      | none =>
        dsimp only
        rw [ite_eq_left rfl]
        refine via _ (v.plain h r (by omega) down) (fun a low => ?_)
        exact ih a (by omega) low
    all_goals exact returns rfl whole

/-- The head of a written path, read from the rewritten program. -/
theorem Sight.head (v : Sight g p s f) (at_ : Written g n) :
    «structure».queries.path_head p n ⦃ m => Written g m ⦄ := by
  unfold «structure».queries.path_head «structure».queries.head
  refine via (fun m => Written g m) ?_ (fun m ok => head_from v 1024 m le_rfl ok)
  exact v.plain 1024 n le_rfl at_

/-- Whether every open from a level outwards is fixed. -/
theorem Sight.opened (v : Sight g p s f) (one : i.val < g.bodies.val.length)
    (through : Option graph.Instance) :
    scope.deferred.Scopes.fixed_opened s i through ⦃ _ => True ⦄ := by
  have climb : ∀ {k : Nat} {o : Option graph.Instance}, Climb s k o →
      scope.deferred.Scopes.fixed_opened_loop o s through ⦃ _ => True ⦄ := by
    intro k o up
    induction up with
    | top =>
      rw [scope.deferred.Scopes.fixed_opened_loop.eq_def]
      exact returns rfl trivial
    | @up j i l read rest ih =>
      rw [scope.deferred.Scopes.fixed_opened_loop.eq_def]
      dsimp only
      rw [(SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read,bind_ok]
      split
      · exact returns rfl trivial
      split
      · exact returns rfl trivial
      cases through with
      | none => exact ih
      | some limit =>
        dsimp only
        split
        · exact returns rfl trivial
        · exact ih
  exact climb (v.ground.climb i one)

private theorem shaped (v : Sight g p s f) (one : site.val < g.bodies.val.length) (at_ : Sits g x)
    (view : View) (early : view ≠ .Completed) :
    «structure».deferred.Facts.shape f p s site x view ⦃ _b => True ⦄ := by
  unfold «structure».deferred.Facts.shape
  refine via _ (v.body at_.1) (fun a _ => ?_)
  cases view
  case Completed => exact absurd rfl early
  all_goals
    simp only [bind_ok,Bool.false_eq_true,↓reduceIte]
    refine via _ (lone_runs v.held at_.1) (fun o ok => ?_)
    split
    · exact returns rfl trivial
    refine via _ (unbraced_body v at_.1) (fun b plain => ?_)
    split
    case isFalse => exact returns rfl trivial
    next yes =>
    simp only [uncurry_apply_pair]
    rcases o with _ | n
    · exact returns rfl trivial
    have low := ok n rfl
    dsimp only
    try
      refine via _ (truly (summary_runs v.held at_.1)) (fun sm _ => ?_)
      refine via _ (v.head low) (fun hd deep => ?_)
      refine via _ (truly (reference_runs v.held deep)) (fun r _ => ?_)
      refine via (fun _ => True) (by
        unfold «structure».deferred.calculation_receiver «structure».deferred.input_receiver
          «structure».deferred.own_calculation
        choices) (fun o1 _ => ?_)
      rcases o1 with _ | shape
      case some =>
        dsimp only
        refine via _ (signed v one at_) (fun b _ => ?_)
        split
        · refine via _ (v.opened at_.1 none) (fun b _ => ?_)
          split <;> exact returns rfl trivial
        · exact returns rfl trivial
      dsimp only
    refine via (fun m => Written g m) ?_ (fun path way => ?_)
    · refine via _ (level_runs v.ground at_.1) (fun l level => ?_)
      simp only [fetch,deref_val,bind_ok]
      cases first : l.written.val[(0#usize : Usize).val]? with
      | none => exact returns rfl low
      | some r =>
        exact returns rfl (v.rows _ l level.1 (.inr (plain yes)) r (List.mem_of_getElem? first))
    refine via _ (truly (expr_runs (v.wide low))) (fun e _ => ?_)
    refine via (fun _ : Bool => True) (by unfold «structure».referring; choices) (fun b _ => ?_)
    split
    case isFalse => exact returns rfl trivial
    refine via _ (static_runs (v.wide way)) (fun b _ => ?_)
    split
    · exact returns rfl trivial
    refine via _ (algorithm_runs (v.wide low)) (fun b _ => ?_)
    split
    · exact returns rfl trivial
    refine via _ (signed v one at_) (fun b _ => ?_)
    split <;> exact returns rfl trivial

private theorem member_read (v : Sight g p s f) {m : graph.Member}
    (low : m.val < g.members.val.length) : p.members.val[m.val]? = some g.members.val[m.val] := by
  rw [v.same.members]
  exact List.getElem?_eq_getElem low

theorem placed (v : Sight g p s f) {m : graph.Member} (low : m.val < g.members.val.length) :
    «structure».deferred.Place.member p m ⦃ x => Sits g x ⦄ := by
  unfold «structure».deferred.Place.member
  rw [(Admit.property_iff ..).mpr (member_read v low),bind_ok]
  exact returns rfl ⟨v.ground.members _ (List.getElem_mem low),v.owners _ (List.getElem_mem low)⟩

theorem directive_of (handles : Schedule.Handles p) (w : graph.Name)
    (low : n.val < p.nodes.val.length) : modules.directive p w n ⦃ _ => True ⦄ := by
  unfold modules.directive
  refine via _ (SourceScheduledChecks.stored_runs low) fun e get => ?_
  have term := handles.terms e (List.mem_of_getElem? get)
  cases eq : e.term
  case Call c args =>
    rw [eq] at term
    have low : c.val < p.nodes.val.length := by
      cases term with
      | ordinary t => exact t.1
    dsimp only
    refine via _ (truly (SourceScheduledChecks.stored_runs low)) fun e1 _ => ?_
    choices
  all_goals exact returns rfl trivial

private theorem holder_of (v : Sight g p s f) {m : graph.Member} (low : m.val < g.members.val.length)
    (w : graph.Name) : modules.discover.holder p m w ⦃ _ => True ⦄ := by
  have inside : (g.members.val[m.val]).body.val < p.bodies.val.length := by
    rw [v.same.fixed.length]
    exact v.ground.members _ (List.getElem_mem low)
  have ok := v.handles.bodies _ (List.getElem_mem inside)
  unfold modules.discover.holder
  rw [(Admit.property_iff ..).mpr (member_read v low),bind_ok]
  unfold modules.discover.holding
  rw [(Admit.body_iff ..).mpr (List.getElem?_eq_getElem inside),bind_ok]
  refine via (fun _ : Bool => True) (by choices) (fun b _ => ?_)
  split
  case isFalse => exact returns rfl trivial
  dsimp only
  split
  case isFalse => exact returns rfl trivial
  refine via _ (SourceScheduledChecks.items_runs ok.2.2.1) fun ps _ => ?_
  refine via (fun _ : Bool => True) (returns rfl trivial) (fun b _ => ?_)
  split
  case isFalse => exact returns rfl trivial
  refine via _ (SourceScheduledChecks.bundle_runs ok.1) fun ps _ => ?_
  refine via (fun _ : Bool => True) (returns rfl trivial) (fun b _ => ?_)
  split
  case isFalse => exact returns rfl trivial
  refine via (fun _ : Bool => True) (returns rfl trivial) (fun b _ => ?_)
  split
  case isFalse => exact returns rfl trivial
  refine via _ (SourceScheduledChecks.only_runs ok.2.1) (fun o mem => ?_)
  cases o with
  | none => exact returns rfl trivial
  | some n =>
    dsimp only
    obtain ⟨r,read,hit⟩ := mem n rfl
    refine via _ (directive_of v.handles w (v.handles.rows r (List.mem_of_getElem? read) n hit)) (fun _ _ => ?_)
    split <;> exact returns rfl trivial

theorem Sight.loads (v : Sight g p s f) (low : i.val < g.bodies.val.length)
    (view : View) (early : view ≠ .Completed) :
    «structure».deferred.Facts.loads f p s i view ⦃ _ => True ⦄ := by
  unfold «structure».deferred.Facts.loads
  refine via _ (level_runs v.ground low) (fun l ok => ?_)
  rw [(Admit.property_iff ..).mpr (member_read v v.directive),bind_ok]
  refine via (fun b : Bool => b = true → ∃ m, l.ingress = some (.Member m)) ?_ (fun found named => ?_)
  · cases way : l.ingress with
    | none => exact returns rfl (by simp)
    | some j =>
      cases j
      case Member m =>
        obtain ⟨b,run,_⟩ := finishes (holder_of v (v.entrances l (List.mem_of_getElem? ok.1) m way)
          (g.members.val[f.prelude.directive.val]'v.directive).name)
        exact returns run fun _ => ⟨m,rfl⟩
      all_goals exact returns rfl (by simp)
  · cases view
    case Completed => exact absurd rfl early
    case Detected =>
      simp only [bind_ok,Bool.false_eq_true,↓reduceIte]
      exact returns rfl trivial
    all_goals
      simp only [bind_ok,↓reduceIte,fetch,deref_val]
      cases first : l.written.val[(0#usize : Usize).val]? with
      | none => exact returns rfl trivial
      | some r =>
        dsimp only
        split
        · next yes =>
          have deep := v.rows i l ok.1 (.inl (named yes)) r (List.mem_of_getElem? first)
          obtain ⟨_,stored,_⟩ := (show SourceScheduledSettlement.Written p r.value from v.wide deep).sound
          refine via _ (directive_of v.handles _ (List.getElem?_eq_some_iff.mp stored).choose) (fun _ _ => ?_)
          exact returns rfl trivial
        · exact returns rfl trivial

private theorem chased (v : Sight g p s f) (one : site.val < g.bodies.val.length) (unused : Bool)
    (view : View) (early : view ≠ .Completed) :
    ∀ r (x : Place) (t : scope.Index Unit) (vs : List Nat), Sits g x → Seen g t vs →
      g.bodies.val.length < vs.length + r →
      «structure».deferred.Facts.written_loop f p s site unused view x t
        ⦃ o => ∀ y, o = some y → Sits g y ⦄ := by
  intro r
  induction r with
  | zero =>
    intro x t vs _ seen less
    have := seen.few
    omega
  | succ r ih =>
    intro x t vs at_ seen less
    have quiet : WP.spec (.ok none : Result (Option Place))
        (fun o => ∀ y, o = some y → Sits g y) := returns rfl (by simp)
    have few := seen.few
    have small := v.small
    -- One more body and the member that its lone row names.
    have next : WP.spec (do
        let (b,u) ← scope.Index.insert t x.body 0#usize ()
        if b then do
          let o ← «structure».queries.Facts.lone f x.body
          match o with
          | none => .ok none
          | some head => do
            let r ← «structure».Facts.reference f head
            match r.resolution with
            | .Unused => .ok none
            | .Pending => .ok none
            | .Present => .ok none
            | .Missing => .ok none
            | .Parameter _ => .ok none
            | .Direct m =>
              if m = f.prelude.directive then .ok none
              else do
                let y ← «structure».deferred.Place.member p m
                «structure».deferred.Facts.written_loop f p s site unused view y u
            | .Opened _ _ => .ok none
            | .Ambiguous _ => .ok none
        else .ok none) (fun o => ∀ y, o = some y → Sits g y) := by
      obtain ⟨fresh,u,put,good,new,grown⟩ := Ownership.insert seen.good x.body 0#usize ()
        (by have := seen.size; omega)
      rw [put,bind_ok]
      cases fresh with
      | false => exact quiet
      | true =>
        simp only [↓reduceIte] at grown ⊢
        have absent := new.mp rfl
        have more : Seen g u (x.body.val :: vs) := by
          refine ⟨good,?_,List.nodup_cons.mpr ⟨?_,seen.once⟩,?_,?_⟩
          · simp [grown.1,seen.size]
          · intro hit
            obtain ⟨i,y,eq,entry⟩ := seen.known _ hit
            cases UScalar.eq_of_val_eq eq
            exact absent ⟨y,entry⟩
          · intro v hit
            rcases List.mem_cons.mp hit with rfl | old
            · exact at_.1
            · exact seen.low v old
          · intro v hit
            rcases List.mem_cons.mp hit with rfl | old
            · exact ⟨x.body,(),rfl,(grown.2 ..).mpr (.inr ⟨rfl,rfl,trivial⟩)⟩
            · obtain ⟨i,y,eq,entry⟩ := seen.known v old
              exact ⟨i,y,eq,(grown.2 ..).mpr (.inl entry)⟩
        refine via _ (lone_runs v.held at_.1) (fun o ok => ?_)
        cases o with
        | none => exact quiet
        | some head =>
          refine via _ (reference_runs v.held (ok head rfl)) (fun r ok => ?_)
          have picked := ok.2.resolution
          cases way : r.resolution
          case Direct m =>
            rw [way] at picked
            dsimp only
            split
            · exact quiet
            refine via _ (placed v picked) (fun y sits => ?_)
            exact ih y u _ sits more (by simp only [List.length_cons]; omega)
          all_goals exact quiet
    rw [«structure».deferred.Facts.written_loop.eq_def]
    refine via _ (v.body at_.1) (fun a _ => ?_)
    dsimp only
    split
    · exact quiet
    refine via _ (v.loads at_.1 view early) (fun b _ => ?_)
    split
    · exact quiet
    refine via _ (shaped v one at_ view early) (fun z _ => ?_)
    cases z with
    | Own => exact returns rfl fun y hit => Option.some.inj hit ▸ at_
    | Undecided => exact quiet
    | Reference =>
      dsimp only
      split
      · exact next
      · refine via _ (held_place v one at_.2) (fun b _ => ?_)
        split
        · exact quiet
        · exact next

theorem written_of (v : Sight g p s f) (one : site.val < g.bodies.val.length) (unused : Bool)
    (at_ : Sits g x) (view : View) (early : view ≠ .Completed) :
    «structure».deferred.Facts.written f p s site x unused view
      ⦃ o => ∀ y, o = some y → Sits g y ⦄ := by
  obtain ⟨t,new,good,none⟩ := Ownership.empty Unit
  unfold «structure».deferred.Facts.written
  rw [new,bind_ok]
  exact chased v one unused view early (g.bodies.val.length+1) x t [] at_
    ⟨good,by simp [none],List.nodup_nil,by simp,by simp⟩ (by simp)

end RustM4.Configured.SourceScheduledReports
