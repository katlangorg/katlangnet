import Proofs.M4.SourceScheduledReportsReason

/-! The reports of detection about one expression. They read the program after
the rewrite, the places of its expressions and the settled facts, and each of
them adds at most one problem. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution

local infixl:65 (priority := high) " + " => HAdd.hAdd

/-- What the settlement records beside the facts that its own passes read. -/
structure Recorded (g : graph.Graph) (f : «structure».Facts) : Prop where
  levels : ∀ r ∈ f.references.val, Stands g r.resolution
  heads : ∀ r ∈ f.references.val, ∀ n, r.open = .Parameter n → n.val < g.nodes.val.length
  detected : ∀ x ∈ f.summaries.val, ∀ n ∈ x.detected.val, n.val < g.nodes.val.length

/-- What the detection reports read. -/
structure Board (g p : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (u : overlay.Map) : Prop
    extends Detector g p s f where
  recorded : Recorded g f
  named : SourceScheduledSettlement.Reads g
  places : u.places.val.length = p.nodes.val.length
  targets : ∀ y ∈ u.places.val,
    y.detected.val < p.nodes.val.length ∧ y.rewritten.val < p.nodes.val.length
  sited : ∀ (n : Nat) r, s.sites.val[n]? = some (some r) → r.owner.val < g.bodies.val.length

variable {clock : budget.Meter}

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {u : overlay.Map}
  {i : graph.Instance} {n m : graph.Node} {Fit : «structure».gain.Gains → Prop}
  {x : «structure».gain.Gains}

theorem referred (h : Held g f) (low : n.val < g.nodes.val.length) :
    «structure».Facts.reference f n ⦃ r => r ∈ f.references.val ∧ Refers g r ⦄ := by
  have read := List.getElem?_eq_getElem (h.references ▸ low : n.val < f.references.val.length)
  exact returns (by simp [«structure».Facts.reference,fetch,deref_val,read])
    ⟨List.mem_of_getElem? read,h.refers _ (List.mem_of_getElem? read)⟩

theorem Board.site (b : Board g p s f u) (n : graph.Node) :
    scope.Scopes.site s n ⦃ o => ∀ r, o = some r → r.owner.val < g.bodies.val.length ⦄ := by
  obtain ⟨o,run,read⟩ := finishes (site_reads s n)
  refine returns run fun r hit => ?_
  subst hit
  refine b.sited n.val r ?_
  cases site : s.sites.val[n.val]? <;> simp_all

theorem Board.spot (b : Board g p s f u) (low : n.val < p.nodes.val.length) :
    overlay.Map.at u n ⦃ y =>
      y.detected.val < p.nodes.val.length ∧ y.rewritten.val < p.nodes.val.length ⦄ := by
  have read := List.getElem?_eq_getElem (b.places ▸ low : n.val < u.places.val.length)
  exact returns (by simp [overlay.Map.at,fetch,deref_val,read])
    (b.targets _ (List.mem_of_getElem? read))

theorem Board.output (b : Board g p s f u) (low : n.val < p.nodes.val.length) :
    overlay.Map.output u n ⦃ m => m.val < p.nodes.val.length ⦄ := by
  unfold overlay.Map.output
  refine via _ (b.spot low) (fun y ok => ?_)
  exact returns rfl ok.2

theorem Board.confirmed (b : Board g p s f u) (low : n.val < p.nodes.val.length) :
    reports.detection.confirmed u n ⦃ _ => True ⦄ := by
  unfold reports.detection.confirmed
  refine via _ (b.spot low) (fun y ok => ?_)
  refine via _ (b.spot ok.1) (fun z _ => ?_)
  exact returns rfl trivial

/-- The route of a path step in the detected view. -/
theorem Board.way (b : Board g p s f u) (low : n.val < g.nodes.val.length) :
    reports.detection.route u f n ⦃ _ => True ⦄ := by
  have wide := low.trans_le b.nodes.length_le
  unfold reports.detection.route
  refine via _ (b.spot wide) (fun y ok => ?_)
  refine via _ (b.output ok.1) (fun m inside => ?_)
  refine via _ (b.spot inside) (fun z _ => ?_)
  refine via _ (b.confirmed wide) (fun c _ => ?_)
  split
  · choices
  refine via (fun _ => True) (by choices) ?_
  rintro ⟨stamp,c⟩ _
  simp only [uncurry_apply_pair]
  split
  · refine via _ (truly (referred b.held low)) (fun r _ => ?_)
    exact returns rfl trivial
  · exact returns rfl trivial

theorem Board.participates (b : Board g p s f u) (o : Option graph.Node)
    (at_ : ∀ n, o = some n → SourceScheduledResolution.Whole g n) :
    reports.detection.participates u f o ⦃ _ => True ⦄ := by
  unfold reports.detection.participates
  cases o with
  | none => exact returns rfl trivial
  | some n =>
    dsimp only
    refine via _ (b.way (at_ n rfl).written.low) (fun r _ => ?_)
    choices

/-- The path step whose miss selects an expression. -/
theorem Detector.edge (v : Detector g p s f) (n : graph.Node) :
    reports.detection.edge p s f n ⦃ o =>
      ∀ m, o = some m → SourceScheduledResolution.Whole g m ⦄ := by
  unfold reports.detection.edge
  refine via _ (v.guard n) (fun o whole => ?_)
  cases o with
  | none => exact returns rfl (by simp)
  | some m =>
    dsimp only
    refine via _ (truly (referred v.held (whole m rfl).written.low)) (fun r _ => ?_)
    split
    · exact returns rfl (by simp)
    · exact returns rfl whole

theorem Sight.tells (_ : Sight g p s f) (low : n.val < p.nodes.val.length) (o : reports.Reports)
    (issue : reports.detection.Issue) :
    reports.detection.Reports.detect o p n issue ⦃ t => t.imports = o.imports ⦄ := by
  unfold reports.detection.Reports.detect
  rw [(Admit.expr_iff ..).mpr (List.getElem?_eq_getElem low),bind_ok]
  exact noted _ _ _ _

/-- The report about one name. -/
theorem Board.reads (b : Board g p s f u) (e : Settling g p s f clock Fit) (fit : Fit x)
    (at_ : Written g n) (o : reports.Reports) :
    reports.detection.read p s f u n o x ⦃ z => z.1.imports = o.imports ∧ Fit z.2 ⦄ := by
  have low := at_.low.trans_le b.nodes.length_le
  unfold reports.detection.read
  refine via _ (b.expr at_) (fun e1 read => ?_)
  cases eq : e1.term
  case Read word =>
    have spelled : word.val < g.names.words.val.length := by
      have := read.2
      rwa [eq] at this
    dsimp only
    refine via _ (b.site n) (fun o1 home => ?_)
    cases o1 with
    | none => exact returns rfl ⟨rfl,fit⟩
    | some r =>
      have one := home r rfl
      dsimp only
      refine via _ (b.edge n) (fun dot whole => ?_)
      refine via _ (b.participates dot whole) (fun c _ => ?_)
      split
      case isFalse => exact returns rfl ⟨rfl,fit⟩
      refine via _ (referred b.held at_.low) (fun y ok => ?_)
      cases way : y.resolution
      case Direct m =>
        dsimp only
        split
        case isFalse => exact returns rfl ⟨rfl,fit⟩
        refine via (fun _ : Bool => True) (by choices) (fun c _ => ?_)
        split
        · exact returns rfl ⟨rfl,fit⟩
        refine via _ (b.missed one dot whole) (fun c _ => ?_)
        split
        · refine via _ (b.tells low o _) (fun o1 same => ?_)
          exact returns rfl ⟨same,fit⟩
        · exact returns rfl ⟨rfl,fit⟩
      case Ambiguous level =>
        have stands := b.recorded.levels y ok.1
        rw [way] at stands
        dsimp only
        refine via _ (b.settled e fit one word spelled (some level) (fun l eq => by cases eq; exact stands)) ?_
        rintro ⟨c,x1⟩ fit1
        simp only [uncurry_apply_pair]
        split
        case isFalse => exact returns rfl ⟨rfl,fit1⟩
        refine via _ (b.missed one dot whole) (fun c _ => ?_)
        split
        · refine via _ (b.tells low o _) (fun o1 same => ?_)
          exact returns rfl ⟨same,fit1⟩
        · exact returns rfl ⟨rfl,fit1⟩
      all_goals exact returns rfl ⟨rfl,fit⟩
  all_goals exact returns rfl ⟨rfl,fit⟩

theorem Board.supplied (b : Board g p s f u) (at_ : Written g n) :
    reports.detection.fixed_parameter p s f n ⦃ _ => True ⦄ := by
  unfold reports.detection.fixed_parameter
  refine via _ (truly (b.expr at_)) (fun e1 _ => ?_)
  refine via (fun _ : Bool => True) (by choices) (fun c _ => ?_)
  split
  case isFalse => exact returns rfl trivial
  refine via _ (referred b.held at_.low) (fun y ok => ?_)
  cases way : y.resolution
  case Parameter i =>
    have stands := b.recorded.levels y ok.1
    rw [way] at stands
    dsimp only
    refine via _ (b.binding stands) (fun c _ => ?_)
    choices
  all_goals exact returns rfl trivial

theorem infers_runs (h : Held g f) (one : i.val < g.bodies.val.length) (word : graph.Name) :
    «structure».Facts.infers f i word ⦃ _ => True ⦄ := by
  unfold «structure».Facts.infers
  refine via _ (truly (summary_runs h one)) (fun y _ => ?_)
  refine via _ (iter_runs y.inputs) (fun it rest => ?_)
  generalize y.inputs.val = xs at rest
  generalize false = found
  induction xs generalizing it found with
  | nil =>
    rw [«structure».Facts.infers_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl trivial
  | cons a xs ih =>
    obtain ⟨next,get,later⟩ := RustM2.more rest
    rw [«structure».Facts.infers_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    split
    · exact ih next later true
    · exact ih next later _

end RustM4.Configured.SourceScheduledReports
