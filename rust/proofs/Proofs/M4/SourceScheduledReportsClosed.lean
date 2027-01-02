import Proofs.M4.SourceScheduledReportsMarker

/-! The reports of detection about one body: its open targets and the names
that nothing declares. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution
open scoped SourceScheduledChecks

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {clock : budget.Meter}

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {u : overlay.Map}
  {i : graph.Instance} {n m : graph.Node} {Fit : «structure».gain.Gains → Prop}
  {x : «structure».gain.Gains} {o : reports.Reports}

private theorem stored (b : Board g p s f u) (low : n.val < g.nodes.val.length) :
    graph.Graph.expr p n ⦃ e => e ∈ g.nodes.val ⦄ :=
  returns ((Admit.expr_iff ..).mpr (ahead b.nodes (List.getElem?_eq_getElem low)))
    (List.getElem_mem low)

private theorem blocked (b : Board g p s f u) {n : graph.Node} (up : Rising g s n) :
    reports.detection.reports_block_loop n p s ⦃ _ => True ⦄ := by
  induction up with
  | @top n free =>
    rw [reports.detection.reports_block_loop.eq_def]
    refine via _ (site_reads s n) (fun o read => ?_)
    cases o with
    | none => exact returns rfl trivial
    | some r =>
      have known : s.sites.val[n.val]? = some (some r) := by
        cases site : s.sites.val[n.val]? <;> simp_all
      dsimp only
      rw [free r known]
      exact returns rfl trivial
  | @up n m r known above held _ ih =>
    rw [reports.detection.reports_block_loop.eq_def]
    refine via _ (site_reads s n) (fun o read => ?_)
    obtain rfl : o = some r := by rw [read,known]; rfl
    dsimp only
    rw [above]
    dsimp only
    cases r.position
    case Item =>
      dsimp only
      refine via _ (truly (b.expr held)) (fun e1 _ => ?_)
      refine via (fun _ : Bool => True) (by choices) (fun c _ => ?_)
      split
      · exact returns rfl trivial
      · exact ih
    all_goals first
      | exact returns rfl trivial
      | exact ih

/-- Whether a body is read for reports at all. -/
theorem Board.block (b : Board g p s f u) (one : i.val < g.bodies.val.length) :
    reports.detection.reports_block p s i ⦃ _ => True ⦄ := by
  unfold reports.detection.reports_block
  refine via _ (level_runs b.ground one) (fun l _ => ?_)
  cases l.ingress with
  | none => exact returns rfl trivial
  | some e =>
    cases e
    case Inline n => exact blocked b (b.ground.sites n)
    all_goals exact returns rfl trivial

/-- A parameter that a name selects belongs to a stored body. -/
private theorem bound (q : Ground g s 302) {k : Nat} {o : Option graph.Instance} (up : Climb s k o)
    (word : graph.Name) (chain : scope.Chain) :
    scope.Scopes.select_loop o s word chain ⦃ r =>
      ∀ j y, r = some (.Parameter j y) → j.val < g.bodies.val.length ⦄ := by
  induction up with
  | top =>
    rw [scope.Scopes.select_loop.eq_def]
    exact returns rfl (by simp)
  | @up j i l read rest ih =>
    have inside := Climb.inside q (.up read rest)
    rw [scope.Scopes.select_loop.eq_def]
    dsimp only
    refine via _ (truly (here_runs q inside word chain)) (fun a _ => ?_)
    cases a with
    | none =>
      simp only [(SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read,bind_ok]
      exact ih
    | some a =>
      cases a with
      | Parameter y => exact returns rfl (fun _ _ eq => by cases eq; exact inside)
      | Property m => exact returns rfl (by simp)

private theorem targets_loop (b : Board g p s f u) (one : i.val < g.bodies.val.length) (own written : Bool) :
    ∀ (xs : List graph.Node) (it : Iter graph.Node) (o : reports.Reports), Rest it xs →
      (∀ n ∈ xs, Written g n) →
      reports.detection.targets_loop it p s f i own o written ⦃ z => z.imports = o.imports ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it o rest _
    rw [reports.detection.targets_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl rfl
  | cons n xs ih =>
    intro it o rest low
    obtain ⟨next,get,later⟩ := RustM2.more rest
    have here := low n List.mem_cons_self
    have on := fun o => ih next o later (fun x hit => low x (List.mem_cons_of_mem _ hit))
    rw [reports.detection.targets_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    refine via _ (site_runs s n) (fun o1 _ => ?_)
    cases o1 with
    | none => exact on o
    | some r =>
      dsimp only
      refine via (fun _ : Bool => True) (by choices) (fun c _ => ?_)
      split
      case isFalse => exact on o
      refine via _ (referred b.held here.low) (fun y ok => ?_)
      cases way : y.open
      case Parameter head =>
        have inside := b.recorded.heads y ok.1 head way
        dsimp only
        refine via _ (stored b inside) (fun e1 _ => ?_)
        cases e1.term
        case Read word =>
          dsimp only
          refine via _ (bound b.ground (b.ground.climb i one) word .OpenHead) (fun d known => ?_)
          cases d with
          | none => exact on o
          | some d =>
            cases d with
            | Property j m => exact on o
            | Parameter j y =>
              have owner := known j y rfl
              dsimp only
              refine via (fun _ : Bool => True) (by choices) (fun c _ => ?_)
              split
              case isFalse => exact on o
              refine via _ (b.binding owner) (fun c _ => ?_)
              split
              case isFalse => exact on o
              refine via _ (b.tells (inside.trans_le b.nodes.length_le) o _) (fun o1 same => ?_)
              obtain ⟨z,run,eq⟩ := finishes (on o1)
              exact returns run (eq.trans same)
        all_goals exact on o
      all_goals exact on o

/-- The reports about open targets that name parameters. -/
theorem Board.targeting (b : Board g p s f u) (one : i.val < g.bodies.val.length) (own : Bool)
    (o : reports.Reports) :
    reports.detection.targets p s f i own o ⦃ z => z.imports = o.imports ⦄ := by
  unfold reports.detection.targets
  refine via _ (b.body one) (fun a _ => ?_)
  refine via (fun _ : Bool => True) (by choices) (fun written _ => ?_)
  refine via _ (level_runs b.ground one) (fun l ok => ?_)
  refine via _ (iter_runs l.occurrences) (fun it rest => ?_)
  exact targets_loop b one own written _ it o rest ok.2

/-- Whether the miss of a name waits for an input of the program. -/
private theorem waits (b : Board g p s f u) (o : Option graph.Node)
    (at_ : ∀ n, o = some n → SourceScheduledResolution.Whole g n) :
    reports.detection.open_miss p f u o ⦃ _ => True ⦄ := by
  unfold reports.detection.open_miss
  cases o with
  | none => exact returns rfl trivial
  | some n =>
    have whole := at_ n rfl
    dsimp only
    refine via _ (truly (b.expr whole.written)) (fun e1 _ => ?_)
    cases e1.term
    case Dot r word y args c =>
      dsimp only
      refine via _ (intrinsic_runs f word) (fun k _ => ?_)
      split
      · refine via _ (b.way whole.written.low) (fun r _ => ?_)
        choices
      · exact returns rfl trivial
    all_goals exact returns rfl trivial

private theorem withheld_loop (b : Board g p s f u) :
    ∀ (xs : List graph.Node) (it : Iter graph.Node) (c : Bool), Rest it xs →
      (∀ n ∈ xs, Written g n) → reports.detection.withheld_loop it p s f u c ⦃ _ => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it c rest _
    rw [reports.detection.withheld_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl trivial
  | cons n xs ih =>
    intro it c rest low
    obtain ⟨next,get,later⟩ := RustM2.more rest
    have here := low n List.mem_cons_self
    have on := fun c => ih next c later (fun x hit => low x (List.mem_cons_of_mem _ hit))
    rw [reports.detection.withheld_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    refine via _ (truly (b.expr here)) (fun e1 _ => ?_)
    cases e1.term
    case Read word =>
      dsimp only
      refine via _ (site_runs s n) (fun o1 _ => ?_)
      cases o1 with
      | none => exact on c
      | some r =>
        dsimp only
        split
        · exact on c
        refine via _ (referred b.held here.low) (fun y ok => ?_)
        refine via (fun _ : Bool => True) (by choices) (fun d _ => ?_)
        split
        case isFalse => exact on c
        refine via _ (b.guard n) (fun o1 whole => ?_)
        refine via _ (waits b o1 whole) (fun d _ => ?_)
        split
        · exact on true
        · exact on c
    all_goals exact on c

/-- Whether an input of the program keeps a body from being closed. -/
theorem Board.withholds (b : Board g p s f u) (one : i.val < g.bodies.val.length) :
    reports.detection.withheld p s f u i ⦃ _ => True ⦄ := by
  unfold reports.detection.withheld
  refine via _ (level_runs b.ground one) (fun l ok => ?_)
  refine via _ (iter_runs l.occurrences) (fun it rest => ?_)
  exact withheld_loop b _ it false rest ok.2

private theorem closed_loop (b : Board g p s f u) (e : Settling g p s f clock Fit)
    (one : i.val < g.bodies.val.length) :
    ∀ (xs : List graph.Node) (it : Iter graph.Node) (o : reports.Reports)
      (x : «structure».gain.Gains) (t : scope.Index Unit), Rest it xs →
      (∀ n ∈ xs, n.val < g.nodes.val.length) → Fit x → Aligned t →
      t.entries.val.length + xs.length ≤ Usize.max →
      reports.detection.closed_loop it p s f u i o x t ⦃ z => z.1.imports = o.imports ∧ Fit z.2 ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it o x t rest _ fit _ _
    rw [reports.detection.closed_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨rfl,fit⟩
  | cons n xs ih =>
    intro it o x t rest low fit good room
    obtain ⟨next,get,later⟩ := RustM2.more rest
    have here := low n List.mem_cons_self
    simp only [List.length_cons] at room
    have on := fun o x t fit good room =>
      ih next o x t later (fun x hit => low x (List.mem_cons_of_mem _ hit)) fit good room
    have stay := on o x t fit good (by omega)
    rw [reports.detection.closed_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    refine via _ (stored b here) (fun e1 mem => ?_)
    cases eq : e1.term
    case Read word =>
      have spelled := b.named e1 mem word eq
      dsimp only
      refine via _ (site_runs s n) (fun o1 _ => ?_)
      cases o1 with
      | none => exact stay
      | some r =>
        dsimp only
        split
        · exact stay
        refine via _ (referred b.held here) (fun y ok => ?_)
        refine via (fun _ : Bool => True) (by choices) (fun d _ => ?_)
        split
        case isFalse => exact stay
        refine via _ (b.guard n) (fun o1 whole => ?_)
        refine via _ (truly (index_runs good word 0#usize)) (fun old _ => ?_)
        split
        case isFalse => exact stay
        refine via _ (b.participates o1 whole) (fun d _ => ?_)
        split
        case isFalse => exact stay
        refine via _ (b.certain e fit one o1 (fun n hit => (whole n hit).written)) ?_
        rintro ⟨d,x1⟩ fit1
        simp only [uncurry_apply_pair]
        split
        case isFalse => exact on o x1 t fit1 good (by omega)
        refine via _ (b.settled e fit1 one word spelled none (by simp)) ?_
        rintro ⟨d,x2⟩ fit2
        simp only [uncurry_apply_pair]
        split
        case isFalse => exact on o x2 t fit2 good (by omega)
        obtain ⟨fresh,v,put,good1,_,size⟩ := Ownership.insert good word 0#usize () (by omega)
        rw [put,bind_ok]
        simp only [uncurry_apply_pair]
        have few : v.entries.val.length ≤ t.entries.val.length + 1 := by
          split at size
          · rw [size.1,List.length_append,List.length_singleton]
          · rw [size]
            exact Nat.le_succ _
        refine via _ (b.tells (here.trans_le b.nodes.length_le) o _) (fun o2 same => ?_)
        obtain ⟨z,run,eq,fit3⟩ := finishes (on o2 x2 v fit2 good1 (by omega))
        exact returns run ⟨eq.trans same,fit3⟩
    all_goals exact stay

/-- The reports about the names that nothing declares. -/
theorem Board.closes (b : Board g p s f u) (e : Settling g p s f clock Fit) (fit : Fit x)
    (one : i.val < g.bodies.val.length) (o : reports.Reports) :
    reports.detection.closed p s f u i o x ⦃ z => z.1.imports = o.imports ∧ Fit z.2 ⦄ := by
  unfold reports.detection.closed
  obtain ⟨t,new,good,nil,_⟩ := Ownership.empty Unit
  rw [new,bind_ok]
  refine via _ (summary_runs b.held one) (fun y ok => ?_)
  refine via _ (iter_runs y.detected) (fun it rest => ?_)
  refine closed_loop b e one _ it o x t rest
    (b.recorded.detected y (List.mem_of_getElem? ok.1)) fit good ?_
  have := y.detected.property
  simp only [nil,List.length_nil,Nat.zero_add]
  exact this

end RustM4.Configured.SourceScheduledReports
