import Proofs.M4.SourceGainingMark
import Proofs.M4.SourceScheduledReportsMarker

/-! The report about one marker. It
asks why the marker has no effect and whether a pending module can still
change this reason. -/

namespace RustM4.Configured.SourceGaining

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution SourceScheduledReports
open scoped SourceScheduledChecks

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {z : budget.Meter}
  {u : overlay.Map} {i : graph.Instance} {n : graph.Node}
  {Fit : katlang_kernel.«structure».gain.Gains → Prop} {x : katlang_kernel.«structure».gain.Gains}

private theorem reasons {arena : graph.Graph} {scopes : scope.Scopes} {facts : «structure».Facts}
    {map : overlay.Map} (b : Board g arena scopes facts map) (e : Settling g arena scopes facts z Fit)
    {gains : katlang_kernel.«structure».gain.Gains} (fit : Fit gains) {owner : graph.Instance}
    (one : owner.val < g.bodies.val.length) {core : graph.Node} (at_ : Written g core)
    (why : reports.detection.Ineffective) (supplied «open» : Bool) :
    WP.spec (do
        match why with
        | reports.detection.Ineffective.Property => ok (true, gains)
        | reports.detection.Ineffective.Opened =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter _ => ok (false, gains)
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened level _ =>
              katlang_kernel.«structure».gain.Gains.opened_reason gains arena scopes facts
                owner «name» level
            | structure.Resolution.Ambiguous level =>
              katlang_kernel.«structure».gain.Gains.opened_reason gains arena scopes facts
                owner «name» level
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Builtin => ok (true, gains)
        | reports.detection.Ineffective.Branch =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            katlang_kernel.«structure».gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Explicit =>
          let supplied1 ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied1, gains)
        | reports.detection.Ineffective.Enclosing =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter at1 =>
              katlang_kernel.«structure».gain.Gains.enclosing_reason gains arena scopes
                facts at1 «name»
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened _ _ => ok (false, gains)
            | structure.Resolution.Ambiguous _ => ok (false, gains)
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Closed =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            katlang_kernel.«structure».gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Head =>
          let supplied1 ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied1, gains)
        | reports.detection.Ineffective.Uninferred => ok (false, gains)
        | reports.detection.Ineffective.Structural => ok (true, gains)
        | reports.detection.Ineffective.Intrinsic m =>
          match m with
          | structure.Miss.May => ok (supplied, gains)
          | structure.Miss.Always => ok (¬ «open», gains))
      (fun z => Fit z.2) := by
  cases why
  case Opened =>
    dsimp only
    refine via _ (b.expr at_) (fun e1 read => ?_)
    cases eq : e1.term
    case Read word =>
      have spelled : word.val < g.names.words.val.length := by
        have := read.2
        rwa [eq] at this
      dsimp only
      refine via _ (referred b.held at_.low) (fun y ok => ?_)
      have stands := b.recorded.levels y ok.1
      cases way : y.resolution
      case Opened level m =>
        rw [way] at stands
        exact e.opens b.toDetector fit one word spelled stands
      case Ambiguous level =>
        rw [way] at stands
        exact e.opens b.toDetector fit one word spelled stands
      all_goals exact returns rfl fit
    all_goals exact returns rfl fit
  case Enclosing =>
    dsimp only
    refine via _ (b.expr at_) (fun e1 read => ?_)
    cases eq : e1.term
    case Read word =>
      have spelled : word.val < g.names.words.val.length := by
        have := read.2
        rwa [eq] at this
      dsimp only
      refine via _ (referred b.held at_.low) (fun y ok => ?_)
      have stands := b.recorded.levels y ok.1
      cases way : y.resolution
      case Parameter level =>
        rw [way] at stands
        exact e.enclosing b.toDetector fit stands word spelled
      all_goals exact returns rfl fit
    all_goals exact returns rfl fit
  case Branch =>
    dsimp only
    refine via _ (b.expr at_) (fun e1 read => ?_)
    cases eq : e1.term
    case Read word =>
      have spelled : word.val < g.names.words.val.length := by
        have := read.2
        rwa [eq] at this
      exact e.settled b.toDetector fit one word spelled none (by simp)
    all_goals exact returns rfl fit
  case Closed =>
    dsimp only
    refine via _ (b.expr at_) (fun e1 read => ?_)
    cases eq : e1.term
    case Read word =>
      have spelled : word.val < g.names.words.val.length := by
        have := read.2
        rwa [eq] at this
      exact e.settled b.toDetector fit one word spelled none (by simp)
    all_goals exact returns rfl fit
  case Explicit =>
    dsimp only
    refine via _ (b.supplied at_) (fun c _ => ?_)
    exact returns rfl fit
  case Head =>
    dsimp only
    refine via _ (b.supplied at_) (fun c _ => ?_)
    exact returns rfl fit
  case Intrinsic m => cases m <;> exact returns rfl fit
  all_goals exact returns rfl fit

/-- Whether the reason of a marker stays as it is. -/
theorem Settling.marker (e : Settling g p s f z Fit) (b : Board g p s f u) (fit : Fit x)
    (one : i.val < g.bodies.val.length) (at_ : Written g n) (dot : Option graph.Node)
    (whole : ∀ m, dot = some m → SourceScheduledResolution.Whole g m)
    (why : reports.detection.Ineffective) :
    katlang_kernel.reports.detection.fixed_marker p s f u (n,i) (dot,why) x ⦃ z => Fit z.2 ⦄ := by
  have tail := fun x (fit : Fit x) => reasons b e fit one at_ why
  unfold katlang_kernel.reports.detection.fixed_marker
  refine via _ (level_runs b.ground one) (fun l _ => ?_)
  split
  · exact returns rfl fit
  cases dot with
  | none => exact tail x fit false false
  | some m =>
    have w := whole m rfl
    have wide := w.written.low.trans_le b.nodes.length_le
    dsimp only
    refine via _ (b.expr w.written) (fun e1 read => ?_)
    cases eq : e1.term
    case Dot r word y o c =>
      have low := below w.written read.1 eq
      dsimp only
      refine via _ (b.plain 1024 r le_rfl low) (fun m1 under => ?_)
      refine via _ (b.supplied (show Written g m1 from under)) (fun supplied _ => ?_)
      refine via (fun _ : Bool => True) (by choices) (fun lexical _ => ?_)
      split
      · refine via _ (b.confirmed wide) (fun c _ => ?_)
        exact tail x fit _ c
      refine via _ (b.fixes one r) (fun c _ => ?_)
      split
      · refine via _ (b.confirmed wide) (fun c _ => ?_)
        exact tail x fit _ c
      split
      · refine via _ (truly (referred b.held w.written.low)) (fun y _ => ?_)
        refine via _ (e.marked b.toDetector fit one low y.route) ?_
        rintro ⟨c,x1⟩ fit1
        simp only [uncurry_apply_pair]
        split
        · refine via _ (b.confirmed wide) (fun c _ => ?_)
          exact tail x1 fit1 _ c
        · exact returns rfl fit1
      · exact returns rfl fit
    all_goals exact tail x fit false false

/-- The report about a marker changes the evidence only. -/
theorem Settling.grace (e : Settling g p s f z Fit) (b : Board g p s f u)
    (y : katlang_kernel.reports.detection.State) (fit : Fit y.gains) (at_ : SourceScheduledResolution.Whole g n)
    (o : reports.Reports) :
    katlang_kernel.reports.detection.grace p s f u n y o ⦃ z => z.2.imports = o.imports ∧
      ∃ x, Fit x ∧ z.1 = {y with gains := x} ⦄ := by
  have wide := at_.written.low.trans_le b.nodes.length_le
  unfold katlang_kernel.reports.detection.grace
  refine via _ (b.site n) (fun o1 home => ?_)
  cases o1 with
  | none => exact returns rfl ⟨rfl,_,fit,rfl⟩
  | some r =>
    have one := home r rfl
    dsimp only
    refine via _ (truly (b.expr at_.written)) (fun e1 _ => ?_)
    cases e1.term
    case Grace m c1 c2 =>
      dsimp only
      refine via _ (b.plain 1024 n le_rfl at_.written) (fun core low => ?_)
      have low : Written g core := low
      refine via _ (b.edge core) (fun dot whole => ?_)
      refine via _ (truly (b.expr low)) (fun e2 _ => ?_)
      cases e2.term
      case Read word =>
        dsimp only
        refine via _ (b.reason one low word dot whole) (fun why _ => ?_)
        cases why with
        | none => exact returns rfl ⟨rfl,_,fit,rfl⟩
        | some why =>
          dsimp only
          have ask : ∀ why, WP.spec (do
              let (c,x1) ←
                katlang_kernel.reports.detection.fixed_marker p s f u (core,r.owner) (dot,why) y.gains
              if c
              then
                let o1 ← reports.detection.Reports.detect o p n (.Grace word why)
                ok ({y with gains := x1},o1)
              else ok ({y with gains := x1},o))
              (fun z : katlang_kernel.reports.detection.State × reports.Reports => z.2.imports = o.imports ∧
                ∃ x, Fit x ∧ z.1 = {y with gains := x}) := by
            intro why
            refine via _ (e.marker b fit one low dot whole why) ?_
            rintro ⟨c,x1⟩ fit1
            simp only [uncurry_apply_pair]
            split
            · refine via _ (b.tells wide o _) (fun o1 same => ?_)
              exact returns rfl ⟨same,_,fit1,rfl⟩
            · exact returns rfl ⟨rfl,_,fit1,rfl⟩
          split
          · exact ask why
          refine via _ (truly (level_runs b.ground one)) (fun l _ => ?_)
          split
          · exact ask why
          refine via (fun _ => True) ?_ ?_
          · cases why
            case Intrinsic k => cases k <;> simp only [bind_ok] <;> exact returns rfl trivial
            all_goals exact returns rfl trivial
          rintro ⟨why1,c⟩ _
          simp only [uncurry_apply_pair]
          split
          · exact returns rfl ⟨rfl,_,fit,rfl⟩
          · exact ask why1
      all_goals exact returns rfl ⟨rfl,_,fit,rfl⟩
    all_goals exact returns rfl ⟨rfl,_,fit,rfl⟩

end RustM4.Configured.SourceGaining
