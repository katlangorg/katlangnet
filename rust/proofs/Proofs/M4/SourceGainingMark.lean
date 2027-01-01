import Proofs.M4.SourceGainingReason
import Proofs.M4.SourceScheduledReportsMark

/-! The report about one name, for the code with the planned changes. -/

namespace RustM4.Configured.SourceGaining

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution SourceScheduledReports

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {z : budget.Meter}
  {u : overlay.Map} {n : graph.Node} {Fit : planned.«structure».gain.Gains → Prop}
  {x : planned.«structure».gain.Gains}

/-- The report about one name. -/
theorem Settling.reads (e : Settling g p s f z Fit) (b : Board g p s f u) (fit : Fit x)
    (at_ : Written g n) (o : reports.Reports) :
    planned.reports.detection.read p s f u n o x ⦃ z => z.1.imports = o.imports ∧ Fit z.2 ⦄ := by
  have low := at_.low.trans_le b.nodes.length_le
  unfold planned.reports.detection.read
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
        refine via _ (e.settled b.toDetector fit one word spelled (some level)
          (fun l eq => by cases eq; exact stands)) ?_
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

end RustM4.Configured.SourceGaining
