import Proofs.M4.NoticeFormation
import Proofs.M4.NoticeDetection
import Proofs.M4.NoticeValidation

/-! Follow the detection, selection, rewrite, validation and exposure
reports on both the full rewrite and recovery routes. The forwarding
count is asked of the actual rewrite retained by resolution. -/

namespace RustM4.Reporting.Pass

open Aeneas.Std katlang_kernel

def Counted (a : Analysis) : Prop :=
  Forward.Census a.scopes a.rewrites.issues a.rewrites.omissions

private theorem rewritten {self g choices s changes f map w}
    (call : reports.formation.Reports.rewrite self g choices s changes f map = .ok w)
    (valid : Forward.Census s changes.issues changes.omissions) : Adds self w :=
  rewrite self g choices s changes f map valid w call

private theorem recovery {a b : Analysis} (call : report_prefix a = .ok b)
    (valid : Counted b) : Adds a.reports b.reports := by
  rw [report_prefix] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  split at call
  · obtain ⟨⟨_,_,_,_⟩,_,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · obtain ⟨r,issued,call⟩ := returned call
      cases Result.ok_injective call
      exact rewritten issued valid
    cases Result.ok_injective call
    exact .refl _
  cases Result.ok_injective call
  exact .refl _

set_option maxHeartbeats 850000 in
theorem resolution {a root b} (call : resolve a root = .ok b)
    (valid : Counted b) : Adds a.reports b.reports := by
  rw [resolve] at call
  obtain ⟨⟨_,_,_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_,_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_,_,r,_⟩,first,call⟩ := returned call
  have seen : Adds a.reports r := by
    split at first
    · obtain ⟨_,_,first⟩ := returned first
      obtain ⟨⟨_,_,_⟩,detectCall,first⟩ := returned first
      cases Result.ok_injective first
      split at detectCall
      · obtain ⟨⟨_,_⟩,add,detectCall⟩ := returned detectCall
        cases Result.ok_injective detectCall
        exact detection _ _ _ _ _ _ _ _ _ add
      cases Result.ok_injective detectCall
      exact .refl _
    cases Result.ok_injective first
    exact .refl _
  obtain ⟨u,second,call⟩ := returned call
  have selected : Adds r u := by
    split at second
    · exact selection _ _ _ _ u second
    dsimp only at second
    split at second
    · exact selection _ _ _ _ u second
    cases Result.ok_injective second
    exact .refl _
  apply (seen.trans selected).trans
  split at call
  · obtain ⟨w,add,call⟩ := returned call
    cases Result.ok_injective call
    exact rewritten add valid
  dsimp only at call
  split at call
  case' isTrue =>
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · obtain ⟨w,add,call⟩ := returned call
      cases Result.ok_injective call
      exact rewritten add valid
  all_goals
    split at call
    · obtain ⟨v,prefixRun,call⟩ := returned call
      cases Result.ok_injective call
      exact recovery prefixRun valid
    cases Result.ok_injective call
    exact .refl _

theorem checks (a : Analysis) (id : graph.Instance) :
    Preserves a.reports (check_reads a id) := by
  unfold check_reads
  repeat' first | apply denials | notice_step

theorem classified (a : Analysis) (selected : Bool) :
    Preserves a.reports (classify a selected) := by
  unfold classify
  repeat' first | apply checks | notice_step

end RustM4.Reporting.Pass
