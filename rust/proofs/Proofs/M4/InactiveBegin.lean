import Proofs.M4.EmptyAcquisition
import Proofs.M4.Origins

/-! No syntax root means no source preflight traversal. The real begin
pass still creates both prelude levels, even when metering stopped. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel SourceImage

theorem inactive_begin {l : Loaded} {ops : Slice prelude.Operation}
    (root : l.root = none) (missing : l.modules.missing = false)
    (cancelled : l.modules.cancelled = false) (cat : Catalogue l.program l.prelude ops)
    (blank : Reserved l.program) (fit : CallerTables.Fits ops none) :
    ∃ a, katlang_kernel.begin l = .ok (a,none,none) := by
  obtain ⟨m,run,_⟩ := meter l.program l.deferred.policy
  obtain ⟨_,_,outer⟩ := cat.outer fit blank
  obtain ⟨s,build,_⟩ := Ownership.empty_origins outer
  simp only [katlang_kernel.begin,missing,cancelled,Bool.false_eq_true,↓reduceIte,
    bind_ok,uncurry_apply_pair,run,root,preflight.source,core.option.Option.is_some,
    Option.isSome,ite_self,
    build,structure.Facts.empty,structure.opens.Offers.new,overlay.Map.empty,
    signature.Selection.empty,signature.System.new,rewrite.Rewrites.empty,
    exposure.Exposure.withheld,exposure.levels.Levels.empty,scope.Index.new,
    catalog.Table.new,catalog.Catalog.new]
  exact ⟨_,rfl⟩

theorem report (r : reports.Reports) (p : reports.Phase) (loc : Option graph.Site)
    (why : reports.Reason) (level : diagnostics.Severity) :
    ∃ t, reports.Reports.record r p loc why level = .ok t := by
  by_cases room : alloc.vec.Vec.len r.prefix < r.available
  · have cap : r.prefix.val.length < Usize.max := by
      simp [UScalar.lt_equiv] at room
      apply room.trans_le
      simp [Usize.max,Usize.numBits]
      exact Nat.le_sub_one_of_lt r.available.hBounds
    obtain ⟨_,add,_⟩ := RustM2.push r.prefix (⟨p,loc,why,level⟩ : reports.Notice) cap
    cases level <;>
      simp only [reports.Reports.record,lift,bind_ok,ite_true,Bool.false_eq_true,ite_false,
        room,add] <;> exact ⟨_,rfl⟩
  · cases level <;> cases h : r.dropped <;>
      simp [reports.Reports.record,lift,h,core.option.Option.is_none,
        show ¬r.prefix.val.length < r.available.val by simpa using room]

end RustM4.Configured
