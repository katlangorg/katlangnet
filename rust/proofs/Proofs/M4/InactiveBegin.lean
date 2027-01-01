import Proofs.M4.SourceRootMeter
import Proofs.M4.SourceReportCapacity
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
  obtain ⟨m,_,_,_,_,run,cap,load,guard,stopped⟩ := RootClock.total l.program l.deferred.policy false
  simp only [Bool.false_eq_true,↓reduceIte] at load
  cases Result.ok_injective load
  obtain ⟨_,_,outer⟩ := cat.outer fit blank
  obtain ⟨s,build,_⟩ := Ownership.empty_origins outer
  simp only [katlang_kernel.begin,missing,cancelled,Bool.false_eq_true,↓reduceIte,
    bind_ok,uncurry_apply_pair,run,cap,guard,stopped,root,preflight.source,core.option.Option.is_some,
    Option.isSome,ite_self,
    build,structure.Facts.empty,structure.opens.Offers.new,overlay.Map.empty,
    signature.Selection.empty,signature.System.new,rewrite.Rewrites.empty,
    exposure.Exposure.withheld,exposure.levels.Levels.empty,scope.Index.new,
    catalog.Table.new,catalog.Catalog.new]
  exact ⟨_,rfl⟩

end RustM4.Configured
