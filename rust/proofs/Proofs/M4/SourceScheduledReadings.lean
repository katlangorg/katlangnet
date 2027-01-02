import Proofs.M4.SourceScheduledChecks
import Proofs.M4.SourcePendingClock
import Proofs.M4.SourceScheduledReadingsReadings
import Proofs.M4.SourceScheduledReadingsWanted
import Proofs.M4.SourceScheduledReadingsEndings
import Proofs.M4.SourceScheduledReadingsSilent
import Proofs.M4.SourceScheduledReadingsSigned
import Proofs.M4.SourceScheduledReadingsRoom

/-! The classification stage of a scheduled resolution, as far as its check
reads clauses and leaves its loop. On 64 bit both follow from two facts that
earlier stages owe: the elected signatures, which already carry the rewrite,
and short lists in every resolved program. -/

namespace RustM4.Configured

open Aeneas Aeneas.Std Result katlang_kernel RustM2 SourceAdmission.SourceBranches
open SourceScheduledChecks SourceScheduledSettlement
open SourceScheduledRewriting (Elections)
open SourceScheduledReadings (Short Readable)

private theorem readable (wide : Usize.max ≠ 4294967295) (elect : Elections) (short : Short)
    {l : Loaded} {a b : Analysis} (h : Stood l a b) (full : b.rewrites.complete = true) :
    Readable a b where
  ends := SourceScheduledReadings.rewritten_ends wide elect h full
  silent := SourceScheduledReadings.rewritten_silent h full
  narrow := short l a b h
  signed := SourceScheduledReadings.rewritten_signed h full

/-- On 64 bit the clauses of an inspected program are read. -/
theorem source_scheduled_reading_from (wide : Usize.max ≠ 4294967295) (elect : Elections)
    (short : Short) : SourceScheduledChecks.Reading := by
  intro l a b d g s r e m i h _
  obtain ⟨y,run,_⟩ := SourceScheduledReadings.reader_runs wide h
    (readable wide elect short h.toStood h.complete)
  exact ⟨y,run⟩

/-- On 64 bit the walk of the check returns and denies stored reads. -/
theorem source_scheduled_walking_from (wide : Usize.max ≠ 4294967295) (elect : Elections)
    (short : Short) : SourceScheduledChecks.Walking := by
  intro l a b d g s r e m i h time reads given n _ ts offers u new k next w task
  have q := readable wide elect short h.toStood h.complete
  obtain ⟨remain,fine⟩ : left time = left m ∧ Ownership.Aligned reads.pieces := by
    have empty : alloc.vec.Vec.is_empty s.regions = .ok (decide (s.regions.val.length = 0)) := by
      simp [alloc.vec.Vec.is_empty]
    unfold loaded at given
    dsimp only at given
    rw [empty,bind_ok] at given
    split at given
    · obtain ⟨t,new,aligned⟩ := Ownership.empty exposure.clause.Piece
      unfold exposure.clause.Reads.none at given
      rw [new,bind_ok,bind_ok] at given
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective given)
      exact ⟨rfl,aligned.1⟩
    · obtain ⟨⟨v,t⟩,run,aligned⟩ := SourceScheduledReadings.reader_runs wide h q
      rw [run,bind_ok,uncurry_apply_pair] at given
      have pair := Prod.mk.inj (Result.ok_injective given)
      rw [← pair.1,← pair.2]
      have counters := congrArg left (PendingClock.source_pending_complete run).1
      exact ⟨counters,aligned⟩
  exact SourceScheduledReadings.walked_runs wide h q.toWalkable remain fine offers new next task

/-- On 64 bit the collection has room. -/
theorem source_scheduled_roomy_from (wide : Usize.max ≠ 4294967295) (short : Short) :
    SourceScheduledChecks.Roomy := SourceScheduledReadings.roomy_of wide short

/-- On 64 bit the classification stage returns. -/
theorem source_classification_stage_from (wide : Usize.max ≠ 4294967295) (elect : Elections)
    (short : Short) (facts : SourceScheduledChecks.Standings) : Schedule.Classification :=
  source_scheduled_classification_from (source_scheduled_roomy_from wide short)
    (source_scheduled_reading_from wide elect short)
    (source_scheduled_walking_from wide elect short) facts

end RustM4.Configured
