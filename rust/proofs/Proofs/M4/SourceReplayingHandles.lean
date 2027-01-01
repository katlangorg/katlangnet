import Proofs.M4.SourceScheduleHandles
import Proofs.M4.SourceLocatingNames
import Proofs.M4.SourceScheduledRewritingDetection
import Proofs.M4.SourceSettlingWalk

/-! Everything that a detected program stores is in place, also on 32 bit. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel SourceAdmission.SourceBranches SourceScheduledSettlement
open SourceScheduledResolution (NarrowRoom FallbackRoom)
open SourceScheduledRewriting (ready blank_map)
open SourceLocating (source_loaded_patterns source_settled_names)

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts} {k : «structure».solve.Layers}
  {m : budget.Meter} {g : graph.Graph} {t : overlay.Map}

private theorem part_of {α} {xs : List α} {f : α → Nat} {x : α} (hit : x ∈ xs) : f x ≤ (xs.map f).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem hit)

/-- The handles, lists and names of a detected program. -/
theorem source_detected_handles (narrow : NarrowRoom) (few : FallbackRoom)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) : Schedule.Handles g := by
  have base := ready narrow few state.toSettled clean
  have fine := source_loaded_patterns state.input
  have words := source_settled_names narrow few state.toSettled clean
  obtain ⟨settled,x,extend,detect,_⟩ := state
  obtain ⟨input,⟨old,start⟩,_⟩ := settled
  rw [← (SourceSettling.begin_fields start).1] at fine
  obtain ⟨⟨u,h⟩,run,moved,_,lists⟩ := finishes (base.detects (blank_map input start) extend words)
  cases Result.ok_injective (run.symm.trans (detect clean))
  have under := moved.under
  have links := base.counts.2
  unfold HostRules.linkUnits at links
  have large := RustM3.Driver.platform
  have inside := moved.inside
  refine ⟨?_,inside.chains,inside.bodies,inside.terms,inside.rows,inside.operands,?_⟩
  · intro v hit
    obtain ⟨i,low,rfl⟩ := List.mem_iff_getElem.mp hit
    by_cases old : i < a.program.patterns.val.length
    · rw [← under.patterns.getElem old]
      have := part_of (f := fun v : alloc.vec.Vec graph.Pattern => v.val.length) (List.getElem_mem old)
      omega
    · exact (lists.fresh i _ (by omega) (List.getElem?_eq_getElem low)).1
  · intro v hit p mem
    have words : a.program.names.words = g.names.words := by rw [under.stable.names]
    have grow := under.patterns.length_le
    obtain ⟨i,low,rfl⟩ := List.mem_iff_getElem.mp hit
    by_cases old : i < a.program.patterns.val.length
    · rw [← under.patterns.getElem old] at mem
      obtain ⟨kind,site⟩ := fine _ (List.getElem_mem old) p mem
      refine ⟨?_,site⟩
      rw [words] at kind
      revert kind
      cases p.kind <;> simp only [imp_self] <;> intro kind <;> omega
    · obtain ⟨⟨c,kind,bound⟩,none⟩ := (lists.fresh i _ (by omega) (List.getElem?_eq_getElem low)).2 p mem
      refine ⟨?_,by rw [none]; trivial⟩
      rw [kind]
      exact words ▸ bound

end RustM4.Configured.SourceReplaying
