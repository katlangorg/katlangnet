import Proofs.M4.BudgetCheck
import Proofs.M4.RefusalOrder

namespace RustM4.Structural

open Aeneas.Std katlang_kernel

theorem standard : preflight.MAX_DEPTH.val = 300 ∧ preflight.RAW_DEPTH.val = 640 ∧
    preflight.MAX_DEPTH.val < Usize.max ∧ preflight.RAW_DEPTH.val < Usize.max := by
  have := RustM2.room
  simp [preflight.MAX_DEPTH,preflight.RAW_DEPTH]
  omega

/-- The loaded preflight uses the same structural costs as the source
pass. It has a separate threshold and a separate refusal-site policy. -/
theorem loaded {g d} (layout : Layout g .Source d) : Layout g .Loaded d := by
  refine ⟨layout.capacity,layout.bounded,layout.arcs,layout.closed,?_,layout.bridges⟩
  intro p mem site
  obtain ⟨place,fee⟩ := layout.charges _ mem site
  refine ⟨place,?_⟩
  generalize d.weight p = w at fee ⊢
  cases fee with
  | body => exact .body
  | level => exact .level
  | rows => exact .rows
  | @expr i e read =>
    have same : frames .Source e.term = frames .Loaded e.term := by cases e.term <;> rfl
    rw [same]
    exact .expr read
  | head read => exact .head read
  | patterns read => exact .patterns read

theorem source {g d id} (layout : Layout g .Source d)
    (startHere : .Body id ∈ d.nodes) (composed : Bool) :
    ∃ reason, preflight.source g (some id) composed = .ok reason ∧
      (reason = none ↔ Below d (.Body id) 300) ∧
      (∀ err, reason = some err ↔ SourceFault g d (.Body id) composed err) := by
  obtain ⟨depth,raw,limit,large⟩ := standard
  have proceed (ok : composed = false ∨ Below d (.Body id) 640)
      (next : preflight.source g (some id) composed = preflight.source g (some id) false) :
      ∃ reason, preflight.source g (some id) composed = .ok reason ∧
        (reason = none ↔ Below d (.Body id) 300) ∧
        (∀ err, reason = some err ↔ SourceFault g d (.Body id) composed err) := by
    have no : ∀ err, SourceFault g d (.Body id) composed err →
        ¬Below d (.Body id) 300 ∧ FirstRefusal g .Source d 300#usize (.Body id) err := by
      rintro err (⟨yes,high,_⟩|⟨_,bad,first⟩)
      · rcases ok with notLoaded|below
        · rw [yes] at notLoaded
          cases notLoaded
        exact (high below).elim
      exact ⟨bad,first⟩
    rw [next]
    rcases budget layout startHere limit with ⟨h,reply,good,fit⟩|⟨err,reply,bad,first⟩
    · have h := good.fits.raise fit
      rw [depth] at h
      refine ⟨none,by simp [preflight.source,reply],by simp [h],?_⟩
      exact fun _ => ⟨by simp,fun fault => ((no _ fault).1 h).elim⟩
    rw [depth] at bad
    rw [preflight.MAX_DEPTH] at first
    refine ⟨some err,by simp [preflight.source,reply],by simp [bad],?_⟩
    intro other
    rw [Option.some.injEq]
    exact ⟨by rintro rfl; exact .inr ⟨ok,bad,first⟩,
      fun fault => first.unique (no _ fault).2⟩
  cases composed with
  | false => exact proceed (.inl rfl) rfl
  | true =>
    rcases budget (loaded layout) startHere large with ⟨h,reply,tree,fit⟩|⟨err,reply,bad,first⟩
    · rw [raw] at fit
      exact proceed (.inr (tree.fits.raise fit)) (by simp [preflight.source,reply])
    rw [raw] at bad
    rw [preflight.RAW_DEPTH] at first
    have no : ¬Below d (.Body id) 300 := fun h => bad (h.raise (by decide))
    refine ⟨some err,by simp [preflight.source,reply],by simp [no],?_⟩
    intro other
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact .inl ⟨rfl,bad,first⟩
    rintro (⟨_,_,otherFault⟩|⟨ok,_⟩)
    · exact first.unique otherFault
    rcases ok with impossible|below
    · cases impossible
    exact (bad below).elim

theorem host_refusal {g d e} (layout : Layout g .Evaluation d)
    (startHere : Admit.start e ∈ d.nodes) (beyond : ¬Below d (Admit.start e) 300)
    (access : Slice host.Access) :
    ∃ err, admission.check_program g access e = .ok (.Structure err,g) ∧
      FirstRefusal g .Evaluation d 300#usize (Admit.start e) err := by
  rcases budget layout startHere standard.2.2.1 with ⟨_,_,good,fit⟩|⟨err,reply,_,first⟩
  · rw [standard.1] at fit
    exact (beyond (good.fits.raise fit)).elim
  exact ⟨err,by simp [admission.check_program,Admit.part,reply],by rwa [preflight.MAX_DEPTH] at first⟩

end RustM4.Structural
