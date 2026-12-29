import Proofs.M4.JournalFrame
import Proofs.M4.Weights

/-! A refused item increments the error count even after the visible
prefix has filled. Both arithmetic operations use saturation. -/

namespace RustM4.ParserRoom.Journal

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

open diagnostics

variable {r v : reader.Reader} {p q : Parser} {α β : Type}

theorem increment (x : Usize) :
    x.val ≤ (core.num.Usize.saturating_add x 1#usize).val ∧
    0 < (core.num.Usize.saturating_add x 1#usize).val := by
  rw [Structural.saturated]
  have high := RustM2.room
  have one : (1#usize).val = 1 := rfl
  have le : x.val ≤ Usize.max := by
    simp only [Usize.max,Usize.numBits]
    exact Nat.le_sub_one_of_lt x.hBounds
  omega

theorem counted {d e : Notices} {issue severity loc}
    (report : Notices.report d issue severity loc = .ok e) :
    d.errors.val ≤ e.errors.val ∧ (severity = .Error → 0 < e.errors.val) := by
  rw [Notices.report.eq_def] at report
  obtain ⟨_,_,report⟩ := returned report
  obtain ⟨_,_,report⟩ := returned report
  obtain ⟨_,sev,report⟩ := returned report
  obtain ⟨⟨i,_⟩,adjust,report⟩ := returned report
  have count : d.errors.val ≤ i.val ∧ (severity = .Error → 0 < i.val) := by
    cases severity <;> cases Result.ok_injective sev
    case Warning =>
      cases Result.ok_injective adjust
      exact ⟨le_rfl,by simp⟩
    obtain ⟨_,_,adjust⟩ := returned adjust
    obtain ⟨_,add,adjust⟩ := returned adjust
    cases Result.ok_injective adjust
    cases Result.ok_injective add
    exact ⟨(increment _).1,fun _ => (increment _).2⟩
  simp only [uncurry_apply_pair] at report
  split at report
  · obtain ⟨_,_,report⟩ := returned report
    cases Result.ok_injective report
    exact count
  split at report
  · cases Result.ok_injective report;exact count
  obtain ⟨_,_,report⟩ := returned report
  split at report <;> cases Result.ok_injective report <;> exact count

theorem error (r : reader.Reader) (issue pos) :
    Keeps (stamp r) (reader.Reader.error r issue pos) := by
  intro v call
  rw [reader.Reader.error] at call
  split at call
  · cases Result.ok_injective call;exact .refl _
  obtain ⟨_,report,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨⟨le_rfl,le_rfl,(counted report).1,id⟩,rfl,fun ok => ok⟩

theorem refused {issue pos} (call : reader.Reader.error r issue pos = .ok v) :
    ¬Clean (stamp v) := by
  rw [reader.Reader.error] at call
  split at call
  case isTrue h =>
    cases Result.ok_injective call
    exact fun ok => Bool.noConfusion (h.symm.trans ok.2)
  obtain ⟨_,report,call⟩ := returned call
  cases Result.ok_injective call
  exact fun ok => Nat.ne_of_gt ((counted report).2 rfl) ok.1

theorem warn (r : reader.Reader) (issue pos) :
    Keeps (stamp r) (reader.Reader.warn r issue pos) := by
  intro v call
  rw [reader.Reader.warn] at call
  split at call
  · cases Result.ok_injective call;exact .refl _
  obtain ⟨_,report,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨⟨le_rfl,le_rfl,(counted report).1,id⟩,rfl,fun ok => ok⟩

end RustM4.ParserRoom.Journal
