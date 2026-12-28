import Proofs.Notices
import Relations.M4.Reports

/-! Transport of the parser's complete history into the shared report bag.
The marker is outside the visible prefix. Counts are exact up to the
machine bound, independently of the size of the visible prefix. -/

namespace RustM4.Reporting

open Aeneas.Std katlang_kernel

theorem display (raw : diagnostics.Notices) (s : reports.Reports)
    (early : List diagnostics.Diagnostic) (late : List reports.Notice) (cap : Nat)
    (p : RustM3.Retains raw early cap) (q : Summary s early late cap) :
    Preview raw s = (Complete early late).take cap := by
  simp [Preview, Complete, p.stored, q.retained, List.take_append]

theorem start (raw : diagnostics.Notices) {early : List diagnostics.Diagnostic} {cap : Nat}
    (p : RustM3.Retains raw early cap) :
    ∃ s, reports.Reports.new raw = .ok s ∧ Summary s early [] cap := by
  simp only [reports.Reports.new,scope.Index.new,catalog.Catalog.new,lift,bind_ok]
  refine ⟨_,rfl,⟨?_,?_,p.errors,?_,?_,?_⟩⟩
  · simp [RustM3.sub_val,p.bound,p.stored]
    omega
  · simp
  · simp [p.errors]
  · simp [p.total]
  · simp only [severity,List.map_nil,List.append_nil,←List.map_drop,p.missing]
    simp [RustM3.marker,overflow,-List.map_drop]

theorem empty (n : Usize) :
    ∃ s, reports.Reports.with_capacity n = .ok s ∧ Summary s [] [] n.val := by
  simp only [reports.Reports.with_capacity,scope.Index.new,catalog.Catalog.new,bind_ok]
  refine ⟨_, rfl, ⟨rfl,by simp,rfl,rfl,rfl,?_⟩⟩
  simp [severity, overflow]

theorem syntax_errors (s : reports.Reports) {early : List diagnostics.Diagnostic}
    {late : List reports.Notice} {cap : Nat} (h : Summary s early late cap) :
    (s.syntax_errors != 0#usize) = early.any RustM3.errorBit := by
  apply Bool.eq_iff_iff.mpr
  simp [bne_iff_ne, RustM2.eqval, h.syntaxErrors]

theorem blocking (s : reports.Reports) {early : List diagnostics.Diagnostic}
    {late : List reports.Notice} {cap : Nat} (h : Summary s early late cap) :
    (s.errors != 0#usize) = (early.any RustM3.errorBit || late.any error) := by
  apply Bool.eq_iff_iff.mpr
  simp [bne_iff_ne, RustM2.eqval, h.errors]
  grind

private theorem warning (xs : List Bool) :
    overflow (xs ++ [false]) =
      if core.option.Option.is_none (overflow xs) then some .Warning else overflow xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp [overflow]
    split <;> simp

private theorem severity_append (early : List diagnostics.Diagnostic)
    (late : List reports.Notice) (d : reports.Notice) :
    severity early (late ++ [d]) = severity early late ++ [error d] := by
  simp [severity]

theorem record (s : reports.Reports) (early : List diagnostics.Diagnostic)
    (late : List reports.Notice) (cap : Nat) (d : reports.Notice)
    (p : Summary s early late cap) (space : early.length + late.length < Usize.max) :
    ∃ t, reports.Reports.record s d.phase d.site d.reason d.severity = .ok t ∧
      Summary t early (late ++ [d]) cap := by
  have count := p.errors
  have prev := p.total
  have len : s.prefix.val.length = min (cap - early.length) late.length := by
    simp [p.retained]
  have lt : s.errors.val + (1#usize).val ≤ Usize.max := by
    have := List.countP_le_length (p := RustM3.errorBit) (l := early)
    have := List.countP_le_length (p := error) (l := late)
    simp
    omega
  have inc := RustM3.add_val _ _ lt
  have step : (core.num.Usize.saturating_add s.count 1#usize).val =
      early.length + (late ++ [d]).length := by
    rw [RustM3.add_val _ _ (by simp [prev,space])]
    simp [prev,Nat.add_assoc]
  obtain ⟨phase,site,reason,level⟩ := d
  by_cases room : early.length + late.length < cap
  · have yes : alloc.vec.Vec.len s.prefix < s.available := by
      simp [UScalar.lt_equiv,len,p.available]
      omega
    have left : late.length < cap - early.length := by omega
    have full := List.take_of_length_le (le_of_lt left)
    have nil : (severity early late).drop cap = [] := by
      apply List.drop_eq_nil_of_le
      simp [severity, le_of_lt room]
    have missed := p.dropped
    rw [nil] at missed
    have saved := p.retained
    rw [full] at saved
    obtain ⟨v,push,eq⟩ := RustM2.push s.prefix ⟨phase,site,reason,level⟩ (by omega)
    have whole : (late ++ [⟨phase,site,reason,level⟩] : List reports.Notice).length ≤
        cap - early.length := by simp; omega
    have all : (severity early (late ++ [⟨phase,site,reason,level⟩])).length ≤ cap := by
      simp [severity]
      omega
    cases level <;>
      simp only [reports.Reports.record,lift,bind_ok,ite_true,Bool.false_eq_true,ite_false,yes,push] <;>
      refine ⟨_,rfl,⟨p.available,?_,p.syntaxErrors,?_,step,?_⟩⟩
    all_goals first
      | exact (eq.trans (by rw [saved])).trans (List.take_of_length_le whole).symm
      | rw [List.drop_eq_nil_of_le all]; exact missed
      | simp [inc,count,List.countP_append,error,Nat.add_assoc]
  have no : ¬ alloc.vec.Vec.len s.prefix < s.available := by
    simp [UScalar.lt_equiv,len,p.available]
    omega
  have within : cap ≤ (severity early late).length := by
    simp [severity]
    omega
  have kept (x : reports.Notice) : (late ++ [x]).take (cap - early.length) = s.prefix.val := by
    rw [List.take_append_of_le_length (by omega),p.retained]
  cases level
  · simp only [reports.Reports.record,lift,bind_ok,Bool.false_eq_true,ite_false,no]
    have discarded := warning ((severity early late).drop cap)
    rw [← p.dropped] at discarded
    split <;> rename_i h <;> simp at discarded h <;>
      refine ⟨_,rfl,⟨p.available,(kept _).symm,p.syntaxErrors,?_,step,?_⟩⟩
    all_goals first
      | solve | simp [count,List.countP_append,error]
      | rw [severity_append,List.drop_append_of_le_length within]; simp [h] at discarded; exact discarded.symm
  · simp only [reports.Reports.record,lift,bind_ok,ite_true,no,ite_false,ite_self]
    refine ⟨_,rfl,⟨p.available,(kept _).symm,p.syntaxErrors,?_,step,?_⟩⟩
    · simp [inc,count,List.countP_append,error,Nat.add_assoc]
    · rw [severity_append,List.drop_append_of_le_length within]
      simp [overflow,error]

end RustM4.Reporting
