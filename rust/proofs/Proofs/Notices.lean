import Proofs.Unicode
import Relations.Notices

/-! A diagnostic history is unbounded in the specification. Only its first
capacity entries are retained. The final marker summarizes precisely the
dropped suffix, regardless of which stage produced an entry. -/

namespace RustM3

open Aeneas.Std katlang_kernel diagnostics

theorem open_sink (limit : Usize) :
    ∃ n, Notices.new limit = .ok n ∧ Retains n [] limit.val :=
  ⟨_,rfl,⟨rfl, by simp, by simp [marker], by simp, rfl, rfl, rfl⟩⟩

private theorem emptyMarker (ds : List Diagnostic) :
    marker ds = none ↔ ds = [] := by
  cases ds <;> simp [marker]
  split <;> simp

private theorem warningMarker (ds : List Diagnostic) (d : Diagnostic) (warn : d.severity = .Warning) :
    marker (ds ++ [d]) = if ds = [] then some .Warning else marker ds := by
  cases ds <;> simp [marker,errorBit,warn]

private theorem errorMarker (ds : List Diagnostic) (d : Diagnostic) (err : d.severity = .Error) :
    marker (ds ++ [d]) = some .Error := by
  simp [marker,errorBit,err]

set_option maxHeartbeats 3200000 in
theorem limits_append (history : List Diagnostic) (d : Diagnostic) :
    Limits.including (limits history) d.issue = .ok (limits (history ++ [d])) := by
  obtain ⟨why,loc,severity⟩ := d
  cases why with
  | SourceLength n => simp [Limits.including,limits]
  | Lexical f => simp [Limits.including,limits]
  | Syntax problem => cases problem <;> simp [Limits.including,limits]

private theorem keepFirst (n : Option Diagnostic) (d : Diagnostic) :
    (if core.option.Option.is_none n then Result.ok (some d) else .ok n) =
      Result.ok (n.or (some d)) := by
  cases n <;> rfl

theorem record (n : Notices) (history : List Diagnostic) (limit : Nat) (d : Diagnostic)
    (prev : Retains n history limit) (space : history.length < Usize.max) :
    ∃ m, Notices.report n d.issue d.severity d.location = .ok m ∧
      Retains m (history ++ [d]) limit := by
  have count := prev.errors
  have len : n.prefix.val.length = min limit history.length := by simp [prev.stored]
  have lt : n.errors.val + (1#usize).val ≤ Usize.max := by
    have := List.countP_le_length (p := errorBit) (l := history)
    simp; omega
  have inc := add_val _ _ lt
  have step : (core.num.Usize.saturating_add n.count 1#usize).val = (history ++ [d]).length := by
    rw [add_val _ _ (by simp [prev.total,space])]
    simp [prev.total]
  have cap := prev.bound
  rcases d with ⟨issue,loc,level⟩
  have seen : Limits.including n.limits issue =
      .ok (limits (history ++ [⟨issue,loc,level⟩])) := by
    rw [prev.recorded]
    exact limits_append history ⟨issue,loc,level⟩
  by_cases room : history.length < limit
  · have yes : alloc.vec.Vec.len n.prefix < n.capacity := by
      simp only [UScalar.lt_equiv]
      simp [len,cap,room]
    have full := List.take_of_length_le (le_of_lt room)
    have nil := List.drop_eq_nil_of_le (le_of_lt room)
    have missed := prev.missing
    rw [nil] at missed
    have saved := prev.stored
    rw [full] at saved
    obtain ⟨v,push,eq⟩ := RustM2.push n.prefix ⟨issue,loc,level⟩ (by omega)
    have whole : (history ++ [⟨issue,loc,level⟩] : List Diagnostic).length ≤ limit := by simp; omega
    cases level <;>
      simp only [Notices.report,seen,lift,bind_ok,keepFirst,ite_true, Bool.false_eq_true,ite_false,yes,push] <;>
      refine ⟨_,rfl,⟨cap,?_,?_,?_,rfl,step,?_⟩⟩
    all_goals first
      | exact (eq.trans (by rw [saved])).trans (List.take_of_length_le whole).symm
      | rw [List.drop_eq_nil_of_le whole]; exact missed
      | simp [inc,count,List.countP_append,errorBit, List.find?_append, ← prev.first]
  have no : ¬ alloc.vec.Vec.len n.prefix < n.capacity := by
    simp [UScalar.lt_equiv,len,cap]; omega
  have within := Nat.le_of_not_gt room
  have kept (x : Diagnostic) : (history ++ [x]).take limit = n.prefix.val := by
    rw [List.take_append_of_le_length within,prev.stored]
  cases level
  · by_cases miss : n.dropped = none
    · have none := emptyMarker _ |>.mp (prev.missing.symm.trans miss)
      simp only [Notices.report,seen,lift,bind_ok,keepFirst,Bool.false_eq_true,ite_false,no]
      simp only [ite_eq_left (show core.option.Option.is_none n.dropped = true by
        simp [core.option.Option.is_none,miss])]
      refine ⟨_,rfl,⟨cap,(kept _).symm,?_,?_,rfl,step,?_⟩⟩
      · simp [List.drop_append_of_le_length within,none,marker,errorBit]
      · simp [count,List.countP_append,errorBit]
      · simp [List.find?_append, ← prev.first, errorBit]
    · have some := mt (emptyMarker _).mpr (show marker (history.drop limit) ≠ none by
        rwa [← prev.missing])
      simp only [Notices.report,seen,lift,bind_ok,keepFirst,Bool.false_eq_true,ite_false,no]
      simp only [ite_eq_right (show ¬core.option.Option.is_none n.dropped = true by
        simp [core.option.Option.is_none,miss])]
      refine ⟨_,rfl,⟨cap,(kept _).symm,?_,?_,rfl,step,?_⟩⟩
      · rw [List.drop_append_of_le_length within,warningMarker _ _ rfl,ite_eq_right some]
        exact prev.missing
      · simp [count,List.countP_append,errorBit]
      · simp [List.find?_append, ← prev.first, errorBit]
  · simp only [Notices.report,seen,lift,bind_ok,keepFirst,ite_true,no,ite_false,ite_self]
    refine ⟨_,rfl,⟨cap,(kept _).symm,?_,?_,rfl,step,?_⟩⟩
    · rw [List.drop_append_of_le_length within,errorMarker _ _ rfl]
    · simp [inc,count,List.countP_append,errorBit]
    · simp [List.find?_append, ← prev.first,errorBit]

theorem blocking (n : Notices) {ds : List Diagnostic} {limit : Nat} (h : Retains n ds limit) :
    Notices.blocked n = .ok (ds.any errorBit) := by
  apply congrArg Result.ok
  apply Bool.eq_iff_iff.mpr
  simp [bne_iff_ne,RustM2.eqval,h.errors]

end RustM3
