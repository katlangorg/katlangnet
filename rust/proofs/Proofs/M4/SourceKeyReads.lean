import Proofs.M4.SourceTracker

/-! A successful lookup cannot have taken the missing-key panic.
Read the label from the aligned index. For a returned nested block
recover all its words directly from the pushes, including its wiring. -/

namespace RustM4.SourceAdmission.Tracker

open Aeneas.Std katlang_kernel RustM2 Written Written.Keys

variable {g : graph.Graph} {s : admission.written.Shapes} {l : Written.Keys.Labels}
  {k r : catalog.Key} {acc : Slice host.Access}

theorem label {tag i x : Usize} (ok : Catalogued s) (mark : Marked s l)
    (read : admission.written.Shapes.at s tag i = .ok x) : l tag i = x := by
  obtain ⟨o,call,exactly⟩ := Ownership.indexed ok.addresses tag i
  rw [admission.written.Shapes.at,call,bind_ok] at read
  cases o with
  | none => simp at read
  | some y =>
    cases Result.ok_injective read
    exact mark _ _ _ ((exactly x).mp rfl)

theorem tag {i x : Usize} (run : admission.written.tag k i x = .ok r) :
    r.symbols.val = k.symbols.val ++ [i,x] ∧ r.coefficients = k.coefficients := by
  rw [admission.written.tag] at run
  obtain ⟨_,first,run⟩ := returned run
  obtain ⟨_,second,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨by simp [Access.Root.appended first,Access.Root.appended second],rfl⟩

set_option maxHeartbeats 800000 in
theorem nested {i : graph.Instance} (call : admission.written.block g k i = .ok r) :
    r.symbols.val = k.symbols.val ++ parentage g i ∧ r.coefficients = k.coefficients := by
  rw [admission.written.block] at call
  obtain ⟨a,get,run⟩ := returned call
  have read := (Admit.body_iff g _ _).mp get
  cases kind : a.kind <;> rw [kind] at run
  all_goals
    obtain ⟨_,one,run⟩ := returned run
    obtain ⟨_,two,run⟩ := returned run
    cases parent : a.parent <;> rw [parent] at run
    · obtain ⟨_,three,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨by simp [Access.Root.appended three,Access.Root.appended two,
        Access.Root.appended one,parentage,read,blockCode,kind,native,wire,parent],rfl⟩
    · obtain ⟨_,three,run⟩ := returned run
      obtain ⟨_,four,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨by simp [Access.Root.appended four,Access.Root.appended three,
        Access.Root.appended two,Access.Root.appended one,parentage,read,blockCode,
        kind,native,wire,parent],rfl⟩

end RustM4.SourceAdmission.Tracker
