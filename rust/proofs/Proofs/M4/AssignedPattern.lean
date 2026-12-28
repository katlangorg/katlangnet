import Proofs.M4.AssignedRows

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel RustM2 Structural

variable {g : graph.Graph} {acc : Slice host.Access} {s : admission.written.Shapes}
  {l : Labels} {k : catalog.Key} {n : Nat}

theorem pair (k : catalog.Key) (a b : Usize) (width : k.symbols.val.length + 2 ≤ Usize.max) :
    ∃ r, admission.written.tag k a b = .ok r ∧ r.symbols.val = k.symbols.val ++ [a,b] ∧
      r.coefficients = k.coefficients := by
  obtain ⟨x,first,one⟩ := RustM2.push k.symbols a (by omega)
  obtain ⟨y,second,two⟩ := RustM2.push x b (by simp [one];omega)
  exact ⟨⟨y,k.coefficients⟩,by simp [admission.written.tag,first,second],
    by simp [two,one],rfl⟩

theorem patternStep {p : graph.Pattern} (ok : Catalogued s)
    (child : AvailablePart g s (subgroup p).part)
    (width : k.symbols.val.length + 2 ≤ Usize.max)
    (nums : k.coefficients.val.length < Usize.max) :
    ∃ r, admission.written.Shapes.pattern s k p = .ok r ∧
      ∀ l, Marked s l → r.symbols.val = k.symbols.val ++ (slot l p).1 ∧
        r.coefficients.val = k.coefficients.val ++ (slot l p).2 := by
  cases kind : p.kind with
  | Bind b =>
    let value : Usize := match b.mode with
      | .Normal => 0#usize
      | .Collecting => 1#usize
      | .Meta => 2#usize
    obtain ⟨v,run,eq,other⟩ := pair k value b.name width
    refine ⟨v,?_,?_⟩
    · cases attr : b.mode <;> simp [attr,value] at run <;>
        simp [admission.written.Shapes.pattern,kind,attr,run]
    intro l _
    cases attr : b.mode <;> simp [slot,kind,eq,other,value,attr]
  | Sequence p =>
    have ready : Known s 2#usize p := by simpa [subgroup,kind,bare,AvailablePart] using child
    obtain ⟨x,yes⟩ := ready
    obtain ⟨v,run,eq,other⟩ := pair k 3#usize x width
    exact ⟨v,by simp [admission.written.Shapes.pattern,kind,parameters ok.addresses yes,run],
      fun l marked => by simp [slot,kind,eq,other,marked _ _ _ yes]⟩
  | List p =>
    have ready : Known s 2#usize p := by simpa [subgroup,kind,bare,AvailablePart] using child
    obtain ⟨x,yes⟩ := ready
    obtain ⟨v,run,eq,other⟩ := pair k 4#usize x width
    exact ⟨v,by simp [admission.written.Shapes.pattern,kind,parameters ok.addresses yes,run],
      fun l marked => by simp [slot,kind,eq,other,marked _ _ _ yes]⟩
  | Unpack p =>
    have ready : Known s 2#usize p := by simpa [subgroup,kind,bare,AvailablePart] using child
    obtain ⟨x,yes⟩ := ready
    obtain ⟨v,run,eq,other⟩ := pair k 5#usize x width
    exact ⟨v,by simp [admission.written.Shapes.pattern,kind,parameters ok.addresses yes,run],
      fun l marked => by simp [slot,kind,eq,other,marked _ _ _ yes]⟩
  | Number x =>
    obtain ⟨v,run,eq,other⟩ := number_pattern kind s k (by omega) nums
    exact ⟨v,run,fun _ _ => by simp [slot,kind,eq,other]⟩
  | Text x =>
    obtain ⟨v,run,eq,other⟩ := pair k 7#usize x width
    exact ⟨v,by simp [admission.written.Shapes.pattern,kind,run],
      fun _ _ => by simp [slot,kind,eq,other]⟩
  | Boolean b =>
    obtain ⟨v,run,eq⟩ := RustM2.push k.symbols (if b then 8#usize else 9#usize) (by omega)
    refine ⟨⟨v,k.coefficients⟩,?_,fun _ _ => by simp [slot,kind,eq]⟩
    cases b <;> simp at run <;> simp [admission.written.Shapes.pattern,kind,run]

theorem slotCost (l : Labels) (p : graph.Pattern) :
    (slot l p).1.length ≤ 2 ∧ (slot l p).2.length ≤ 1 := by
  cases kind : p.kind <;> simp [slot,kind]

end RustM4.Written.Keys
