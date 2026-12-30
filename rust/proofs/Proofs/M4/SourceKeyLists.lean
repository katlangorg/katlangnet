import Proofs.M4.SourceKeyReads

/-! Successful pattern and row loops give both the symbolic labels and
the full numeric records. No upper estimate on key lengths is used. -/

namespace RustM4.SourceAdmission.Tracker

open Aeneas.Std katlang_kernel RustM2 Written Written.Keys

variable {g : graph.Graph} {s : admission.written.Shapes} {l : Written.Keys.Labels}
  {k r : catalog.Key} {acc : Slice host.Access}

private theorem pattern {p : graph.Pattern} (ok : Catalogued s) (mark : Marked s l)
    (call : admission.written.Shapes.pattern s k p = .ok r) :
    r.symbols.val = k.symbols.val ++ (slot l p).1 ∧
      r.coefficients.val = k.coefficients.val ++ (slot l p).2 := by
  rw [admission.written.Shapes.pattern] at call
  cases kind : p.kind <;> rw [kind] at call
  case Bind b =>
    cases mode : b.mode <;> simp only [mode,bind_ok] at call
    all_goals
      obtain ⟨words,nums⟩ := tag call
      simp [words,nums,slot,kind,mode]
  case Number x =>
    obtain ⟨_,sym,call⟩ := returned call
    obtain ⟨_,num,call⟩ := returned call
    cases Result.ok_injective call
    simp [slot,kind,Access.Root.appended sym,Access.Root.appended num]
  case Boolean b =>
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at call
    all_goals
      obtain ⟨_,sym,call⟩ := returned call
      cases Result.ok_injective call
      simp [slot,kind,Access.Root.appended sym]
  case Text =>
    obtain ⟨words,nums⟩ := tag call
    simp [words,nums,slot,kind]
  all_goals
    obtain ⟨_,read,call⟩ := returned call
    obtain ⟨words,nums⟩ := tag call
    simp only [admission.written.Shapes.list] at read
    simp [slot,kind,words,nums,label ok mark read]

theorem patterns {xs : List graph.Pattern} {it} (tail : Rest it xs)
    (ok : Catalogued s) (mark : Marked s l)
    (call : admission.written.Shapes.visit_loop1 it s k = .ok r) :
    r.symbols.val = k.symbols.val ++ (patternFields l xs).1 ∧
      r.coefficients.val = k.coefficients.val ++ (patternFields l xs).2 := by
  induction xs generalizing it k with
  | nil =>
    rw [admission.written.Shapes.visit_loop1,exhausted tail,bind_ok] at call
    cases Result.ok_injective call
    simp [patternFields]
  | cons p xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [admission.written.Shapes.visit_loop1,get,bind_ok] at call
    obtain ⟨_,step,call⟩ := returned call
    obtain ⟨one,two⟩ := pattern ok mark step
    obtain ⟨words,nums⟩ := ih rest call
    simp [patternFields] at words nums ⊢
    simp [words,nums,one,two]

theorem entries {xs : List graph.Node} {it} (tail : Rest it xs)
    (ok : Catalogued s) (mark : Marked s l)
    (call : admission.written.Shapes.visit_loop0 it s k = .ok r) :
    r.symbols.val = k.symbols.val ++ xs.map (l 0#usize) ∧ r.coefficients = k.coefficients := by
  induction xs generalizing it k with
  | nil =>
    rw [admission.written.Shapes.visit_loop0,exhausted tail,bind_ok] at call
    cases Result.ok_injective call
    simp
  | cons i xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [admission.written.Shapes.visit_loop0,get,bind_ok] at call
    obtain ⟨_,read,call⟩ := returned call
    obtain ⟨_,push,call⟩ := returned call
    obtain ⟨words,nums⟩ := ih rest call
    have entry := label ok mark (tag := 0#usize) (i := i) read
    exact ⟨by simp [words,Access.Root.appended push,entry],nums⟩

end RustM4.SourceAdmission.Tracker
