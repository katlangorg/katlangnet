import Proofs.M4.SourceKeyReads

/-! A family key describes every written arm. A pending body still
supplies its identity and wiring. The proof never asks for a table
entry for the skipped body. -/

namespace RustM4.SourceAdmission.Tracker

open Aeneas.Std katlang_kernel RustM2 Written Written.Keys

variable {g : graph.Graph} {s : admission.written.Shapes} {l : Written.Keys.Labels}
  {k r : catalog.Key} {acc : Slice host.Access}

private theorem arms {xs : List graph.Arm} {it} (tail : Rest it xs)
    (ok : Catalogued s) (mark : Marked s l)
    (call : admission.written.Shapes.family_loop it s g k = .ok r) :
    r.symbols.val = k.symbols.val ++ xs.flatMap (arm g l) ∧ r.coefficients = k.coefficients := by
  induction xs generalizing it k with
  | nil =>
    rw [admission.written.Shapes.family_loop,exhausted tail,bind_ok] at call
    cases Result.ok_injective call
    simp
  | cons a xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [admission.written.Shapes.family_loop,get,bind_ok] at call
    obtain ⟨_,read,call⟩ := returned call
    obtain ⟨_,push,call⟩ := returned call
    obtain ⟨_,block,call⟩ := returned call
    obtain ⟨code,nums⟩ := nested block
    obtain ⟨words,last⟩ := ih rest call
    have entry := label ok mark (tag := 2#usize) (i := a.patterns) read
    exact ⟨by simp [words,code,Access.Root.appended push,arm,entry],last.trans nums⟩

theorem family {i : graph.Instance} (ok : Catalogued s)
    (call : admission.written.Shapes.family s g i = .ok r) :
    Described g acc s 4#usize i r := by
  rw [admission.written.Shapes.family,newKey,bind_ok] at call
  obtain ⟨a,get,call⟩ := returned call
  have read := (Admit.body_iff g _ _).mp get
  have start := rest_start (alloc.vec.Vec.deref a.arms)
  rw [deref_val] at start
  simp only [core.slice.Slice.iter,bind_ok] at call
  intro l mark
  obtain ⟨words,nums⟩ := arms start ok mark call
  simp [description,fields,read,words,nums,blank]

end RustM4.SourceAdmission.Tracker
