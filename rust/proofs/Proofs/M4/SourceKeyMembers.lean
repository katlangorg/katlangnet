import Proofs.M4.SourceKeyReads

/-! A source submission carries no host access records. Its member keys
still record visibility, the default access word and the nested block. -/

namespace RustM4.SourceAdmission.Tracker

open Aeneas.Std katlang_kernel RustM2 Written Written.Keys

variable {g : graph.Graph} {s : admission.written.Shapes} {l : Written.Keys.Labels}
  {k r : catalog.Key} {acc : Slice host.Access}

private theorem absent {m : graph.Member} (empty : acc.val = [])
    (call : admission.written.metadata k acc m = .ok r) :
    r.symbols.val = k.symbols.val ++ [0#usize] ∧ r.coefficients = k.coefficients := by
  simp only [admission.written.metadata,fetch,bind_ok,empty,List.getElem?_nil] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨Access.Root.appended push,rfl⟩

private theorem members {xs : List graph.Member} {it} (tail : Rest it xs)
    (empty : acc.val = [])
    (call : admission.written.declarations_loop it g acc k = .ok r) :
    r.symbols.val = k.symbols.val ++ xs.flatMap (declaration g acc) ∧
      r.coefficients = k.coefficients := by
  induction xs generalizing it k with
  | nil =>
    rw [admission.written.declarations_loop,exhausted tail,bind_ok] at call
    cases Result.ok_injective call
    simp
  | cons m xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [admission.written.declarations_loop,get,bind_ok] at call
    obtain ⟨p,prop,call⟩ := returned call
    have read := (Admit.property_iff g _ _).mp prop
    obtain ⟨_,title,call⟩ := returned call
    cases pub : p.public <;> simp only [pub,Bool.false_eq_true,ite_false,ite_true] at call
    all_goals
      obtain ⟨_,flag,call⟩ := returned call
      obtain ⟨_,access,call⟩ := returned call
      obtain ⟨_,block,call⟩ := returned call
      obtain ⟨word,same⟩ := absent empty access
      obtain ⟨code,nums⟩ := nested block
      obtain ⟨words,last⟩ := ih rest call
      refine ⟨?_,last.trans (nums.trans same)⟩
      simp [words,code,word,Access.Root.appended flag,Access.Root.appended title,
        declaration,read,pub,empty,metadata]

theorem declarations {i : graph.Instance} (empty : acc.val = [])
    (call : admission.written.declarations g acc i = .ok r) :
    Described g acc s 3#usize i r := by
  rw [admission.written.declarations,newKey,bind_ok] at call
  obtain ⟨a,get,call⟩ := returned call
  have read := (Admit.body_iff g _ _).mp get
  have start := rest_start (alloc.vec.Vec.deref a.properties)
  rw [deref_val] at start
  simp only [core.slice.Slice.iter,bind_ok] at call
  obtain ⟨words,nums⟩ := members start empty call
  intro _ _
  simp [description,fields,read,words,nums,blank]

end RustM4.SourceAdmission.Tracker
