import Proofs.M4.SourceKeyReads

/-! The returned key records the original tags, operands, argument
presence and fallback addresses. Comparison operators keep their order. -/

namespace RustM4.SourceAdmission.Tracker

open Aeneas.Std katlang_kernel RustM2 Written Written.Keys

variable {g : graph.Graph} {s : admission.written.Shapes} {l : Written.Keys.Labels}
  {k r : catalog.Key} {acc : Slice host.Access}

private theorem links {xs : List graph.Link} {it} (tail : Rest it xs)
    (ok : Catalogued s) (mark : Marked s l)
    (call : admission.written.Shapes.expression_loop it s k = .ok r) :
    r.symbols.val = k.symbols.val ++ xs.flatMap (step l) ∧ r.coefficients = k.coefficients := by
  induction xs generalizing it k with
  | nil =>
    rw [admission.written.Shapes.expression_loop,exhausted tail,bind_ok] at call
    cases Result.ok_injective call
    simp
  | cons x xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [admission.written.Shapes.expression_loop,get,bind_ok] at call
    simp [lift,op,admission.written.Shapes.node] at call
    obtain ⟨_,read,call⟩ := returned call
    obtain ⟨_,pair,call⟩ := returned call
    obtain ⟨code,same⟩ := tag pair
    obtain ⟨words,last⟩ := ih rest call
    exact ⟨by simp [words,step,code,label ok mark read],last.trans same⟩

set_option maxHeartbeats 1800000 in
theorem expression {i : graph.Node} (ok : Catalogued s)
    (run : admission.written.Shapes.expression s g i = .ok r) :
    Described g acc s 0#usize i r := by
  rw [admission.written.Shapes.expression,newKey,bind_ok] at run
  obtain ⟨e,get,call⟩ := returned run
  have read := (Admit.expr_iff g _ _).mp get
  intro l mark
  simp [description,read,fields]
  cases kind : e.term <;> rw [kind] at call
  case Number =>
    obtain ⟨_,sym,call⟩ := returned call
    obtain ⟨_,num,call⟩ := returned call
    cases Result.ok_injective call
    simp [term,Access.Root.appended sym,Access.Root.appended num,blank]
  case Text | Read | Parameter =>
    obtain ⟨words,nums⟩ := tag call
    simp [term,words,nums,blank]
  case Boolean b =>
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at call
    all_goals
      obtain ⟨_,sym,call⟩ := returned call
      cases Result.ok_injective call
      simp [term,Access.Root.appended sym,blank]
  case Empty | Hole =>
    obtain ⟨_,sym,call⟩ := returned call
    cases Result.ok_injective call
    simp [term,Access.Root.appended sym,blank]
  case Block =>
    obtain ⟨_,sym,call⟩ := returned call
    obtain ⟨words,nums⟩ := nested call
    simp [term,words,nums,Access.Root.appended sym,blank]
  case Grace =>
    simp only [admission.written.Shapes.node] at call
    obtain ⟨_,inner,call⟩ := returned call
    obtain ⟨_,first,call⟩ := returned call
    obtain ⟨_,left,call⟩ := returned call
    obtain ⟨_,right,call⟩ := returned call
    obtain ⟨words,nums⟩ := tag first
    cases Result.ok_injective call
    simp [term,words,nums,Access.Root.appended left,Access.Root.appended right,
      label ok mark inner,blank]
  case Capture | List | Spread =>
    obtain ⟨_,child,call⟩ := returned call
    obtain ⟨words,nums⟩ := tag call
    first | rw [admission.written.Shapes.rows] at child | rw [admission.written.Shapes.node] at child
    simp [term,words,nums,label ok mark child,blank]
  case Call | Select =>
    simp only [admission.written.Shapes.rows,admission.written.Shapes.node] at call
    obtain ⟨_,head,call⟩ := returned call
    obtain ⟨_,first,call⟩ := returned call
    obtain ⟨_,args,call⟩ := returned call
    obtain ⟨_,push,call⟩ := returned call
    obtain ⟨words,nums⟩ := tag first
    cases Result.ok_injective call
    simp [term,words,nums,label ok mark head,label ok mark args,Access.Root.appended push,blank]
  case Dot _ _ _ args _ =>
    simp only [admission.written.Shapes.node] at call
    obtain ⟨_,recv,call⟩ := returned call
    obtain ⟨_,first,call⟩ := returned call
    obtain ⟨_,title,call⟩ := returned call
    obtain ⟨_,back,call⟩ := returned call
    obtain ⟨_,push,call⟩ := returned call
    obtain ⟨words,nums⟩ := tag first
    cases args with
    | none =>
      cases Result.ok_injective call
      simp [term,words,nums,label ok mark recv,label ok mark back,
        Access.Root.appended push,Access.Root.appended title,blank]
    | some row =>
      obtain ⟨_,more,call⟩ := returned call
      obtain ⟨_,add,call⟩ := returned call
      cases Result.ok_injective call
      have atRow := label ok mark (tag := 1#usize) (i := row) more
      simp [term,words,nums,label ok mark recv,label ok mark back,atRow,
        Access.Root.appended push,Access.Root.appended title,Access.Root.appended add,blank]
  case Unary =>
    simp [lift,op,admission.written.Shapes.node] at call
    obtain ⟨_,first,call⟩ := returned call
    obtain ⟨_,arg,call⟩ := returned call
    obtain ⟨_,push,call⟩ := returned call
    obtain ⟨words,nums⟩ := tag first
    cases Result.ok_injective call
    simp [term,words,nums,label ok mark arg,Access.Root.appended push,blank]
  case Binary =>
    simp [lift,op,admission.written.Shapes.node] at call
    obtain ⟨_,first,call⟩ := returned call
    obtain ⟨_,left,call⟩ := returned call
    obtain ⟨_,push,call⟩ := returned call
    obtain ⟨_,right,call⟩ := returned call
    obtain ⟨_,add,call⟩ := returned call
    obtain ⟨words,nums⟩ := tag first
    cases Result.ok_injective call
    simp [term,words,nums,label ok mark left,label ok mark right,
      Access.Root.appended push,Access.Root.appended add,blank]
  case Comparison _ idx =>
    simp only [admission.written.Shapes.node,fetch,deref_val,bind_ok] at call
    obtain ⟨_,head,call⟩ := returned call
    obtain ⟨_,first,call⟩ := returned call
    obtain ⟨words,nums⟩ := tag first
    cases atLinks : g.links.val[idx.val]? with
    | none =>
      rw [atLinks] at call
      cases Result.ok_injective call
      simp [term,words,nums,label ok mark head,atLinks,blank]
    | some xs =>
      simp only [atLinks,core.slice.Slice.iter,bind_ok] at call
      have tail := rest_start (alloc.vec.Vec.deref xs)
      rw [deref_val] at tail
      obtain ⟨code,last⟩ := links tail ok mark call
      simp [term,atLinks,code,last,words,nums,label ok mark head,blank]

end RustM4.SourceAdmission.Tracker
