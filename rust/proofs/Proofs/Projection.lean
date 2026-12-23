import Relations.Embedding
import Proofs.Lexemes

/-! Indexed access and projection at the actual M3 → M2 boundary. -/

namespace RustM3.Fragment

open Aeneas.Std katlang_kernel RustM2

variable {t : raw.Tree} {b : raw.Bundle} {n : raw.Node}

theorem Node.get {form s w} (h : Node t n form s w) :
    ∃ c, raw.Tree.expr t n = .ok ⟨form,some s,some w,c⟩ := by
  obtain ⟨c,atN⟩ := h
  exact ⟨c,by simp [raw.Tree.expr,readAt,atN]⟩

theorem Fields.size {xs} (h : Fields t b xs) :
    ∃ i, raw.Tree.size t b = .ok i ∧ i.val = xs.length := by
  obtain ⟨v,hv,rfl⟩ := h
  exact ⟨alloc.vec.Vec.len v,by simp [raw.Tree.size,readAt,hv],by simp⟩

theorem Fields.empty (h : Fields t b []) :
    raw.Tree.size t b = .ok 0#usize := by
  obtain ⟨i,get,len⟩ := h.size
  exact get.trans (congrArg Result.ok (UScalar.eq_of_val_eq len))

theorem Fields.item {xs} (h : Fields t b xs) (i : Usize) :
    raw.Tree.item t b i = .ok xs[i.val]? := by
  obtain ⟨v,hv,rfl⟩ := h
  simp only [raw.Tree.item,readAt,deref_val,hv,bind_ok]
  cases v.val[i.val]? <;> rfl

theorem Fields.only (h : Fields t b [n]) :
    raw.Tree.only t b = .ok (some n) := by
  obtain ⟨i,get,len⟩ := h.size
  have one : i = 1#usize := UScalar.eq_of_val_eq len
  simp [raw.Tree.only,get,one,h.item]

theorem Expression.get {arg e} (h : Expression t arg n e) :
    syntax.expression t n arg = .ok (.Ok e) := by
  cases h with
  | @literal _ _ v _ expr =>
    obtain ⟨_,get⟩ := expr.get
    cases v <;> simp [syntax.expression,get,constant]
  | param expr =>
    obtain ⟨_,get⟩ := expr.get
    simp [syntax.expression,get]
  | call expr named args =>
    obtain ⟨_,get⟩ := expr.get
    obtain ⟨_,callee⟩ := Node.get named
    simp [syntax.expression,get,callee,args.empty]

private theorem parameters_loop {xs ps} (all : List.Forall₂ Parameter xs ps)
    (it : Iter raw.Pattern) (rest : Rest it xs) (acc : Vec syntax.Parameter)
    (bound : acc.val.length + ps.length ≤ Usize.max) :
    ∃ r, syntax.parameters_loop it acc = .ok (.Ok r) ∧ r.val = acc.val ++ ps := by
  induction all generalizing it acc with
  | nil =>
    rw [syntax.parameters_loop,exhausted rest]
    exact ⟨acc,by simp,by simp⟩
  | @cons p a xs ps h _ ih =>
    obtain ⟨j,get,tail⟩ := more rest
    simp only [List.length_cons] at bound
    obtain ⟨w,add,hw⟩ := RustM2.push acc a (by omega)
    obtain ⟨r,run,eq⟩ := ih j tail w (by rw [hw,List.length_append];simp;omega)
    refine ⟨r,?_,by simp [eq,hw]⟩
    rw [syntax.parameters_loop,get]
    cases h <;> simp [add,run]

theorem parameters {id} (ps : Vec syntax.Parameter) (h : Formals t id ps.val) :
    syntax.parameters t id = .ok (.Ok ps) := by
  obtain ⟨v,hv,all⟩ := h
  have rest : Rest ⟨alloc.vec.Vec.deref v,0⟩ v.val := by simp [Rest]
  obtain ⟨r,run,eq⟩ := parameters_loop all _ rest (alloc.vec.Vec.new _)
    (by simp)
  have he := alloc.vec.Vec.ext r ps (by simpa using eq)
  simp [syntax.parameters,raw.Tree.pattern_list,readAt,hv,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    run,he]

private theorem argument_step {a} (h : Argument t n a) (i : Usize)
    (get : raw.Tree.item t b i = .ok (some n))
    (v w : Vec syntax.Argument) (add : alloc.vec.Vec.push v a = .ok w) :
    syntax.arguments_loop i t b v =
      syntax.arguments_loop (core.num.Usize.saturating_add i 1#usize) t b w := by
  rw [syntax.arguments_loop,get]
  cases h with
  | spread expr node =>
    obtain ⟨_,read⟩ := node.get
    simp [read,expr.get,add,lift]
  | one expr =>
    have term := expr.get
    cases expr with
    | @literal _ _ v _ expr =>
      obtain ⟨_,read⟩ := expr.get
      cases v <;> simp [read,constant,term,add,lift]
    | call expr _ _ =>
      obtain ⟨_,read⟩ := expr.get
      simp [read,term,add,lift]

private theorem arguments_loop {ns args} (all : List.Forall₂ (Argument t) ns args)
    {xs} (fields : Fields t b xs) (i : Usize) (rest : xs.drop i.val = ns)
    (acc : Vec syntax.Argument) (index : i.val = acc.val.length)
    (bound : acc.val.length + args.length ≤ Usize.max) :
    ∃ r, syntax.arguments_loop i t b acc = .ok (.Ok r) ∧ r.val = acc.val ++ args := by
  have atI : raw.Tree.item t b i = .ok ns.head? := by
    rw [fields.item,←rest,List.head?_drop]
  induction all generalizing i acc with
  | nil =>
    rw [syntax.arguments_loop,atI]
    exact ⟨acc,by simp,by simp⟩
  | @cons n a ns args h _ ih =>
    simp only [List.length_cons] at bound
    obtain ⟨w,add,hw⟩ := RustM2.push acc a (by omega)
    let j := core.num.Usize.saturating_add i 1#usize
    have jv : j.val = i.val+1 := Lex.after _ (by omega)
    have more : xs.drop j.val = ns := by
      rw [jv,←List.drop_drop,rest]; rfl
    have next : raw.Tree.item t b j = .ok ns.head? := by
      rw [fields.item,←more,List.head?_drop]
    obtain ⟨r,run,eq⟩ := ih j more w (by simp [hw,index,jv]) (by simp [hw];omega) next
    exact ⟨r,(argument_step h i atI acc w add).trans run,by simp [eq,hw]⟩

theorem arguments (args : Vec syntax.Argument) (h : Actuals t b args.val) :
    syntax.arguments t b = .ok (.Ok args) := by
  obtain ⟨ns,fields,all⟩ := h
  obtain ⟨r,run,eq⟩ := arguments_loop all fields 0#usize (by simp)
    (alloc.vec.Vec.new _) (by simp) (by simp)
  have he := alloc.vec.Vec.ext r args (by simpa using eq)
  exact run.trans (by rw [he])

theorem Scope.get {id ds} (h : Scope t id ds n) :
    ∃ s, raw.Tree.scope t id = .ok s ∧ s.written_block = false ∧
      raw.Tree.size t s.opens = .ok 0#usize ∧ s.declarations.val = ds ∧
      raw.Tree.only t s.output = .ok (some n) := by
  obtain ⟨s,get,written,opens,decls,row⟩ := h
  exact ⟨s,by simp [raw.Tree.scope,readAt,get],written,opens.empty,decls,row.only⟩

theorem application {id a} (group : Group t id a) (call : Invocation t n a) :
    syntax.application t (.Clauses id) n = .ok (.Ok (.Application a)) := by
  obtain ⟨g,c,get,kind,mark,_,decls,h⟩ := group
  obtain ⟨callee,bundle,expr,named,slots⟩ := call
  obtain ⟨_,read⟩ := expr.get
  obtain ⟨_,lookup⟩ := Node.get named
  obtain ⟨item,body,line⟩ := h.row
  obtain ⟨s,scope,written,opens,ds,row⟩ := body.get
  have empty : alloc.vec.Vec.is_empty s.declarations = .ok true := by
    simp [alloc.vec.Vec.is_empty,ds]
  have no : raw.Tree.declares t c.body = .ok false := by
    simp [raw.Tree.declares,scope,empty,opens]
  simp [syntax.application,readAt,get,kind,mark,core.option.Option.is_some,decls,scope,written,
    no,row,read,lookup,parameters _ h.parameters,line.get,arguments _ slots,h.id]

theorem project {doc w} (h : Represents doc w) :
    syntax.project doc = .ok (.Ok w) := by
  obtain ⟨root,someRoot,shape⟩ := h
  cases shape with
  | @literal _ v _ scope expr =>
    obtain ⟨s,get,_,opens,ds,row⟩ := scope.get
    obtain ⟨_,read⟩ := expr.get
    cases v <;> simp [syntax.project,someRoot,get,opens,ds,row,readAt,read,constant,UScalar.lt_equiv]
  | call scope group call =>
    obtain ⟨s,get,_,opens,ds,row⟩ := scope.get
    simp [syntax.project,someRoot,get,opens,ds,row,readAt,UScalar.lt_equiv,application group call]

end RustM3.Fragment
