import Proofs.Projection.Terms

/-! Read every parameter in source order. Reject meta and structural patterns at this projection. -/

namespace RustM3.Projection

open Aeneas.Std katlang_kernel RustM2 RustM3.Fragment

section

variable {t : raw.Tree} {id : raw.Patterns} {v : Vec syntax.Parameter}

private theorem slots {xs} (it : Iter raw.Pattern) (rest : Rest it xs)
    (acc : Vec syntax.Parameter) (room : acc.val.length + xs.length ≤ Usize.max)
    (run : syntax.parameters_loop it acc = .ok (.Ok v)) :
    ∃ ys, v.val = acc.val ++ ys ∧ List.Forall₂ Fragment.Parameter xs ys := by
  induction xs generalizing it acc with
  | nil =>
    rw [syntax.parameters_loop,exhausted rest] at run
    simp at run
    exact ⟨[],by simp [run],.nil⟩
  | cons p xs ih =>
    obtain ⟨j,get,tail⟩ := more rest
    simp only [List.length_cons] at room
    have step {a : syntax.Parameter} (hp : Fragment.Parameter p a)
        (eq : syntax.parameters_loop it acc = (do
            let w ← alloc.vec.Vec.push acc a
            syntax.parameters_loop j w)) :
        ∃ ys, v.val = acc.val ++ ys ∧ List.Forall₂ Fragment.Parameter (p::xs) ys := by
      obtain ⟨w,add,hw⟩ := RustM2.push acc a (by omega)
      rw [eq,add] at run
      simp only [bind_ok] at run
      obtain ⟨ys,here,all⟩ := ih j tail w (by simp [hw];omega) run
      exact ⟨a::ys,by simp [here,hw],.cons hp all⟩
    cases p with
    | Bind b =>
      rcases b with ⟨s,k⟩
      cases k with
      | Fixed => apply step .fixed;rw [syntax.parameters_loop,get];simp only [bind_ok];rfl
      | Collect => apply step .collect;rw [syntax.parameters_loop,get];simp only [bind_ok];rfl
      | Meta => rw [syntax.parameters_loop,get] at run;simp at run
    | _ => rw [syntax.parameters_loop,get] at run;simp at run

theorem formals (h : syntax.parameters t id = .ok (.Ok v)) :
    Formals t id v.val := by
  cases get : t.patterns.val[id.val]? with
  | none => simp [syntax.parameters,raw.Tree.pattern_list,readAt,get] at h
  | some items =>
    simp [syntax.parameters,raw.Tree.pattern_list,readAt,get,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at h
    have rest : Rest ⟨alloc.vec.Vec.deref items,0⟩ items.val := by simp [Rest]
    obtain ⟨ys,eq,rel⟩ := slots _ rest (alloc.vec.Vec.new _) (by simp) h
    exact ⟨items,get,by simpa [eq] using rel⟩

end

/-! The complete declaration and row information required by projection is sufficient. -/

section

variable {t : raw.Tree} {b : raw.Body} {id : raw.Group} {n : raw.Node} {a : syntax.Application}
  {w : syntax.Worksheet}

theorem application (procedure : Procedure t id a) (call : Applied t n a) :
    syntax.application t (.Clauses id) n = .ok (.Ok (.Application a)) := by
  obtain ⟨g,c,item,get,kind,mark,decls,nameEq,params,row,line⟩ := procedure
  obtain ⟨x,callee,bundle,expr,f,site,named,slots⟩ := call
  obtain ⟨_,lookup,cf⟩ := named.get
  obtain ⟨s,getScope,written,opens,ds,one⟩ := row.get
  have empty : alloc.vec.Vec.is_empty s.declarations = .ok true := by
    simp [alloc.vec.Vec.is_empty,ds]
  have no : raw.Tree.declares t c.body = .ok false := by
    simp [raw.Tree.declares,getScope,empty,opens]
  have read : raw.Tree.expr t n = .ok x := by simp [raw.Tree.expr,readAt,expr]
  simp [syntax.application,readAt,get,kind,mark,core.option.Option.is_some,decls,getScope,written,
    no,one,read,f,site,lookup,cf,parameters _ params,line.get,Slots.get _ slots,nameEq]

theorem Row.get {ds} (h : Row t b ds n) :
    ∃ s, raw.Tree.scope t b = .ok s ∧ raw.Tree.size t s.opens = .ok 0#usize ∧
      s.declarations.val = ds ∧ raw.Tree.only t s.output = .ok (some n) := by
  obtain ⟨s,get,opens,decls,row⟩ := h
  exact ⟨s,by simp [raw.Tree.scope,readAt,get],opens.empty,decls,row.only⟩

theorem project {doc} (h : View doc w) : syntax.project doc = .ok (.Ok w) := by
  obtain ⟨root,someRoot,shape⟩ := h
  cases shape with
  | @literal _ v scope expr =>
    obtain ⟨s,get,opens,ds,row⟩ := scope.get
    obtain ⟨_,read,f⟩ := expr.get
    cases v <;> simp [syntax.project,someRoot,get,opens,ds,row,readAt,read,f,constant,UScalar.lt_equiv]
  | call scope group call =>
    obtain ⟨s,get,opens,ds,row⟩ := scope.get
    simp [syntax.project,someRoot,get,opens,ds,row,readAt,UScalar.lt_equiv,application group call]

end

/-! A projected worksheet requires a complete root and its slot-by-slot view. No grammar hypothesis or reachability assumption is needed. -/

section

variable {t : raw.Tree} {d : raw.Declaration} {n : raw.Node} {w : syntax.Worksheet}

set_option maxHeartbeats 3200000 in
theorem applied (run : syntax.application t d n = .ok (.Ok w)) :
    ∃ id a, d = .Clauses id ∧ w = .Application a ∧ Procedure t id a ∧ Applied t n a := by
  cases d with
  | Property | Assignment => simp [syntax.application] at run
  | Clauses id =>
    cases get : t.groups.val[id.val]? with
    | none => simp [syntax.application,readAt,get] at run
    | some g =>
      cases kind : g.grouping with
      | Conditional => simp [syntax.application,readAt,get,kind] at run
      | Ordinary =>
        cases marker : g.marker with
        | some => simp [syntax.application,readAt,get,kind,marker,core.option.Option.is_some] at run
        | none =>
          cases head : g.branches.val[0]? with
          | none => simp [syntax.application,readAt,get,kind,marker,core.option.Option.is_some,head] at run
          | some c =>
            simp [syntax.application,readAt,get,kind,marker,core.option.Option.is_some,head] at run
            obtain ⟨s,getScope,rest⟩ := bind_value run
            cases written : s.written_block with
            | true => simp [written] at rest
            | false =>
              simp only [written,Bool.false_eq_true,↓reduceIte] at rest
              obtain ⟨b,clear,rest⟩ := bind_value rest
              cases b with
              | true => simp at rest
              | false =>
                simp only [Bool.false_eq_true,↓reduceIte] at rest
                obtain ⟨item,one,rest⟩ := bind_value rest
                cases item with
                | none => simp at rest
                | some item =>
                  obtain ⟨x,read,rest⟩ := bind_value rest
                  cases f : x.form <;> simp [f] at rest
                  cases site : x.span <;> simp [site] at rest
                  obtain ⟨y,readName,rest⟩ := bind_value rest
                  cases nameEq : y.form <;> simp [nameEq] at rest
                  obtain ⟨ps,params,rest⟩ := bind_value rest
                  cases ps with
                  | Err => simp at rest
                  | Ok ps =>
                    obtain ⟨expr,line,rest⟩ := bind_value rest
                    cases expr with
                    | Err => simp at rest
                    | Ok e =>
                      obtain ⟨args,slots,rest⟩ := bind_value rest
                      cases args with
                      | Err => simp at rest
                      | Ok args =>
                        simp at rest
                        subst w
                        refine ⟨_,_,rfl,rfl,?_,?_⟩
                        · exact ⟨g,c,item,get,kind,marker,head,rfl,formals params,
                            body getScope written clear one,term line⟩
                        exact ⟨x,_,_,node read,f,site,⟨y,node readName,nameEq⟩,actuals slots⟩

set_option maxHeartbeats 2400000 in
theorem sound : Sound := by
  intro doc w run
  cases root : doc.root with
  | none => simp [syntax.project,root] at run
  | some id =>
    have rootEq := root
    simp only [syntax.project,root] at run
    obtain ⟨s,get,rest⟩ := bind_value run
    obtain ⟨i,openSize,rest⟩ := bind_value rest
    by_cases zero : i = 0#usize
    · have opens := empty openSize zero
      by_cases large : 1 < s.declarations.val.length
      · simp [zero,UScalar.lt_equiv,large] at rest
      simp only [zero,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,UScalar.lt_equiv,
        alloc.vec.Vec.len_val,show (1#usize).val = 1 by rfl,large] at rest
      obtain ⟨o,one,rest⟩ := bind_value rest
      cases o with
      | none => simp at rest
      | some row =>
        refine ⟨id,rootEq,?_⟩
        cases ds : s.declarations.val with
        | nil =>
          simp [readAt,ds] at rest
          obtain ⟨x,read,rest⟩ := bind_value rest
          have out : Row doc.tree id [] row := ⟨s,scope get,opens,ds,single one⟩
          cases f : x.form <;> simp [f] at rest
          all_goals subst w; exact .literal out ⟨x,node read,f⟩
        | cons d more =>
          have tail : more = [] := by simpa [ds] using large
          subst more
          simp [readAt,ds] at rest
          obtain ⟨_,_,rfl,rfl,decl,call⟩ := applied rest
          exact .call ⟨s,scope get,opens,ds,single one⟩ decl call
    simp [zero] at rest

theorem exact_view : Exact := by
  intro d w
  exact ⟨sound _ _,project⟩

end

end RustM3.Projection
