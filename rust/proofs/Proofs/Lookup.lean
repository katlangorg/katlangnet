import Proofs.SourceFacts

/-! Closed parameters are identified by their spelling, even with repeated uses. -/

namespace RustM2

open Aeneas.Std katlang_kernel

namespace Elab

abbrev Params := List syntax.Parameter
abbrev Counter := core.iter.adapters.enumerate.Enumerate (Iter syntax.Parameter)

variable {text : Text} {id : Span} {ps : Params}

theorem nextParameter {p : syntax.Parameter} {it : Counter}
    (h : Rest it.iter (p::ps)) (len : it.count.val + (p::ps).length ≤ Usize.max) :
    ∃ j, core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter syntax.Parameter) it =
          .ok (some (it.count,p),j) ∧ Rest j.iter ps ∧ j.count.val = it.count.val + 1 := by
  obtain ⟨k,get,hk⟩ := more h
  simp only [List.length_cons] at len
  obtain ⟨n,add,eq⟩ := RustBinder.total (Usize.add_spec (x := it.count) (y := 1#usize)
    (by simp; omega))
  exact ⟨⟨k,n⟩,by simp [core.iter.adapters.enumerate.IteratorEnumerate.next,get,add],hk,
    by simpa using eq⟩

theorem endParameters {it : Counter} (h : Rest it.iter []) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter syntax.Parameter) it = .ok (none,it) := by
  simp [core.iter.adapters.enumerate.IteratorEnumerate.next,exhausted h]

def Found (n : String) (ns : List String) (offset : Nat) : Option Usize → Prop
  | none => n ∉ ns
  | some i => n ∈ ns ∧ i.val = offset + ns.idxOf n

private theorem search (nid : NameAt text id) (well : WellNamed text ps)
    (it : Counter) (h : Rest it.iter ps) (len : it.count.val + ps.length ≤ Usize.max) :
    ∃ o, elaboration.lookup_loop it text id = .ok o ∧
      Found (ident text id) (names text ps) it.count.val o := by
  induction ps generalizing it with
  | nil =>
    refine ⟨none,?_,by simp [Found,names]⟩
    rw [elaboration.lookup_loop,endParameters h]
    simp
  | cons p ps ih =>
    obtain ⟨j,get,hj,step⟩ := nextParameter h len
    have name' := same text (well p (by simp)) nid
    rw [elaboration.lookup_loop,get]
    by_cases eq : ident text p.name = ident text id
    · exact ⟨some it.count,by simp [name',eq],by simp [Found,names,eq]⟩
    obtain ⟨o,run,ok⟩ := ih (fun q mem => well q (by simp [mem])) j hj
      (by simp at len; omega)
    refine ⟨o,by simp [name',eq,run],?_⟩
    cases o <;> simpa [Found,names,eq,Ne.symm eq,step,Nat.add_assoc,Nat.add_comm 1] using ok

theorem lookup (s : Slice syntax.Parameter) (eq : s.val = ps) (nid : NameAt text id)
    (well : WellNamed text ps) : ∃ o, elaboration.lookup text s id = .ok o ∧
      Found (ident text id) (names text ps) 0 o := by
  subst ps
  have h := search nid well ⟨⟨s,0⟩,0#usize⟩ (rest_start _) (by simp)
  simpa [elaboration.lookup,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] using h

/-- This correspondence is also used to look up the live parameter by name. -/
def Body (t : Text) (ps : Params) : syntax.Term → elaboration.Body → Prop
  | .Literal l,.Constant v => l = v
  | .Reference s,.Parameter i =>
      ident t s ∈ names t ps ∧ i.val = (names t ps).idxOf (ident t s)
  | _,_ => False

theorem resolve (s : Slice syntax.Parameter) (eq : s.val = ps)
    (well : WellNamed text ps) {term} (h : BodyAt text term) :
    (elaboration.resolve text s term = .ok (.Err .Binding) ∧
      ∃ sp, term = .Reference sp ∧ ident text sp ∉ names text ps) ∨
    (∃ b, elaboration.resolve text s term = .ok (.Ok b) ∧ Body text ps term b) := by
  cases term with
  | Literal l => exact .inr ⟨.Constant l,rfl,rfl⟩
  | Nullary _ => cases h
  | Reference sp =>
    obtain ⟨o,hlookup,found⟩ := lookup s eq (id := sp) h well
    cases o with
    | none => exact .inl ⟨by simp [elaboration.resolve,hlookup],sp,rfl,found⟩
    | some i =>
      exact .inr ⟨.Parameter i,by simp [elaboration.resolve,hlookup],
        found.1,by simpa using found.2⟩

theorem Body.bound {term b} (h : Body text ps term b) {i} (eq : b = .Parameter i) :
    i.val < (patterns text ps).length := by
  subst b
  cases term with
  | Reference s =>
    have lt := List.idxOf_lt_length_of_mem h.1
    rw [h.2]
    simpa [patterns,names] using lt
  | _ => cases h

theorem Body.supplied {term b} (h : Body text ps term b) {s} (eq : term = .Reference s) :
    ident text s ∈ names text ps := by
  subst term
  cases b with
  | Constant => cases h
  | Parameter => exact h.1

theorem tag (t : Text) (p : syntax.Parameter) :
    elaboration.tag p = .ok (RustBinder.classify (.bind (ident t p.name) p.collecting)) := by
  cases h : p.collecting <;> simp [elaboration.tag,h,RustBinder.classify]

abbrev Tags := Vec binder.PatternKind

def typed (t : Text) (ps : Params) : List binder.PatternKind :=
  (patterns t ps).map RustBinder.classify

private theorem duplicate {ns : List String} {n} (before : n ∈ ns) (rest : List String) :
    ¬ (ns ++ n :: rest).Nodup := by
  intro nodup
  exact (List.nodup_append.mp nodup).2.2 n before n (by simp) rfl

private theorem checking (s : Slice syntax.Parameter) (well : WellNamed text s.val)
    (ps : Params) (seen : Params) (eq : s.val = seen ++ ps) (unique : (names text seen).Nodup)
    (it : Counter) (h : Rest it.iter ps) (index : it.count.val = seen.length)
    (tags : Tags) (kinds : tags.val = typed text seen) :
    (elaboration.signature_loop it text s tags = .ok (.Err .Repeated) ∧ ¬(names text s.val).Nodup) ∨
    (∃ w, elaboration.signature_loop it text s tags = .ok (.Ok w) ∧
      w.val = typed text s.val ∧ (names text s.val).Nodup) := by
  induction ps generalizing it seen tags with
  | nil =>
    have : s.val = seen := by simpa using eq
    refine .inr ⟨tags,?_,by rw [this,kinds],by rw [this]; exact unique⟩
    rw [elaboration.signature_loop,endParameters h]
    simp
  | cons p ps ih =>
    have b := s.property
    rw [eq,List.length_append,List.length_cons] at b
    obtain ⟨j,get,hj,jn⟩ := nextParameter h (by rw [index,List.length_cons]; exact b)
    obtain ⟨pre,range,he⟩ := readRange s (lo := 0#usize) (hi := it.count)
      (by simp) (by simp [eq,index])
    have preEq : pre.val = seen := by simpa [eq,index] using he
    have nid := well p (by simp [eq])
    obtain ⟨o,find,found⟩ := lookup pre preEq nid (fun q mem => well q (by simp [eq,mem]))
    rw [elaboration.signature_loop,get]
    cases o with
    | some i =>
      refine .inl ⟨by simp [range,find,core.option.Option.is_some],?_⟩
      rw [eq,names,List.map_append,List.map_cons]
      exact duplicate found.1 _
    | none =>
      let k := RustBinder.classify (.bind (ident text p.name) p.collecting)
      have len : tags.val.length = seen.length := by simp [kinds,typed,patterns]
      obtain ⟨w,add,hw⟩ := push tags k (by omega)
      have uniq : (names text (seen ++ [p])).Nodup := by
        have no : ident text p.name ∉ names text seen := found
        simpa [names,List.nodup_append] using And.intro unique no
      have typed' : w.val = typed text (seen ++ [p]) := by simp [hw,kinds,typed,patterns,k]
      have r := ih (seen ++ [p]) (by simp [eq]) uniq j hj
        (by simp [jn,index]) w typed'
      simpa [range,find,core.option.Option.is_some,tag text p,add,k] using r

theorem signature (s : Slice syntax.Parameter) (eq : s.val = ps)
    (well : WellNamed text ps) :
    (elaboration.signature text s = .ok (.Err .Repeated) ∧ ¬(names text ps).Nodup) ∨
    (∃ w, elaboration.signature text s = .ok (.Ok w) ∧
      w.val = typed text ps ∧ (names text ps).Nodup) := by
  subst ps
  have r := checking s well s.val [] rfl (by simp [names])
    ⟨⟨s,0⟩,0#usize⟩ (rest_start _) (by simp) (alloc.vec.Vec.new _) (by simp [typed,patterns])
  simpa [elaboration.signature,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] using r

def CallsTo (t : Text) (id : Span) (args : ArgsList) : Prop :=
  ∀ x ∈ args, ∀ n, x.expression.term = .Nullary n → ident t n = ident t id

private theorem calls_loop (nid : NameAt text id) (args : ArgsList)
    (typed : ∀ a ∈ args, ArgAt text a.expression.term) (it : Iter syntax.Argument)
    (h : Rest it args) :
    ∃ b, elaboration.check_calls_loop it text id = .ok b ∧ (b = true ↔ CallsTo text id args) := by
  induction args generalizing it with
  | nil =>
    refine ⟨true,?_,by simp [CallsTo]⟩
    rw [elaboration.check_calls_loop,exhausted h]
    simp
  | cons a args ih =>
    obtain ⟨j,get,hj⟩ := more h
    obtain ⟨b,run,iff⟩ := ih (fun x mem => typed x (by simp [mem])) j hj
    have hc := typed a (by simp)
    rw [elaboration.check_calls_loop,get]
    cases he : a.expression.term with
    | Reference n => rw [he] at hc; cases hc
    | Literal l => exact ⟨b,by simp [he,run],by simpa [CallsTo,he] using iff⟩
    | Nullary n =>
      rw [he] at hc
      have cmp := same text nid (b := n) hc
      by_cases eq : ident text id = ident text n
      · exact ⟨b,by simp [he,cmp,eq,run],by simpa [CallsTo,he,eq] using iff⟩
      exact ⟨false,by simp [he,cmp,eq],by simp [CallsTo,he,Ne.symm eq]⟩

theorem calls (s : Slice syntax.Argument) {args} (eq : s.val = args) (nid : NameAt text id)
    (typed : ∀ a ∈ args, ArgAt text a.expression.term) :
    ∃ b, elaboration.check_calls text id s = .ok b ∧ (b = true ↔ CallsTo text id args) := by
  subst args
  simpa [elaboration.check_calls,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    using calls_loop nid _ typed _ (rest_start s)

end Elab
end RustM2
