import Proofs.M4.Wiring
import Proofs.M4.Written

/-! Inspect the actual vectors used as catalog keys. Arithmetic equality,
display and hash equality do not occur in the number comparison. -/

namespace RustM4.Written

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : admission.written.Shapes}

def blank : catalog.Key := ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩

theorem newKey : catalog.Key.new = .ok blank := rfl

theorem identical {x y : catalog.Key} : x = y ↔ SameKey x y := by
  constructor
  · intro e; subst y; exact ⟨rfl,rfl⟩
  rintro ⟨symbols,coefficients⟩
  apply RustM3.Names.identical
  simp [RustM3.Names.rank,symbols,coefficients]

theorem number {i x} (source : NodeNumber g i x) (t : admission.written.Shapes) :
    ∃ k, admission.written.Shapes.expression t g i = .ok k ∧
      k.symbols.val = [0#usize] ∧ k.coefficients.val = [x] := by
  obtain ⟨e,get,kind⟩ := source
  have read := (Admit.expr_iff _ _ _).mpr get
  obtain ⟨u,left,us⟩ := RustM2.push blank.symbols 0#usize (by simp [blank];have := room;omega)
  obtain ⟨v,right,vs⟩ := RustM2.push blank.coefficients x (by simp [blank];have := room;omega)
  exact ⟨⟨u,v⟩,by simp [admission.written.Shapes.expression,newKey,read,kind,left,right],
    by simp [us,blank],by simp [vs,blank]⟩

theorem number_keys {i j x y} (l : NodeNumber g i x) (r : NodeNumber g j y)
    (t : admission.written.Shapes) :
    ∃ a b, admission.written.Shapes.expression t g i = .ok a ∧
      admission.written.Shapes.expression t g j = .ok b ∧ (a = b ↔ SameWrittenNumber x y) := by
  obtain ⟨a,first,ls,lc⟩ := number l t
  obtain ⟨b,second,rs,rc⟩ := number r t
  exact ⟨a,b,first,second,by rw [identical];simp [SameKey,ls,lc,rs,rc,SameWrittenNumber,eqval]⟩

theorem written_numbers {i j x y sign other c d q e} (l : NodeNumber g i x)
    (r : NodeNumber g j y) (fits : Representable c q) (also : Representable d e)
    (first : FiniteRecord sign c q x) (second : FiniteRecord other d e y)
    (t : admission.written.Shapes) :
    ∃ a b, admission.written.Shapes.expression t g i = .ok a ∧
      admission.written.Shapes.expression t g j = .ok b ∧
      (a = b ↔ sign = other ∧ c = d ∧ q = e) := by
  obtain ⟨a,b,sa,sb,eq⟩ := number_keys l r t
  exact ⟨a,b,sa,sb,eq.trans (stored_injective fits also first second)⟩

theorem number_pattern {p : graph.Pattern} {x} (kind : p.kind = .Number x)
    (t : admission.written.Shapes) (k : catalog.Key) (a : k.symbols.val.length < Usize.max)
    (b : k.coefficients.val.length < Usize.max) :
    ∃ v, admission.written.Shapes.pattern t k p = .ok v ∧
      v.symbols.val = k.symbols.val ++ [6#usize] ∧
      v.coefficients.val = k.coefficients.val ++ [x] := by
  obtain ⟨u,left,us⟩ := RustM2.push k.symbols 6#usize a
  obtain ⟨v,right,vs⟩ := RustM2.push k.coefficients x b
  exact ⟨⟨u,v⟩,by simp [admission.written.Shapes.pattern,kind,left,right],us,vs⟩

theorem block {i : graph.Instance} {a : graph.Algorithm} {k : catalog.Key}
    (stored : g.bodies.val[i.val]? = some a)
    (space : k.symbols.val.length + 4 ≤ Usize.max) :
    ∃ v, admission.written.block g k i = .ok v ∧
      v.symbols.val = k.symbols.val ++ blockCode a ∧ v.coefficients = k.coefficients := by
  obtain ⟨x,write,tag⟩ := RustM2.push k.symbols (native a.kind) (by omega)
  obtain ⟨y,step,key⟩ := RustM2.push x a.identity (by simp [tag];omega)
  have body := (Admit.body_iff g _ _).mpr stored
  cases parent : a.parent with
  | none =>
    obtain ⟨z,done,eq⟩ := RustM2.push y 0#usize (by simp [key,tag];omega)
    refine ⟨⟨z,k.coefficients⟩,?_,by simp [eq,key,tag,blockCode,parent,wire],rfl⟩
    rw [admission.written.block,body,bind_ok]
    cases kind : a.kind <;> simp [kind,native] at write <;> simp [write,step,parent,done]
  | some p =>
    obtain ⟨z,more,eq⟩ := RustM2.push y 1#usize (by simp [key,tag];omega)
    obtain ⟨v,done,len⟩ := RustM2.push z p (by simp [eq,key,tag];omega)
    refine ⟨⟨v,k.coefficients⟩,?_,by simp [len,eq,key,tag,blockCode,parent,wire],rfl⟩
    rw [admission.written.block,body,bind_ok]
    cases kind : a.kind <;> simp [kind,native] at write <;> simp [write,step,parent,more,done]

theorem block_key {i a} (edge : NestedBlock g i a) (t : admission.written.Shapes) :
    ∃ k, admission.written.Shapes.expression t g i = .ok k ∧
      k.symbols.val = 9#usize :: blockCode a ∧ k.coefficients.val = [] := by
  obtain ⟨e,id,atE,term,atA⟩ := edge
  obtain ⟨z,get,eq⟩ := RustM2.push blank.symbols 9#usize (by simp [blank];have := room;omega)
  obtain ⟨k,read,code,empty⟩ := block (k := {blank with symbols := z}) atA
    (by simp [eq,blank];have := room;omega)
  refine ⟨k,?_,by simp [code,eq,blank],by simp [empty,blank]⟩
  simp [admission.written.Shapes.expression,newKey,(Admit.expr_iff _ _ _).mpr atE,term,get,read]

theorem blocks {i j a b} (l : NestedBlock g i a) (r : NestedBlock g j b)
    (t : admission.written.Shapes) :
    ∃ x y, admission.written.Shapes.expression t g i = .ok x ∧
      admission.written.Shapes.expression t g j = .ok y ∧
      (x = y ↔ native a.kind = native b.kind ∧ a.identity = b.identity ∧ a.parent = b.parent) := by
  obtain ⟨x,first,ls,lc⟩ := block_key l t
  obtain ⟨y,second,rs,rc⟩ := block_key r t
  exact ⟨x,y,first,second,by rw [identical];simp [SameKey,ls,lc,rs,rc,wiring]⟩

end RustM4.Written
