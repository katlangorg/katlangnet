import Relations.Projection
import Proofs.Projection

/-! Read the queried arena in the reverse direction, including the single-row requirement. -/

namespace RustM3.Projection

open Aeneas.Std katlang_kernel RustM2 RustM3.Fragment

section

variable {t : raw.Tree} {b : raw.Bundle} {n : raw.Node} {id : raw.Body}

theorem bind_value {α β : Type} {x : Result α} {f : α → Result β} {v : β}
    (h : Aeneas.Std.bind x f = .ok v) : ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | ret a => exact ⟨a,rfl,by simpa using h⟩
  | div | vis => simp at h

theorem node {x} (h : raw.Tree.expr t n = .ok x) :
    t.nodes.val[n.val]? = some x := by
  cases get : t.nodes.val[n.val]? <;> simp [raw.Tree.expr,readAt,get] at h
  exact congrArg some h

theorem scope {s} (h : raw.Tree.scope t id = .ok s) :
    t.bodies.val[id.val]? = some s := by
  cases get : t.bodies.val[id.val]? <;> simp [raw.Tree.scope,readAt,get] at h
  exact congrArg some h

theorem size {i} (h : raw.Tree.size t b = .ok i) :
    ∃ xs, Fields t b xs ∧ xs.length = i.val := by
  cases get : t.bundles.val[b.val]? with
  | none => simp [raw.Tree.size,readAt,get] at h
  | some v =>
    refine ⟨v.val,⟨v,get,rfl⟩,?_⟩
    simp [raw.Tree.size,readAt,get,eqval] at h
    exact h

theorem empty {i} (h : raw.Tree.size t b = .ok i) (zero : i = 0#usize) :
    Fields t b [] := by
  obtain ⟨xs,fields,len⟩ := size h
  rwa [List.eq_nil_of_length_eq_zero (by simpa [zero] using len : xs.length = 0)] at fields

theorem single (h : raw.Tree.only t b = .ok (some n)) :
    Fields t b [n] := by
  rw [raw.Tree.only] at h
  obtain ⟨i,get,rest⟩ := bind_value h
  obtain ⟨xs,fields,len⟩ := size get
  by_cases one : i = 1#usize
  · have length : xs.length = 1 := by simpa [one] using len
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp length
    simp [one,fields.item] at rest
    exact rest ▸ fields
  simp [one] at rest

theorem body {s item} (get : raw.Tree.scope t id = .ok s) (written : s.written_block = false)
    (clear : raw.Tree.declares t id = .ok false)
    (one : raw.Tree.only t s.output = .ok (some item)) :
    Scope t id [] item := by
  refine ⟨s,scope get,written,?_,?_,single one⟩
  all_goals
    cases ds : s.declarations.val with
    | cons => simp [raw.Tree.declares,get,alloc.vec.Vec.is_empty,ds] at clear
    | nil =>
      simp [raw.Tree.declares,get,alloc.vec.Vec.is_empty,ds] at clear
      obtain ⟨i,read,zero⟩ := bind_value clear
      first | exact empty read (by simpa using zero) | rfl

end

/-! Only written literals, the body reference and a named nullary call in an argument may cross this projection. -/

section

variable {t : raw.Tree} {n : raw.Node} {arg : Bool} {v : syntax.Expression}

theorem FormAt.get {form} (h : FormAt t n form) :
    ∃ x, raw.Tree.expr t n = .ok x ∧ x.form = form := by
  obtain ⟨x,atN,is⟩ := h
  exact ⟨x,by simp [raw.Tree.expr,readAt,atN],is⟩

theorem Written.get {form s} (h : Written t n form s) :
    ∃ x, raw.Tree.expr t n = .ok x ∧ x.form = form ∧ x.written = some s := by
  obtain ⟨x,atN,is,w⟩ := h
  exact ⟨x,by simp [raw.Tree.expr,readAt,atN],is,w⟩

theorem Term.get (h : Term t arg n v) :
    syntax.expression t n arg = .ok (.Ok v) := by
  cases h with
  | @literal _ _ v _ expr =>
    obtain ⟨_,get,f,w⟩ := expr.get
    cases v <;> simp [syntax.expression,get,f,w,constant]
  | param expr =>
    obtain ⟨_,get,f,w⟩ := expr.get
    simp [syntax.expression,get,f,w]
  | call expr named args =>
    obtain ⟨_,get,f,w⟩ := expr.get
    obtain ⟨_,callee,e⟩ := named.get
    simp [syntax.expression,get,f,w,callee,e,args.empty]

set_option maxHeartbeats 2400000 in
theorem term (h : syntax.expression t n arg = .ok (.Ok v)) : Term t arg n v := by
  rw [syntax.expression] at h
  obtain ⟨x,get,rest⟩ := bind_value h
  have atN := node get
  cases w : x.written with
  | none => simp [w] at rest
  | some s =>
    cases f : x.form <;> simp [w,f] at rest
    · subst v
      exact .literal ⟨x,atN,f,w⟩
    · subst v
      exact .literal ⟨x,atN,f,w⟩
    · cases arg <;> simp at rest
      subst v
      exact .param ⟨x,atN,f,w⟩
    · cases arg with
      | false => simp at rest
      | true =>
        simp only [↓reduceIte] at rest
        obtain ⟨i,getSize,rest⟩ := bind_value rest
        by_cases eq : i = 0#usize
        · simp [eq] at rest
          obtain ⟨y,read,rest⟩ := bind_value rest
          have atY := node read
          cases k : y.form <;> simp [k] at rest
          subst v
          exact .call ⟨x,atN,f,w⟩ ⟨y,atY,k⟩ (empty getSize eq)
        have ne : i.val ≠ 0 := by simpa [eqval] using eq
        simp [ne] at rest

end

/-! Preserve explicit spread as a bit alongside the source expression. The final vector has one entry per written slot. -/

section

variable {t : raw.Tree} {b : raw.Bundle} {n : raw.Node} {a : syntax.Argument}

def unwrap (n : raw.Node) (f : raw.Form) : raw.Node × Bool :=
  match f with
  | .Spread child _ => (child,true)
  | _ => (n,false)

theorem unpack {x : raw.Expr} (get : raw.Tree.expr t n = .ok x)
    {i acc} (atI : raw.Tree.item t b i = .ok (some n)) :
    syntax.arguments_loop i t b acc = (do
      let r ← syntax.expression t (unwrap n x.form).1 true
      match r with
      | .Ok v =>
        let next ← alloc.vec.Vec.push acc (⟨v,(unwrap n x.form).2⟩ : syntax.Argument)
        syntax.arguments_loop (core.num.Usize.saturating_add i 1#usize) t b next
      | .Err e => .ok (.Err e)) := by
  rw [syntax.arguments_loop,atI]
  cases f : x.form <;> simp [get,f,unwrap,lift] <;> rfl

private theorem slots {xs ns} (fields : Fields t b xs) (i : Usize)
    (tail : xs.drop i.val = ns) (acc result : Vec syntax.Argument)
    (index : i.val = acc.val.length)
    (run : syntax.arguments_loop i t b acc = .ok (.Ok result)) :
    ∃ ys, result.val = acc.val ++ ys ∧ List.Forall₂ (Slot t) ns ys := by
  have room : xs.length ≤ Usize.max := by
    obtain ⟨v,_,rfl⟩ := fields
    exact v.property
  have atI : raw.Tree.item t b i = .ok ns.head? := by
    rw [fields.item,←tail,List.head?_drop]
  induction ns generalizing i acc with
  | nil =>
    rw [syntax.arguments_loop,atI] at run
    simp at run
    exact ⟨[],by simp [run],.nil⟩
  | cons n ns ih =>
    have lt : i.val < Usize.max := by
      have := congrArg List.length tail
      simp only [List.length_drop,List.length_cons] at this
      omega
    obtain ⟨x,read⟩ : ∃ x, raw.Tree.expr t n = .ok x := by
      rw [syntax.arguments_loop,atI] at run
      simp only [List.head?_cons,bind_ok] at run
      obtain ⟨x,get,_⟩ := bind_value run
      exact ⟨x,get⟩
    rw [unpack read atI] at run
    obtain ⟨r,get,rest⟩ := bind_value run
    cases r with
    | Err => simp at rest
    | Ok value =>
      let a : syntax.Argument := ⟨value,(unwrap n x.form).2⟩
      have item : Slot t n a := by
        have expr := term get
        unfold a
        cases f : x.form <;> simp only [f,unwrap] at expr ⊢
        all_goals first | exact .one expr | exact .spread expr ⟨x,node read,f⟩
      obtain ⟨w,add,hw⟩ := RustM2.push acc a (by omega)
      let j := core.num.Usize.saturating_add i 1#usize
      have jv : j.val = i.val+1 := Lex.after _ lt
      have more : xs.drop j.val = ns := by
        rw [jv,←List.drop_drop,tail]; rfl
      have next : raw.Tree.item t b j = .ok ns.head? := by
        rw [fields.item,←more,List.head?_drop]
      have runNext : syntax.arguments_loop j t b w = .ok (.Ok result) := by
        change (do
          let z ← alloc.vec.Vec.push acc a
          syntax.arguments_loop j t b z) = .ok (.Ok result) at rest
        simpa [add] using rest
      obtain ⟨ys,here,all⟩ := ih j more w (by simp [hw,index,jv]) runNext next
      exact ⟨a::ys,by simp [here,hw],.cons item all⟩

theorem actuals {args} (h : syntax.arguments t b = .ok (.Ok args)) :
    Slots t b args.val := by
  cases get : t.bundles.val[b.val]? with
  | none =>
    rw [syntax.arguments,syntax.arguments_loop] at h
    simp [raw.Tree.item,readAt,get] at h
  | some items =>
    have fields : Fields t b items.val := ⟨items,get,rfl⟩
    obtain ⟨ys,eq,rel⟩ := slots (ns := items.val) fields 0#usize (by simp) (alloc.vec.Vec.new _) args (by simp) h
    exact ⟨_,fields,by simpa [eq] using rel⟩

private theorem step {i : Usize} (el : Slot t n a)
    (get : raw.Tree.item t b i = .ok (some n))
    (v w : Vec syntax.Argument) (add : alloc.vec.Vec.push v a = .ok w) :
    syntax.arguments_loop i t b v =
      syntax.arguments_loop (core.num.Usize.saturating_add i 1#usize) t b w := by
  cases el with
  | spread expr present =>
    obtain ⟨_,read,f⟩ := present.get
    simp [unpack read get,f,unwrap,expr.get,add]
  | one expr =>
    have term := expr.get
    cases expr with
    | @literal _ _ lit _ expr =>
      obtain ⟨_,read,f,_⟩ := expr.get
      cases lit <;> simp [unpack read get,f,constant,unwrap,term,add]
    | call expr _ _ =>
      obtain ⟨_,read,f,_⟩ := expr.get
      simp [unpack read get,f,unwrap,term,add]

private theorem complete {ns args} (all : List.Forall₂ (Slot t) ns args)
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
    exact ⟨r,(step h atI acc w add).trans run,by simp [eq,hw]⟩

theorem Slots.get (args : Vec syntax.Argument) (h : Slots t b args.val) :
    syntax.arguments t b = .ok (.Ok args) := by
  obtain ⟨ns,fields,all⟩ := h
  obtain ⟨r,run,eq⟩ := complete all fields 0#usize (by simp)
    (alloc.vec.Vec.new _) (by simp) (by simp)
  have he := alloc.vec.Vec.ext r args (by simpa using eq)
  exact run.trans (by rw [he])

end

end RustM3.Projection
