import Proofs.Projection.Procedures
import Proofs.ExtendRead

/-! Projection has no error channel for invalid syntax. On every
finite raw reading, expression projection produces a term or a real
implementation limit. Neither path can fail an arena access. -/

namespace RustM3.Projection

open Aeneas.Std katlang_kernel RustM2 Storage

section

variable {t : raw.Tree} {n : raw.Node} {e : Syntax.Expression}

/-- Termination of a supported calculation or a diagnosed limit. -/
def Returns {α : Type} (op : Result (core.result.Result α source.Limit)) : Prop :=
  (∃ x, op = .ok (.Ok x)) ∨ (∃ l, op = .ok (.Err l) ∧ l ≠ .Invariant)

theorem expression_total (h : Reads t (.node n) (.term e)) (arg : Bool) :
    Returns (syntax.expression t n arg) := by
  cases h with
  | @node _ x _ get children =>
    have read : raw.Tree.expr t n = .ok x := by simp [raw.Tree.expr,readAt,get]
    unfold syntax.expression
    rw [read,bind_ok]
    cases loc : x.written with
    | none => exact .inr ⟨_,rfl,by simp⟩
    | some s =>
      generalize form : x.form = f at children ⊢
      cases children <;> try exact .inr ⟨_,rfl,by simp⟩
      all_goals try exact .inl ⟨_,rfl⟩
      case resolve => cases arg <;> simp [Returns]
      case call callee bundle =>
        cases callee with
        | node atC _ =>
          cases bundle with
          | bundle atB _ =>
            have len := Fragment.Fields.size ⟨_,atB,rfl⟩
            obtain ⟨i,getI,_⟩ := len
            have atN := show ∀ (j : raw.Node) (c : raw.Expr),
                t.nodes.val[j.val]? = some c → raw.Tree.expr t j = .ok c from by
              intro j c pos
              simp [raw.Tree.expr,readAt,pos]
            simp only [getI,atN _ _ atC,bind_ok]
            split
            · split
              · exact .inr ⟨_,rfl,by simp⟩
              split <;> first | exact .inl ⟨_,rfl⟩ | exact .inr ⟨_,rfl,by simp⟩
            exact .inr ⟨_,rfl,by simp⟩

end

/-! Arguments traverse the complete written list or stop at the
first unsupported expression. Every spread has an allocated child. -/

section

variable {t : raw.Tree} {n : raw.Node} {b : raw.Bundle} {e : Syntax.Expression}
  {es : List Syntax.Expression} {ns : List raw.Node}

theorem chosen {f : raw.Form} {g : Syntax.Form} (child : Reads t (.form f) (.form g))
    (all : Reads t (.node n) (.term e)) :
    ∃ x, Reads t (.node (unwrap n f).1) (.term x) := by
  cases child <;> try exact ⟨_,all⟩
  case spread h => exact ⟨_,h⟩

theorem slots_total {xs} (fields : Fragment.Fields t b xs) (i : Usize)
    (tail : xs.drop i.val = ns) (acc : Vec syntax.Argument)
    (index : i.val = acc.val.length) (good : Reads t (.nodes ns) (.rows es)) :
    Returns (syntax.arguments_loop i t b acc) := by
  have room : xs.length ≤ Usize.max := by
    obtain ⟨v,_,rfl⟩ := fields
    exact v.property
  induction ns generalizing es i acc with
  | nil =>
    rw [syntax.arguments_loop,fields.item,←List.head?_drop,tail]
    exact .inl ⟨acc,by simp⟩
  | cons n ns ih =>
    have lt : i.val < Usize.max := by
      have := congrArg List.length tail
      simp only [List.length_drop,List.length_cons] at this
      omega
    have atI : raw.Tree.item t b i = .ok (some n) := by
      rw [fields.item,←List.head?_drop,tail];rfl
    cases good with | rows_cons all rest =>
    have given := all
    cases all with | @node _ x _ pos child =>
    have read : raw.Tree.expr t n = .ok x := by simp [raw.Tree.expr,readAt,pos]
    obtain ⟨e,good⟩ := chosen child given
    rw [unpack read atI]
    rcases expression_total good true with ⟨v,get⟩|⟨l,get,ne⟩
    · let a : syntax.Argument := ⟨v,(unwrap n x.form).2⟩
      obtain ⟨w,add,hw⟩ := RustM2.push acc a (by omega)
      let j := core.num.Usize.saturating_add i 1#usize
      have jv : j.val = i.val+1 := Lex.after _ lt
      have more : xs.drop j.val = ns := by
        rw [jv,←List.drop_drop,tail];rfl
      unfold a at add
      simp [get,add]
      exact ih j more w (by simp [hw,index,jv]) rest
    exact .inr ⟨l,by simp [get],ne⟩

theorem arguments_total (h : Reads t (.bundle b) (.rows es)) :
    Returns (syntax.arguments t b) := by
  cases h with
  | @bundle _ v _ get elems =>
    exact slots_total (xs := v.val) ⟨v,get,rfl⟩ 0#usize (by simp) (alloc.vec.Vec.new _)
      (by simp) elems

end

/-! Binding-only parameters traverse the written vector once. -/

section

variable {t : raw.Tree} {b : raw.Bundle} {k : raw.Patterns}

theorem parameters_loop_total (ps : List raw.Pattern)
    (it : Iter raw.Pattern) (rest : Rest it ps) (acc : Vec syntax.Parameter)
    (bound : acc.val.length + ps.length ≤ Usize.max) :
    Returns (syntax.parameters_loop it acc) := by
  induction ps generalizing it acc with
  | nil =>
    rw [syntax.parameters_loop,exhausted rest]
    exact .inl ⟨acc,by simp⟩
  | cons p ps ih =>
    obtain ⟨j,get,tail⟩ := more rest
    simp only [List.length_cons] at bound
    rw [syntax.parameters_loop,get,bind_ok]
    cases p <;> try exact .inr ⟨_,rfl,by simp⟩
    case Bind b =>
      obtain ⟨id,binder⟩ := b
      cases binder with
      | Meta => exact .inr ⟨_,rfl,by simp⟩
      | Fixed =>
        obtain ⟨w,add,hw⟩ := RustM2.push acc ⟨id,false⟩ (by omega)
        simpa [add] using ih j tail w (by rw [hw,List.length_append];simp;omega)
      | Collect =>
        obtain ⟨w,add,hw⟩ := RustM2.push acc ⟨id,true⟩ (by omega)
        simpa [add] using ih j tail w (by rw [hw,List.length_append];simp;omega)

theorem parameters_total {ps} (h : Reads t (.level k) (.patterns ps)) :
    Returns (syntax.parameters t k) := by
  cases h with
  | @level _ v _ get _ =>
    have rest : Rest ⟨alloc.vec.Vec.deref v,0⟩ v.val := by simp [Rest]
    simpa [syntax.parameters,raw.Tree.pattern_list,readAt,get,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using
      parameters_loop_total _ _ rest (alloc.vec.Vec.new _) (by simp)

end

end RustM3.Projection
