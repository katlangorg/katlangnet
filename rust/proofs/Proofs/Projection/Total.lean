import Proofs.Projection.Bounds
import Proofs.Driver.Load

/-! A group contains at least one branch by the storage relation.
Every bundle and scope used by projection is present in the tree. -/

namespace RustM3.Projection

open Aeneas.Std katlang_kernel RustM2 Storage

section

variable {t : raw.Tree} {n : raw.Node} {b : raw.Bundle} {e : Syntax.Expression}
  {es : List Syntax.Expression}

theorem chooseRow (h : Reads t (.bundle b) (.rows es)) :
    raw.Tree.only t b = .ok none ∨
      ∃ n e, raw.Tree.only t b = .ok (some n) ∧ Reads t (.node n) (.term e) := by
  by_cases len : es.length = 1
  · obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp len
    obtain ⟨n,get,read⟩ := Driver.readOne h
    exact .inr ⟨_,_,get,read⟩
  exact .inl (Driver.onlyMissing h len)

theorem firstClause {cs : List raw.Clause} {a arms}
    (h : Reads t (.branches cs) (.branches (a::arms))) :
    ∃ c, cs[0]? = some c ∧ Reads t (.clause c) (.arm a) := by
  cases h with | branches_cons one _ => exact ⟨_,rfl,one⟩

set_option maxHeartbeats 3200000 in
theorem application_total {d decl}
    (defn : Reads t (.declaration d) (.declaration decl)) (call : Reads t (.node n) (.term e)) :
    Returns (syntax.application t d n) := by
  cases defn with
  | property | assignment => exact .inr ⟨_,rfl,by simp⟩
  | @group _ g _ _ get branches =>
    obtain ⟨c,head,first⟩ := firstClause branches
    cases kind : g.grouping with
    | Conditional => simp [syntax.application,readAt,get,kind,Returns]
    | Ordinary =>
      cases marker : g.marker with
      | some => simp [syntax.application,readAt,get,kind,marker,core.option.Option.is_some,Returns]
      | none =>
        cases first with | clause ps body =>
        cases body with | @body _ scope _ _ _ loc opens _ output =>
        cases opens with | @bundle _ val _ pos _ =>
        have test := Arena.declaration loc (opens := val.val) ⟨val,pos,rfl⟩
        simp [syntax.application,readAt,get,kind,marker,core.option.Option.is_some,head,Arena.scope loc,test]
        repeat' first | (split;exact .inr ⟨_,rfl,by simp⟩)
        rcases chooseRow output with absent|⟨item,line,one,read⟩
        · rw [absent,bind_ok];exact .inr ⟨_,rfl,by simp⟩
        cases call with | @node _ x _ atN related =>
        have actual : raw.Tree.expr t n = .ok x := by simp [raw.Tree.expr,readAt,atN]
        simp only [one,actual,bind_ok]
        generalize form : x.form = f at related ⊢
        cases related <;> try exact .inr ⟨_,rfl,by simp⟩
        case call callee bundle =>
          cases callee with | @node i y _ atC _ =>
          cases site : x.span with
          | none => exact .inr ⟨_,rfl,by simp⟩
          | some =>
            simp [raw.Tree.expr,readAt,atC]
            cases y.form <;> try exact .inr ⟨_,rfl,by simp⟩
            rcases parameters_total ps with ⟨_,params⟩|⟨_,params,ne⟩
            · rcases expression_total read false with ⟨_,body⟩|⟨_,body,ne⟩
              · rcases arguments_total bundle with ⟨_,args⟩|⟨_,args,ne⟩
                · simp only [params,body,args,bind_ok];exact .inl ⟨_,rfl⟩
                simp only [params,body,args,bind_ok];exact .inr ⟨_,rfl,ne⟩
              simp only [params,body,bind_ok];exact .inr ⟨_,rfl,ne⟩
            simp only [params,bind_ok];exact .inr ⟨_,rfl,ne⟩

end

/-! Any document representing a complete finite root has a safe
projection, without requiring the M2 source predicate. -/

section

set_option maxHeartbeats 3200000 in
theorem project_total {doc : raw.Document} {root : Syntax.Scope}
    (h : Corresponds doc (some root)) : Returns (syntax.project doc) := by
  cases atRoot : doc.root with
  | none => simp [Corresponds,atRoot] at h
  | some id =>
    simp only [Corresponds,atRoot] at h
    cases h with | @body _ scope _ _ _ loc opens decls out =>
    cases opens with | @bundle _ val _ pos _ =>
    have fields : Fragment.Fields doc.tree scope.opens val.val := ⟨val,pos,rfl⟩
    obtain ⟨i,getI,_⟩ := fields.size
    simp only [syntax.project,atRoot,Arena.scope loc,getI,bind_ok]
    by_cases zero : i = 0#usize
    · by_cases large : 1 < scope.declarations.val.length
      · simp [zero,UScalar.lt_equiv,large,Returns]
      simp only [zero,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,UScalar.lt_equiv,
        alloc.vec.Vec.len_val,show (1#usize).val = 1 by rfl,large]
      rcases chooseRow out with absent | ⟨row,_,one,read⟩
      · rw [absent,bind_ok];exact .inr ⟨_,rfl,by simp⟩
      cases ds : scope.declarations.val with
      | nil =>
        cases read with
        | @node _ x _ pos _ =>
          have actual : raw.Tree.expr doc.tree row = .ok x := by simp [raw.Tree.expr,readAt,pos]
          simp [one,readAt,ds,actual]
          cases x.form <;> first | exact .inl ⟨_,rfl⟩ | exact .inr ⟨_,rfl,by simp⟩
      | cons d more =>
        rw [ds] at decls
        cases decls with
        | decls_cons head _ => simpa [one,readAt,ds] using application_total head read
    simp [zero,Returns]

end

end RustM3.Projection
