import Relations.M4.Errors
import Proofs.M4.Iteration

namespace RustM4.Admit

open Aeneas.Std katlang_kernel RustM2

theorem member {g : graph.Graph} {i : graph.Member} {p : graph.Property}
    (read : g.members.val[i.val]? = some p) : graph.Graph.property g i = .ok p := by
  simp [graph.Graph.property,fetch,read]

theorem recorded {g : graph.Graph} {v : admission.Violation} (valid : Translatable g v) :
    ∃ e, admission.translate g v = .ok e ∧ Recorded g v e := by
  cases v with
  | Duplicate i =>
    have edge := List.getElem?_eq_getElem (show i.val < g.members.val.length from valid)
    exact ⟨_,by simp [admission.translate,member edge],_,edge,rfl⟩
  | _ => exact ⟨_,rfl,rfl⟩

theorem translate_iff (g : graph.Graph) (v : admission.Violation) (e : admission.Error) :
    admission.translate g v = .ok e ↔ Recorded g v e := by
  cases v with
  | Duplicate i =>
    simp only [admission.translate,graph.Graph.property,fetch,deref_val,bind_ok,Recorded]
    cases get : g.members.val[i.val]? <;> simp [eq_comm]
  | _ => simp [admission.translate,Recorded,eq_comm]

/-- Every representable rejection, with the original payload, translates
to the corresponding canonical structured error for any handle labelling.
Rendering an Illegal answer must also recover an illegalInEval. -/
theorem toError {g : graph.Graph} {v e} (run : admission.translate g v = .ok e)
    (n : Labels) :
    rejected n g e = (means n g v).map KatLang.AdmissionViolation.toError := by
  have keep := (translate_iff _ _ _).mp run
  cases v with
  | Duplicate i =>
    obtain ⟨p,read,rfl⟩ := keep
    rw [means,read]
    rfl
  | Declaration c =>
    change e = .Illegal (.Declaration c) at keep
    rw [keep,rejected,means]
    cases g.bodies.val[c.first.val]? <;> cases g.bodies.val[c.next.val]? <;> rfl
  | _ => simp only [Recorded] at keep; rw [keep]; rfl

theorem metaRestriction (g : graph.Graph) (n : Labels) :
    admission.translate g .MetaClause = .ok (.Illegal .MetaClause) ∧
    means n g .MetaClause = none := ⟨rfl,rfl⟩

theorem rank (f : KatLang.DeclarationField) :
    ∃ k, admission.Field.rank (key f) = .ok k ∧ k.val = f.rank := by
  cases f <;> exact ⟨_,rfl,rfl⟩

theorem stable {a b : admission.Conflict} {f h : KatLang.DeclarationField}
    (first : a.field = key f) (next : b.field = key h) :
    admission.declarations.earlier (some a) b =
      .ok (if f.rank ≤ h.rank then a else b) := by
  obtain ⟨u,left,hu⟩ := rank f
  obtain ⟨v,right,hv⟩ := rank h
  simp [admission.declarations.earlier,first,next,left,right,UScalar.le_equiv,hu,hv,apply_ite]
  split <;> omega

theorem changed (n : Labels) (x y : graph.Definition) (k : admission.Field) :
    key (field n x y k) = k := by cases k <;> rfl

end RustM4.Admit
