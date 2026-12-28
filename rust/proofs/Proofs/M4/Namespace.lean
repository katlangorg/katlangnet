import Proofs.M4.ReadOpen
import Proofs.M4.SingleTier

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure» solve

variable {g : graph.Graph} {s : scope.Scopes} {n : graph.Node} {f : Facts}
variable {m : graph.Name} {x : Open} {c : Changes}

theorem observe (c : Changes) (i : graph.Instance) (ns : Namespace)
    (room : c.dependencies.val.length < Usize.max) :
    ∃ d, Changes.observe c i ns = .ok (ns,d) ∧ d.changed = c.changed ∧
      d.dependencies.val.length ≤ c.dependencies.val.length + 1 := by
  obtain ⟨v,push,eq⟩ := RustM2.push c.dependencies i room
  cases ns <;> simp [Changes.observe,charged,charge,Changes.wait,push,eq]

theorem normalize (bound : ∀ i, x = .Provider i → i.val < f.summaries.val.length)
    (room : c.dependencies.val.length < Usize.max) :
    ∃ y d, opens.Facts.open_namespace f x c = .ok (y,d) ∧
      unfoldOpen f x = some y ∧ d.changed = c.changed ∧
      d.dependencies.val.length ≤ c.dependencies.val.length + 1 := by
  cases x with
  | Provider i =>
    have get := List.getElem?_eq_getElem (bound i rfl)
    let a := f.summaries.val[i.val]'(bound i rfl)
    have current : f.summaries.val[i.val]? = some a := get
    obtain ⟨d,seen,flag,size⟩ := observe c i a.direct room
    refine ⟨surface a.direct,d,?_,?_,flag,size⟩
    · simp [opens.Facts.open_namespace,summary current,seen]
      cases a.direct <;> rfl
    · simp [unfoldOpen,current]
  | _ => exact ⟨_,c,rfl,rfl,rfl,by omega⟩

theorem member_step (valid : Addressed g f)
    (aligned : Aligned s.properties) (known : Indexed g s) (ok : Published g f)
    (edge : Segment g n m) (x : Open) :
    ∃ y, opens.Facts.open_step f g s n x = .ok y ∧ Edge g s f n m x y ∧
      ∀ i, y = .Provider i → i.val < f.summaries.val.length := by
  cases x with
  | Provider i =>
    obtain ⟨e,receiver,site,fall,atNode,dot⟩ := edge
    have get := (Admit.expr_iff g _ _).mpr atNode
    obtain ⟨out,rule⟩ := shows aligned known ok.table i m
    have look := rule.run aligned ok.table
    cases out with
    | some k =>
      obtain ⟨p,member⟩ := rule.stored ok
      refine ⟨.Provider p.body,?_,.member rule member,?_⟩
      · simp [opens.Facts.open_step,get,dot,look,(Admit.property_iff g _ _).mpr member]
      · intro j eq
        cases eq
        exact valid.member _ _ member
    | none =>
      obtain ⟨out,_,read⟩ := indexed aligned i m
      cases out with
      | none =>
        exact ⟨.Missing n,by simp [opens.Facts.open_step,get,dot,look,miss aligned read],
          .miss read,by simp⟩
      | some k =>
        have hit := (read k).mp rfl
        exact ⟨.Private n,by simp [opens.Facts.open_step,get,dot,look,property aligned hit],
          .withheld rule hit,by simp⟩
  | _ => exact ⟨_,rfl,.carry (by simp),by simp⟩

end RustM4.Lookup
