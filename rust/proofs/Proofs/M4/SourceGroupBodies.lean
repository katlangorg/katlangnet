import Proofs.M4.SourceGroupPaths
import Proofs.M4.SourceRawCarriers

/-! Parentheses retain every path to a declaring scope. Treat the
copied expression as the new live root of the path, without requiring
a second visit to the child's old handle. -/

namespace RustM4.SourceAdmission.SourceBranches.Contains

open Aeneas.Std katlang_kernel SourceFormJobs

theorem grouped {a t : raw.Tree} {i b : raw.Body} {span : source.Span} {n : raw.Node}
    (call : raw.Tree.group a i span = .ok (n,t))
    (declares : ∃ v, t.bodies.val[b.val]? = some v ∧ v.declarations.val ≠ []) :
    Contains t b (.row n) ↔ Contains t b (.body i) := by
  obtain ⟨s,e,get,frame,address,written,shape⟩ := source_group_paths call
  have read : t.nodes.val[n.val]? = some e := by simp [written,address]
  rcases shape with asBlock | ⟨empty,closed,kind⟩
  · exact block read asBlock
  have scope : t.bodies.val[i.val]? = some s := by
    rw [congrArg raw.Tree.bodies frame]
    exact get
  have same (r : raw.Bundle) : rows t r = rows a r := by
    unfold rows
    rw [congrArg raw.Tree.bundles frame]
  have other : b ≠ i := by
    rintro rfl
    obtain ⟨v,atBody,nonempty⟩ := declares
    cases Option.some.inj (atBody.symm.trans scope)
    exact nonempty empty
  rw [output scope empty ((same _).trans closed) other,same]
  rcases kind with ⟨form,noRows⟩ | form | ⟨k,x,one,old,form,_⟩
  · simp [operands read,form,uses,noRows]
  · rw [operands read,form,uses,same]
  have keep : t.nodes.val[k.val]? = some x := by
    rwa [written,List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).choose]
  simp only [one,List.mem_singleton,exists_eq_left]
  exact copied read keep form

end RustM4.SourceAdmission.SourceBranches.Contains
