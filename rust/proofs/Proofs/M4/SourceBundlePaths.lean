import Proofs.M4.SourceParserTail
import Proofs.M4.SourceDeclarationRoots
import Proofs.M4.BlockAppend

/-! A parser row write appends one job to a single bundle. Even
before the writer is known, every previous edge survives and a
clean path may be extended through the new occurrence. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel parser ParserRoom SourceFormJobs
open SourceImage.Discovery (Job)

variable {a b : raw.Tree} {out : raw.Bundle} {n : raw.Node} {xs : List Job}

structure AddedRow (a b : raw.Tree) (out : raw.Bundle) (n : raw.Node) : Prop where
  shape : b = {a with bundles := b.bundles}
  appends : rows b out = rows a out ++ [.row n]
  same : ∀ k, k ≠ out → rows b k = rows a k

theorem added_row (write : raw.Tree.put a out n = .ok b) : AddedRow a b out n := by
  have fact := Blocks.put write
  have shape : b = {a with bundles := b.bundles} := by
    unfold raw.Tree.put at write
    obtain ⟨⟨_,_⟩,_,write⟩ := returned write
    obtain ⟨⟨opt,_⟩,_,write⟩ := returned write
    cases opt
    · simp at write
    obtain ⟨_,_,write⟩ := returned write
    cases Result.ok_injective write
    rfl
  refine ⟨shape,?_,?_⟩
  · obtain ⟨v,u,get,hit,eq⟩ := fact.position
    simp [rows,get,hit,eq]
  intro k ne
  exact congrArg (fun v => ((Option.map (fun x : alloc.vec.Vec raw.Node => x.val) v).getD []).map Job.row)
    (fact.other k.val (fun same => ne (UScalar.eq_of_val_eq same.symm)))

theorem AddedRow.prior (edit : AddedRow a b out n) (k) : rows a k ⊆ rows b k := by
  by_cases same : k = out
  · rw [same,edit.appends]
    exact List.subset_append_left _ _
  rw [edit.same k same]

theorem AddedRow.carried (edit : AddedRow a b out n) {i j}
    (path : Contains a i j) : Contains b i j := by
  refine Contains.transport ?_ ?_ path
  · intro k e read
    refine ⟨e,by rw [edit.shape]; exact read,?_⟩
    cases e.form with
    | Call | Select => exact List.cons_subset_cons _ (edit.prior _)
    | Dot _ _ args _ =>
      cases args with
      | none => exact List.Subset.refl _
      | some => exact List.cons_subset_cons _ (edit.prior _)
    | Capture | List => exact edit.prior _
    | Comparison => rw [edit.shape]; exact List.Subset.refl _
    | _ => exact List.Subset.refl _
  intro k u read
  refine ⟨u,by rw [edit.shape]; exact read,?_,?_⟩
  · intro j hit
    rcases List.mem_append.mp hit with left | right
    · exact List.mem_append_left _ (edit.prior _ left)
    exact List.mem_append_right _ (edit.prior _ right)
  intro d mem
  refine ⟨mem,?_⟩
  rw [edit.shape]
  exact List.Subset.refl _

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
