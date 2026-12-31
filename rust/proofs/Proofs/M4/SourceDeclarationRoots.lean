import Proofs.M4.SourceDeclarePaths
import Proofs.M4.SourceFrontierDeclare

/-! A declaration goes to a body owned by a waiting parser frame.
Find a particular occurrence of that owner, add the dependency and
put the owner back in its original place among the roots. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel SourceImage.Discovery

variable {a b : raw.Tree} {xs ys : List Job} {i : raw.Body} {d : raw.Declaration}

theorem Covers.permute (old : Covers a xs) (move : xs.Perm ys) : Covers a ys := by
  intro j u read full
  obtain ⟨k,mem,path⟩ := old j u read full
  exact ⟨k,move.subset mem,path⟩

theorem declared_roots (write : raw.Tree.declare a i d = .ok b)
    (owner : Job.body i ∈ xs) :
    b = {a with bodies := b.bodies} ∧
    (Frontier a (declared a [d] ++ xs) → Frontier b xs) ∧
    (Covers a (declared a [d] ++ xs) → Covers b xs) := by
  obtain ⟨pre,tail,rfl⟩ := List.mem_iff_append.mp owner
  have move : (declared a [d] ++ (pre ++ .body i :: tail)).Perm
      (.body i :: (declared a [d] ++ (pre ++ tail))) := by
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_middle
  obtain ⟨keep,paths⟩ := source_declare_paths (xs := pre ++ tail) write
  exact ⟨keep,fun old => ((old.permute move).declare write).permute List.perm_middle.symm,
    fun old => (paths (old.permute move)).permute List.perm_middle.symm⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
