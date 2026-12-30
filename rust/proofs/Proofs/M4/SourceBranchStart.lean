import Proofs.M4.SourceBranchAppend
import Proofs.M4.SourcePreludeBranches
import Proofs.M4.InitialImage
import Proofs.M4.MeterStorage
import Proofs.M4.Acquired

/-! Start in the empty graph, follow source lowering, and exclude
new conditional families and pending bodies throughout the prelude. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel Lowering SourceImage

theorem Guarded.install {g h : graph.Graph} {p ops} (ok : Guarded g)
    (call : prelude.install g ops = .ok (p,h)) (old : Preserved g h) :
    Guarded h ∧ Carries g h := by
  apply ok.extend old.2.2.1
  intro i a low read
  obtain ⟨_,kind,clear⟩ := source_prelude_branches call i a low read
  exact ⟨clear,fun family => by cases kind.symm.trans family⟩

theorem initial {t cap profile d g h ops p v}
    (read : parser.parse t cap profile = .ok d) (stage : Initial t d ops g h p v) :
    Guarded v := by
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  cases Result.ok_injective (first.symm.trans stage.first)
  obtain ⟨_,blank,index,_,empty,_⟩ := Lowering.start
  cases Result.ok_injective (blank.symm.trans stage.first)
  have old : Guarded g := by
    constructor
    · intro i a hit
      simp [empty] at hit
    intro a hit
    simp [empty] at hit
  have kept : Keeps g.bodies.val h.bodies.val := by
    intro i a hit
    simp [empty] at hit
  obtain ⟨source,_⟩ := old.append index budget kept stage.appended
  exact (source.install stage.install stage.ready.holds).1

end RustM4.SourceAdmission.SourceBranches
