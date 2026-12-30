import Proofs.M4.SourceKeyFill
import Proofs.M4.SourceOccurrences

/-! The repeated flag chooses only the comparison path. On a returned
scan, the winner is determined by the written declaration sequence
and the actual fields of each occurrence. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel RustM2 Written.Keys Structural Completion ParentGraph

theorem source_first_conflict {g : graph.Graph} {i : graph.Node} {acc : Slice host.Access}
    {d : Network} {s : admission.order.Order} {c : Option admission.Conflict}
    (active : Active g i d) (empty : acc.val = []) (sequence : Admit.Walk.Sequence g d (.Expr i) s)
    (call : admission.declarations.conflict g acc s = .ok c) :
    FirstConflict g acc d (.Expr i) c := by
  cases flag : s.repeated with
  | false => exact Labels.distinct active sequence flag call
  | true =>
    obtain ⟨xs,tour,_,result⟩ := sequence.visit
    obtain ⟨start,new,initial,_⟩ := freshTracker g acc
    have execution := call
    simp only [admission.declarations.conflict,flag,ite_true,new,bind_ok,
      admission.declarations.Tracker.add,core.slice.Slice.iter] at execution
    obtain ⟨_,add,_⟩ := returned execution
    obtain ⟨filled,build,_⟩ := returned add
    obtain ⟨sound,done⟩ := Tracker.fill active empty sequence tour initial build
    obtain ⟨l,mark⟩ := assigned sound.catalog
    obtain ⟨os,data,packed⟩ := Tracker.occurrences active tour done mark (List.Subset.refl _)
    rw [←result.before] at packed
    have exactResult := Written.fromStored flag new build sound.catalog.addresses packed
    exact ⟨xs,os,tour,⟨l,faithful sound done mark,data⟩,
      Result.ok_injective (call.symm.trans exactResult)⟩

end RustM4.SourceAdmission
