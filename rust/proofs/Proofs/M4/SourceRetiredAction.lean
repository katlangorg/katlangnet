import Proofs.M4.SourceRetiredRow
import Proofs.M4.SourceCloseAction
import Proofs.M4.UseExpressions

/-! A colon error can return a selector and let parsing continue.
Its receiver is still parked on the retired frame and the selector
is the current result. The error excludes a clean return. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery

theorem retired_action (n : raw.Node) (pos : layout.Index) : Preserves (.Expr (.Retired n pos)) := by
  intro w p s xs q seen _ pop stack roots step live
  change expression.Parser.retired {p with stack := s} n pos = .ok q at step
  have before : ResultRoot {p with stack := s} (.row n :: parked p xs) := by
    have result : ∃ k, p.result = some k := by
      have call := step
      rw [expression.Parser.retired] at call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨k,get,_⟩ := returned call
      exact ⟨k,Uses.Expr.last_result get⟩
    obtain ⟨k,get⟩ := result
    have eq : jobs p (.Expr (.Retired n pos) :: xs) = .row k :: .row n :: parked p xs := by
      simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.levels,
        Registry.key,List.append_assoc,get]
    exact ⟨k,get,eq ▸ roots.1⟩
  obtain ⟨tail,tables,groups,links,lists,out⟩ :=
    source_retired_row before (reached_indices (p := p) seen) step live
  apply returned_row (q := q) (xs := xs) (by rw [tail]; exact stack)
  · rw [parked_before (q := q) seen pop stack tables groups links lists]
    exact out
  exact fun clean => (Uses.Expr.retired step clean).elim

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
