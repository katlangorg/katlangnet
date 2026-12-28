import Proofs.M4.Votes

namespace RustM4.Votes

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion RustM2

variable {d : Decoding} {s : Rule} {rows : List Row}

private theorem several (enough : 2 ≤ s.grounded.val)
    (complete : rows.any Row.isExhausted = false) (multi : 2 ≤ (rows.filter Row.isGrounded).length) :
    signature.search.Rule.failure s = .ok (some .Ambiguous) ∧
      rule rows = .refused .ambiguous := by
  refine ⟨by simp [signature.search.Rule.failure,enough],?_⟩
  unfold rule
  cases eq : rows.filter Row.isGrounded with
  | nil => simp [eq] at multi
  | cons a rest =>
    cases rest with
    | nil => simp [eq] at multi
    | cons => simp [complete]

private theorem emptyCase (ok : Count d s rows) (empty : rows.filter Row.isGrounded = []) :
    ∃ r, signature.search.Rule.failure s = .ok (some (reason r)) ∧
      rule rows = .refused r := by
  have zero : s.grounded.val = 0 := by simp [ok.grounded,empty]
  cases u : s.undetermined <;> cases b : s.unsupported <;> cases m : s.meaningless
  all_goals
    simp [signature.search.Rule.failure,rule,ok.complete,empty,←ok.unresolved,←ok.unsupported,
      ←ok.meaningless,zero,u,b,m,reason]

private theorem one (ok : Count d s rows) {r : Row}
    (unique : rows.filter Row.isGrounded = [r]) :
    ∃ failure, signature.search.Rule.failure s = .ok failure ∧
      result d s.chosen failure (rule rows) := by
  have just : s.grounded.val = 1 := by simp [ok.grounded,unique]
  have yes : r.isGrounded = true := (List.mem_filter.mp (by rw [unique]; simp :
      r ∈ rows.filter Row.isGrounded)).2
  obtain ⟨f,rfl⟩ : ∃ f, r = .consistent .grounded f := by
    cases r with
    | consistent verdict f => cases verdict <;> simp_all [Row.isGrounded]
    | _ => cases yes
  cases u : s.undetermined <;>
    simp [signature.search.Rule.failure,rule,ok.complete,unique,←ok.unresolved,
      u,eqval,just,result,reason,ok.value f unique]

theorem decision (covers : Covered d s rows) :
    ∃ failure, signature.search.Rule.failure s = .ok failure ∧
      result d s.chosen failure (rule rows) := by
  rcases covers with ok|⟨enough,complete,multi⟩
  · by_cases enough : 2 ≤ s.grounded.val
    · obtain ⟨get,conclusion⟩ := several enough ok.complete (by rwa [←ok.grounded])
      exact ⟨_,get,by rw [conclusion]; rfl⟩
    cases eq : rows.filter Row.isGrounded with
    | nil =>
      obtain ⟨r,get,conclusion⟩ := emptyCase ok eq
      exact ⟨_,get,by rw [conclusion]; rfl⟩
    | cons r rs =>
      cases rs with
      | nil => exact one ok eq
      | cons =>
        have len := ok.grounded
        simp [eq] at len
        omega
  obtain ⟨get,conclusion⟩ := several enough complete multi
  exact ⟨_,get,by rw [conclusion]; rfl⟩

theorem reference {sys fuel} (covers : Covered d s (table sys fuel)) :
    ∃ failure, signature.search.Rule.failure s = .ok failure ∧
      result d s.chosen failure (KatLang.SignatureCompletion.select sys fuel) := decision covers

end RustM4.Votes
