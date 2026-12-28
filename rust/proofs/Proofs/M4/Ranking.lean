import Relations.M4.Ranking
import Proofs.M4.Errors

namespace RustM4.Written

open Aeneas.Std katlang_kernel

theorem priority (f : KatLang.DeclarationField) : rank (Admit.key f) = f.rank := by
  cases f <;> rfl

theorem chosen (f : admission.Field) :
    ∃ k, admission.Field.rank f = .ok k ∧ k.val = rank f := by
  cases f <;> exact ⟨_,rfl,rfl⟩

private theorem absent {xs : List admission.Conflict} {k : Nat}
    (lt : ∀ c ∈ xs, k < rank c.field) :
    xs.find? (fun c => rank c.field == k) = none := by
  apply List.find?_eq_none.mpr
  intro c mem
  exact fun eq => (lt c mem).ne (beq_iff_eq.mp eq).symm

theorem first_at {xs : List admission.Conflict} {result}
    (correct : Best xs result) : selected xs = result := by
  cases result with
  | none =>
    change xs = [] at correct
    subst xs
    rfl
  | some c =>
    obtain ⟨least,first⟩ := correct
    have bounds : rank c.field ≤ 4 := by cases c.field <;> decide
    have lower (k : Nat) (lt : k < rank c.field) :=
      absent (xs := xs) (fun d mem => lt.trans_le (least d mem))
    let order := [0,1,2,3,4]
    have split : ∃ l r, order = l ++ rank c.field :: r ∧ ∀ k ∈ l, k < rank c.field := by
      have h : rank c.field = 0 ∨ rank c.field = 1 ∨ rank c.field = 2 ∨
          rank c.field = 3 ∨ rank c.field = 4 := by omega
      rcases h with e|e|e|e|e
      · exact ⟨[],[1,2,3,4],by rw [e];rfl,by simp⟩
      · exact ⟨[0],[2,3,4],by rw [e];rfl,by simp [e]⟩
      · exact ⟨[0,1],[3,4],by rw [e];rfl,by simp [e]⟩
      · exact ⟨[0,1,2],[4],by rw [e];rfl,by simp [e]⟩
      · exact ⟨[0,1,2,3],[],by rw [e];rfl,by simp [e]⟩
    obtain ⟨l,r,parts,below⟩ := split
    have none : l.findSome? (fun k => xs.find? (fun c => rank c.field == k)) = none := by
      apply List.findSome?_eq_none_iff.mpr
      exact fun k mem => lower k (below k mem)
    change order.findSome? _ = _
    rw [parts,List.findSome?_append,none]
    simp [List.findSome?,first]

theorem more {xs held} (correct : Best xs held) (c : admission.Conflict) :
    ∃ r, admission.declarations.earlier held c = .ok r ∧ Best (xs ++ [c]) (some r) := by
  cases held with
  | none =>
    change xs = [] at correct
    exact ⟨c,rfl,by simp [Best,correct]⟩
  | some a =>
    obtain ⟨least,saved⟩ := correct
    obtain ⟨i,left,hi⟩ := chosen a.field
    obtain ⟨j,right,hj⟩ := chosen c.field
    simp only [admission.declarations.earlier,left,right,bind_ok,UScalar.le_equiv,hi,hj]
    split
    next keep =>
      refine ⟨a,rfl,?_,by rw [List.find?_append,saved];rfl⟩
      intro d mem
      rcases List.mem_append.mp mem with old|here
      · exact least _ old
      cases List.mem_singleton.mp here
      exact keep
    next lower =>
      have lt : rank c.field < rank a.field := Nat.lt_of_not_ge lower
      have past := absent (xs := xs) (fun d mem => lt.trans_le (least d mem))
      refine ⟨c,rfl,?_,?_⟩
      · intro d mem
        rcases List.mem_append.mp mem with old|here
        · exact Nat.le_trans lt.le (least _ old)
        cases List.mem_singleton.mp here
        exact le_rfl
      rw [List.find?_append,past]
      simp

private theorem forRank {n g xs fs} (pairs : List.Forall₂ (Reports n g) xs fs) (k : Nat) :
    Option.Rel (Reports n g) (xs.find? (fun c => rank c.field == k))
      (fs.find? (fun f => f.rank == k)) := by
  induction pairs with
  | nil => exact .none
  | @cons c f cs fs item _ ih =>
    rw [List.find?_cons,List.find?_cons,item.2,priority]
    split
    · exact .some item
    exact ih

theorem sameReport {n g e xs}
    (pairs : List.Forall₂ (Reports n g) xs (KatLang.declarationDifferences e)) :
    Option.Rel (Reports n g) (selected xs) (KatLang.declarationConflict? e) := by
  suffices ∀ ns : List Nat,
      Option.Rel (Reports n g)
        (ns.findSome? fun k => xs.find? (fun c => rank c.field == k))
        (ns.findSome? fun k => (KatLang.declarationDifferences e).find? (fun f => f.rank == k)) from
    this [0,1,2,3,4]
  intro ns
  induction ns with
  | nil => exact .none
  | cons k ks ih =>
    have link := forRank pairs k
    simp only [List.findSome?]
    generalize xs.find? _ = l at link ⊢
    generalize (KatLang.declarationDifferences e).find? _ = r at link ⊢
    cases link with
    | none => exact ih
    | some item => exact .some item

end RustM4.Written
