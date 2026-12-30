import Proofs.M4.ScopeHeadsUsed
import Proofs.M4.ScopeBudget
import Proofs.M4.OneEvent

/-! Charge the expanded names of a head only on its first insertion.
Distinct helpers of one unpacking can enter with the same signature.
The second copy in the numerical bound covers the conservative slot
check that also runs for an already indexed head. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}
  {l o : scope.Level} {e : scope.Entry} {a : graph.Algorithm}
  {cost : Nat → Nat} {ts jobs : Jobs}

structure HeadBudget (g : graph.Graph) (cost : Nat → Nat) : Prop where
  room : 2 * total cost (List.range g.patterns.val.length) ≤ Usize.max
  lists : ∀ id, DeclaredHead g id → ∃ ps, NamesAt g id ps ∧ ps.length ≤ cost id.val

def BinderCredit (s : scope.Scopes) (cost : Nat → Nat) : Prop :=
  ∃ ids : List Nat, ids.Nodup ∧ (∀ i ∈ ids, s.indexed.val[i]? = some true) ∧
    s.captures.entries.val.length ≤ total cost ids

theorem Initial.credit {base math} (start : Initial s g p base math) :
    BinderCredit s cost :=
  ⟨[],List.nodup_nil,by simp,by simp [total,start.noInput]⟩

theorem BinderCredit.room (credit : BinderCredit s cost) (budget : HeadBudget g cost)
    (count : Census g s) (head : DeclaredHead g e.signature)
    (low : e.signature.val < g.patterns.val.length) : CaptureRoom g s e := by
  obtain ⟨ids,once,seen,spent⟩ := credit
  have within : ids.Subperm (List.range g.patterns.val.length) := by
    apply once.subperm
    intro i hit
    exact List.mem_range.mpr (count.indexed ▸ (List.getElem?_eq_some_iff.mp (seen i hit)).choose)
  have old : total cost ids ≤ total cost (List.range g.patterns.val.length) :=
    subcost within cost
  have more := at_most_total cost (List.mem_range.mpr low)
  obtain ⟨ps,shape,bound⟩ := budget.lists _ head
  have capacity := budget.room
  have pos := RustM2.room
  exact ⟨ps,shape,by omega,by omega⟩

private theorem BinderCredit.enter (credit : BinderCredit s cost)
    (budget : HeadBudget g cost) (head : DeclaredHead g e.signature)
    (slot : Fresh g s e a l o ts) (registered : Enrolled g p s e a l o t jobs)
    (reuse : s.indexed.val[e.signature.val]? = some true → t.captures = s.captures) :
    BinderCredit t cost := by
  obtain ⟨ids,once,seen,spent⟩ := credit
  have hit : t.indexed.val[e.signature.val]? = some true := by
    rw [registered.signatures,List.getElem?_set_self slot.bound]
  have keep : ∀ i ∈ ids, t.indexed.val[i]? = some true := by
    intro i mem
    by_cases same : e.signature.val = i
    · rwa [←same]
    rw [registered.signatures,List.getElem?_set_ne (by omega)]
    exact seen _ mem
  by_cases prior : s.indexed.val[e.signature.val]? = some true
  · exact ⟨ids,once,keep,by rwa [reuse prior]⟩
  have newKey : e.signature.val ∉ ids := fun mem => prior (seen _ mem)
  obtain ⟨ps,expanded,added⟩ := registered.captures
  obtain ⟨_,expected,fit⟩ := budget.lists _ head
  cases unique_names expanded expected
  refine ⟨e.signature.val :: ids,List.nodup_cons.mpr ⟨newKey,once⟩,
    List.forall_mem_cons.mpr ⟨hit,keep⟩,?_⟩
  simp only [total,List.map_cons,List.sum_cons] at spent ⊢
  omega

theorem BinderCredit.after {x ys} (credit : BinderCredit s cost)
    (budget : HeadBudget g cost) (keys : HeadKeys g (x :: ts))
    (step : Event g p s ts x t ys) (reuse : Reuses s t x) : BinderCredit t cost := by
  cases step with
  | shared | present | last | child => exact credit
  | openLevel slot _ registered =>
    exact credit.enter budget (keys _ List.mem_cons_self) slot registered reuse
  | occurrence _ _ _ _ record =>
    unfold BinderCredit
    rwa [record.index,record.binders]

end RustM4.Ownership
