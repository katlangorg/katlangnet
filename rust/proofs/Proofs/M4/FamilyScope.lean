import Proofs.M4.FamilyAppend

/-! Entering a block or parenthesized scope reserves a fresh table
after all earlier tables. No pending task could have named it. -/

namespace RustM4.ParserRoom.Registry

open Aeneas.Std katlang_kernel RustM3 parser
open parser.declarations (Table Declarations ScopeState)

variable {t : Units} {a b : raw.Tree} {ts us : Directory}
  {xs : List Action} {x : Action} {s u : Stack} {ids : List Nat}

theorem Transfer.fresh {tab : Table} (empty : tab.symbols.val = [])
    (blank : tab.order.val = []) : Transfer ts (ts ++ [tab]) := by
  refine ⟨by simp,?_,?_⟩
  · intro old v m
    rcases List.mem_append.mp m with prior | last
    · exact old v prior
    cases List.mem_singleton.mp last
    simp [Indexed,empty]
  intro i
  unfold order
  by_cases lt : i < ts.length
  · rw [List.getElem?_append_left lt]
  rw [List.getElem?_eq_none_iff.mpr (by omega : ts.length ≤ i),List.getElem?_append_right (by omega)]
  cases i - ts.length <;> simp [blank]

theorem Account.scope {tab : Table} {scope : ScopeState} (ok : Account t a ts xs)
    (empty : tab.symbols.val = []) (blank : tab.order.val = [])
    (pos : scope.table.val = ts.length) :
    Account t a (ts ++ [tab]) (.Body (.Scope scope) :: xs) := by
  have up : Transfer ts (ts ++ [tab]) := Transfer.fresh empty blank
  have mid := up.move ok
  have unused : scope.table.val ∉ levels xs := by
    intro m
    exact (Nat.ne_of_lt (ok.tasks.indices.2 _ m)) pos
  refine ⟨mid.slots,⟨⟨by simp [pos],unused⟩,mid.tasks⟩,?_⟩
  change Contents t a (order (ts ++ [tab]) scope.table.val ++ active (ts ++ [tab]) xs)
  have noKeys : order (ts ++ [tab]) scope.table.val = [] := by
    rw [up.same,pos]
    simp [order]
  rw [noKeys,List.nil_append]
  exact mid.written

theorem scope {p q : Parser} {body place} (ok : At t p)
    (call : declarations.Parser.scope p body place = .ok q) : At t q := by
  obtain ⟨_,prior,initial⟩ := ok
  rw [declarations.Parser.scope] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,push,call⟩ := returned call
  rw [Parser.body] at call
  obtain ⟨_,step,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨_,Targets.pushed prior step,?_⟩
  simp only [Host.pushedAny push]
  exact initial.scope rfl rfl rfl

end RustM4.ParserRoom.Registry
