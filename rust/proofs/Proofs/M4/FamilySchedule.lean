import Proofs.M4.FamilyRegister

/-! A pending head is backed by a scope farther down the stack.
An unfinished clause holds one of that scope's family indices. -/

namespace RustM4.ParserRoom.Registry

open Aeneas.Std katlang_kernel RustM3 parser
open parser.declarations (Table Declarations ScopeState)

variable {t : Units} {a b : raw.Tree} {ts us : Directory}
  {xs : List Action} {x : Action} {s u : Stack} {ids : List Nat}

theorem State.pop (ok : State t a ts s) (call : Stack.pop s = .ok (some x,u)) :
    Before t a ts u x := by
  obtain ⟨ys,prior,safe⟩ := ok
  cases ys with
  | nil => rw [Machine.done prior] at call;cases Result.ok_injective call
  | cons y ys =>
    obtain ⟨_,get,next⟩ := Machine.pop prior
    cases Result.ok_injective (get.symm.trans call)
    exact ⟨_,next,safe⟩

theorem State.push (ok : State t a ts s) (call : Stack.push s x = .ok u)
    (none : key x = []) (safe : ∀ rest, Next t ts rest x) : State t a ts u := by
  obtain ⟨ys,prior,slots,tasks,written⟩ := ok
  refine ⟨_,Targets.pushed prior call,slots,⟨safe _,tasks⟩,?_⟩
  simpa only [active,levels,List.flatMap_cons,none,List.nil_append] using written

theorem Before.rest (ok : Before t a ts s x) (none : key x = []) : State t a ts s := by
  obtain ⟨ys,prior,slots,⟨_,tasks⟩,written⟩ := ok
  refine ⟨_,prior,slots,tasks,?_⟩
  simpa only [active,levels,List.flatMap_cons,none,List.nil_append] using written

theorem Before.restore (ok : Before t a ts s x) (call : Stack.push s x = .ok u) :
    State t a ts u := by
  obtain ⟨ys,prior,ready⟩ := ok
  exact ⟨_,Targets.pushed prior call,ready⟩

theorem Scheduled.indices (ok : Scheduled t ts xs) :
    (levels xs).Nodup ∧ ∀ i ∈ levels xs, i < ts.length := by
  induction xs with
  | nil => simp [levels]
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := ok
    obtain ⟨unique,small⟩ := ih tail
    change (key x ++ levels xs).Nodup ∧ ∀ i ∈ key x ++ levels xs, i < ts.length
    cases x with
    | Body d =>
      cases d <;> try exact ⟨unique,small⟩
      exact ⟨List.nodup_cons.mpr ⟨first.2,unique⟩,List.forall_mem_cons.mpr ⟨first.1,small⟩⟩
    | _ => exact ⟨unique,small⟩

theorem Scheduled.lift (ok : Scheduled t ts xs) (size : ts.length ≤ us.length)
    (keep : ∀ i, ∀ j ∈ order ts i, j ∈ order us i) : Scheduled t us xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := ok
    refine ⟨?_,ih tail⟩
    cases x with
    | Body d =>
      cases d <;> try exact first
      · exact ⟨first.1.trans_le size,first.2⟩
      obtain ⟨i,atLevel,mem⟩ := List.mem_flatMap.mp first.2
      exact ⟨first.1,List.mem_flatMap.mpr ⟨i,atLevel,keep i _ mem⟩⟩
    | _ => exact first

theorem Contents.reorder {js} (ok : Contents t a ids) (perm : js.Perm ids) :
    Contents t a js :=
  ⟨(perm.append_right _).nodup_iff.mpr ok.distinct,
   fun i mem => ok.editing i (perm.mem_iff.mp mem),ok.complete,ok.words⟩

end RustM4.ParserRoom.Registry
