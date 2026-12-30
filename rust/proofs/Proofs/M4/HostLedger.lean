import Proofs.M4.HostFunds

/-! The work still owed bounds the length of the pending stack.
One advance of the extracted clock consumes a unit of the induction
bound even when the next action is a memo hit. -/

namespace RustM4.HostRules.Allowance

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

-- Resolve the imported expression operators to ordinary arithmetic.
local infixl:65 (priority := high) " + " => HAdd.hAdd
local infixl:70 (priority := high) " * " => HMul.hMul

variable {g : graph.Graph} {root q : Part} {d : Network} {s : admission.order.Order}
    {keep : graph.Instance → Bool} {R : Regions.Store} {names : List graph.Name}
    {keys spent spare : List ContextKey} {places : List Place} {height steps : Nat}
    {v z : Validation} {k : Usize} {p path : Path} {title : Option graph.Name}
    {label : Option graph.Member} {ps : List Part} {work storage n : Nat}

variable {plan : Plan g d root s keep R names keys places height steps} {rank : Nat}

def Ledger (_ : Plan g d root s keep R names keys places height steps)
    (v : Validation) (ps : List Part) (n rank : Nat) :=
  ∃ spent spare, History d root v keys spent spare ps ∧
    n + PendingCost g d names.length height spare ≤ rank ∧
    Pool places height steps (n + PendingCost g d names.length height spare)
      (PendingSpace g spare) v.chains v.clock

theorem Ledger.weaken {a : Nat} (h : Ledger plan v ps n rank) (less : a ≤ n) :
    Ledger plan v ps a rank := by
  obtain ⟨_,_,past,time,pool⟩ := h
  exact ⟨_,_,past,by omega,pool.smaller (Nat.add_le_add_right less _) le_rfl⟩

theorem Ledger.skip {xs : List Part} (h : Ledger plan v (xs ++ ps) n rank) :
    Ledger plan v ps n rank := by
  obtain ⟨_,_,past,time,pool⟩ := h
  exact ⟨_,_,past.skip,time,pool⟩

theorem Ledger.available (h : Ledger plan v ps n rank) :
    Room v.clock n 0 ∧ n ≤ rank ∧ n ≤ Usize.max := by
  obtain ⟨_,_,_,time,pool⟩ := h
  have fit := pool.intact.smaller (Nat.le_add_right _ _) (Nat.zero_le _)
  have high : v.clock.max_work.val ≤ Usize.max := by
    simp only [Usize.max,Usize.numBits]
    exact Nat.le_sub_one_of_lt v.clock.max_work.hBounds
  exact ⟨fit,by omega,by have := fit.time; omega⟩

theorem Ledger.tick {m : Meter} (h : Ledger plan v ps (n+1) rank)
    (pay : Pays v.clock m 1 0) (todo : walk.Pending Job) :
    Ledger plan {v with clock := m,todo} ps n (rank-1) := by
  obtain ⟨spent,spare,past,time,pool⟩ := h
  refine ⟨spent,spare,past.move rfl ⟨[],by simp⟩ (fun _ _ h => h),by omega,?_⟩
  exact pool.debit (.refl _) pay (by omega) (by omega)

end RustM4.HostRules.Allowance
