import Relations.M4.SearchSpace

namespace RustM4.Support

open Aeneas.Std katlang_kernel

def Separate (xs : SearchSpace) : Prop :=
  xs.Pairwise fun a b => ∀ v, Extends a.values.val v → ¬ Extends b.values.val v

def Keeps (goal : Goal) (pending rest : SearchSpace) (next : Option Assignment) : Prop :=
  ∀ v, compatible goal pending v ↔
    compatible goal rest v ∨ ∃ a, next = some a ∧ Extends a.values.val v

structure AdvancesOnce (size : Nat) (goal : Goal) (pending rest : SearchSpace)
    (next : Option Assignment) : Prop where
  width : shape size rest
  distinct : Separate (next.toList ++ rest)
  decreases : mass rest < mass pending
  covers : Keeps goal pending rest next
  emitted : ∀ a, next = some a → pending.head? = some a ∧ Complete a.values.val ∧
    a.values.val.length = size
  refines : ∀ v, Contains rest v → Contains pending v

/-- Sufficient local conditions on a partial classification. An
unresolved trial can prune only on evidence true of every extension.
A complete trial must settle the corresponding acceptance test. -/
structure Admissible (goal : Goal) (a : Assignment) (p : Goal) : Prop where
  safe : ∀ v, eligible goal a v → p v
  done : Complete a.values.val → ∀ v, Extends a.values.val v → p v → goal v

end RustM4.Support
