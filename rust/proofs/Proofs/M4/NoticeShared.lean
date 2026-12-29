import Proofs.M4.NoticeRemaining
import Proofs.M4.NoticeOrdinary

/-! Connect the count computed for the owner with the binding checks
used by the renderer. The shared range need not be the last one. -/

namespace RustM4.Reporting.Forward

open Aeneas.Std katlang_kernel

def Accounts (s : scope.Scopes) (owner : graph.Instance) (items : Slice graph.Pattern) : Prop :=
  ∀ n, ∃ b, scope.Scopes.binding s owner n = .ok b ∧
    (b.isSome = true ↔ n ∈ items.val.filterMap Patterns.capture)

private theorem counts {xs : List Item} {keys : Names} (seen : Names)
    (keyed : xs.map (·.unless) = keys.map some) :
    xs.countP (needed (fun n => decide (n ∈ seen))) = keys.countP (pending seen) := by
  induction xs generalizing keys with
  | nil => cases keys <;> simp_all
  | cons x xs ih =>
    cases keys with
    | nil => simp at keyed
    | cons k ks =>
      simp only [List.map_cons,List.cons.injEq] at keyed
      rw [List.countP_cons,List.countP_cons,ih keyed.2]
      simp [needed,pending,keyed.1]

theorem Indexed.shared {s is₀ is₁ os owner d r items m count m'}
    (ix : Indexed s is₀ os) (cached : Shared os r) (names : Accounts s owner items)
    (run : rewrite.forward.Ordinary.remaining r items m = .ok (count,m'))
    (ready : m'.failure = none)
    (push : alloc.vec.Vec.push is₀ ⟨owner,.Unsupplied d ⟨r.first,r.end,count⟩⟩ = .ok is₁) :
    Indexed s is₁ os := by
  obtain ⟨le,xs,tail,read,length,keys,keyed,unique,tracked⟩ := cached
  have len : xs.length = keys.length := by simpa using congrArg List.length keyed
  have number := remaining unique tracked (by rw [← len]; exact length) run ready
  apply ix.add (owns := fun n => decide (n ∈ items.val.filterMap Patterns.capture))
    push le read length
  · intro x _ n _
    obtain ⟨b,lookup,eq⟩ := names n
    exact ⟨b,lookup,Bool.eq_iff_iff.mpr (by simpa using eq)⟩
  exact (counts _ keyed).trans number.symm

end RustM4.Reporting.Forward
