import Proofs.M4.Spent

namespace RustM4.Access

open Aeneas.Std katlang_kernel Ownership RustM2

variable {s : scope.Scopes} {g : graph.Graph} {word : graph.Name}
variable {start owner : Option graph.Instance} {steps : Nat} {f : Flow}

def commitSeed (f : Flow) (i : Slot) (word : graph.Name) : Option graph.Instance → Result Flow
  | none => .ok f
  | some who => exposure.settle.Flow.include f i ⟨word,who⟩

def afterReads (f : Flow) (i : Slot) (word : graph.Name) (steps : Nat)
    (owner : Option graph.Instance) (run : Result Flow) : Prop :=
  if available f < steps then
    ∃ k : Usize, k.val = f.clock.reads.val + available f ∧ run = .ok (denied (debit f k))
  else
    ∃ k : Usize, k.val = f.clock.reads.val + steps ∧ run = commitSeed (debit f k) i word owner

theorem parameter_path (h : Captured s g word start steps owner)
    (index : Aligned s.captures) (clear : f.clock.failure = none) (i : Slot) :
    afterReads f i word steps owner (exposure.collect.Flow.parameter_loop start f g s i word) := by
  induction h generalizing f with
  | miss =>
    rw [exposure.collect.Flow.parameter_loop]
    simp only [afterReads,Nat.not_lt_zero,ite_false]
    exact ⟨f.clock.reads,rfl,rfl⟩
  | @found j l a x level body held =>
    rw [exposure.collect.Flow.parameter_loop]
    by_cases cap : available f = 0
    · simp [afterReads,cap,limit f clear cap]
      exact ⟨f.clock.reads,rfl,rfl⟩
    obtain ⟨k,read,size,_⟩ := attempt f clear (Nat.pos_of_ne_zero cap)
    obtain ⟨_,get,spec⟩ := indexed index (binderHead l a) word
    rw [(spec x).mpr held] at get
    have lookup := head_read level body get
    unfold afterReads
    rw [ite_eq_right (by omega)]
    exact ⟨k,size,by simp [read,lookup,core.option.Option.is_some,commitSeed,debit]⟩
  | @next j l a steps owner level body absent _ ih =>
    rw [exposure.collect.Flow.parameter_loop]
    by_cases cap : available f = 0
    · simp [afterReads,cap,limit f clear cap]
      exact ⟨f.clock.reads,rfl,rfl⟩
    obtain ⟨k,read,size,remaining⟩ := attempt f clear (Nat.pos_of_ne_zero cap)
    have get : scope.Index.get s.captures (binderHead l a) word = .ok none := by
      apply searchable index
      intro x
      exact ⟨by simp,fun old => (absent ⟨x,old⟩).elim⟩
    have lookup := head_read level body get
    have ownerAt : scope.Scopes.level s j = .ok l := by simp [scope.Scopes.level,fetch,level]
    have tail := ih (f := debit f k) clear
    unfold afterReads at tail ⊢
    have change : (debit f k).clock.reads.val = f.clock.reads.val + 1 := size
    split at tail
    · rw [ite_eq_left (by omega)]
      obtain ⟨v,value,run⟩ := tail
      exact ⟨v,by omega,by simpa [read,lookup,ownerAt,core.option.Option.is_some,debit] using run⟩
    rw [ite_eq_right (by omega)]
    obtain ⟨v,value,run⟩ := tail
    exact ⟨v,by omega,by simpa [read,lookup,ownerAt,core.option.Option.is_some,debit] using run⟩

end RustM4.Access
