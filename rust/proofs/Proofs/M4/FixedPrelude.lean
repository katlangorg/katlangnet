import Proofs.M4.NativeRegister
import Proofs.M4.NativeSeries

/-! Capacity for the fixed prelude. Each continuation consumes the next
actual registration and carries the postcondition to the following one. -/

namespace RustM4.SourceImage.Allocation

open Aeneas.Std katlang_kernel

variable {base g : graph.Graph} {n k : Nat} {owner root : graph.Instance}

private def Built (base g : graph.Graph) (n : Nat) (r : Result graph.Graph) :=
  ∃ h, r = .ok h ∧ Ready base h n ∧ g.bodies.val.length ≤ h.bodies.val.length

private def Many (base g : graph.Graph) (n : Nat) (owner : graph.Instance)
    (es : List Entry) (r : Result graph.Graph) :=
  ∃ h ids, r = .ok h ∧ Ready base h n ∧ Series g h owner es ids

private theorem next {label a b c contract e es} {f : graph.Member × graph.Graph → Result graph.Graph}
    (ready : Ready base g (k + 7)) (top : Owner base g owner)
    (matchesEntry : e = descriptor label contract a b c)
    (tail : ∀ i h, Ready base h k → Owner base h owner → Many base h n owner es (f (i,h))) :
    Many base g n owner (e::es) (Aeneas.Std.bind (prelude.register g owner label contract a b c) f) := by
  obtain ⟨m,i,h,add,more,pos,step,first⟩ := ready.offered top label contract a b c
  obtain ⟨u,ids,run,ok,last⟩ := tail m h more (top.later step.length)
  subst e
  exact ⟨u,(m,i)::ids,by rw [add,bind_ok,run],ok,Series.cons pos top.valid step first last⟩

set_option maxHeartbeats 6200000 in
theorem Ready.standard (s : Ready base g (n + 154)) (top : Owner base g owner) :
    ∃ h ids, prelude.builtins g owner = .ok h ∧ Ready base h n ∧
      Series g h owner SourceImage.standard ids := by
  change Many base g n owner SourceImage.standard _
  simp only [prelude.builtins,lift,bind_ok,SourceImage.standard]
  repeat
    refine next s top ?_ ?_
    · rfl
    intro _ _ s top
  exact ⟨_,[],rfl,s,Series.empty _ _ s.room⟩

theorem Ready.builtins (s : Ready base g (n + 154)) (top : Owner base g owner) :
    ∃ h, prelude.builtins g owner = .ok h ∧ Ready base h n ∧
      g.bodies.val.length ≤ h.bodies.val.length := by
  obtain ⟨h,_,run,good,all⟩ := s.standard top
  exact ⟨h,run,good,all.delta.length⟩

private theorem pair {formal short a b} {f : graph.Graph → Result graph.Graph}
    (ready : Ready base g (k + 9)) (top : Owner base g owner) (ns : Owner base g root)
    (tail : ∀ h, Ready base h k → Owner base h owner → Owner base h root → Built base h n (f h)) :
    Built base g n (Aeneas.Std.bind (prelude.math g owner root formal short a b) f) := by
  obtain ⟨h,add,more,size⟩ := ready.math top ns formal short a b
  obtain ⟨u,run,ok,last⟩ := tail h more (top.later size) (ns.later size)
  exact ⟨u,by rw [add,bind_ok,run],ok,size.trans last⟩

set_option maxHeartbeats 4400000 in
theorem Ready.mathematics (s : Ready base g (n + 189)) (top : Owner base g owner)
    (ns : Owner base g root) :
    ∃ h, prelude.mathematics g owner root = .ok h ∧ Ready base h n ∧
      g.bodies.val.length ≤ h.bodies.val.length := by
  change Built base g n _
  simp only [prelude.mathematics,lift,bind_ok]
  repeat
    refine pair s top ns ?_
    intro _ s top ns
  exact s.math top ns _ _ _ _

end RustM4.SourceImage.Allocation
