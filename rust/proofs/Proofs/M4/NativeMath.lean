import Proofs.M4.NativePairs
import Proofs.M4.NativeRegister

namespace RustM4.SourceImage.Allocation

open Aeneas.Std katlang_kernel

variable {base g : graph.Graph} {n k : Nat} {owner root : graph.Instance}

private def Available (base g : graph.Graph) (n : Nat) (owner root : graph.Instance)
    (es : List FunctionNames) (r : Result graph.Graph) :=
  ∃ h ids, r = .ok h ∧ Ready base h n ∧ Pairs g h owner root es ids

private theorem next {formal short a b} {e : FunctionNames} {es} {f : graph.Graph → Result graph.Graph}
    (ready : Ready base g (k + 9)) (top : Owner base g owner) (ns : Owner base g root)
    (diff : owner ≠ root)
    (spelling : bytes short = RustM2.Encoding.units e.2.1)
    (spec : descriptor formal .Math a b (Array.to_slice (Aeneas.Std.Array.empty U8)) =
      plain e.1 e.2.2 .Math)
    (tail : ∀ h, Ready base h k → Owner base h owner → Owner base h root →
      Available base h n owner root es (f h)) :
    Available base g n owner root (e::es)
      (Aeneas.Std.bind (prelude.math g owner root formal short a b) f) := by
  obtain ⟨m,l,i,u,h,add,more,pos,first,last,native,direct⟩ :=
    ready.dual top ns formal short a b
  have step := Both.step diff first last
  obtain ⟨t,ids,run,ok,rest⟩ := tail h more (top.later step.length) (ns.later step.length)
  rw [spec] at native
  rw [spelling] at direct
  exact ⟨t,(m,l,i)::ids,by rw [add,bind_ok,run],ok,
    Pairs.cons pos top.valid ns.valid step ⟨native,direct⟩ rest⟩

set_option maxHeartbeats 6200000 in
theorem Ready.pairs (s : Ready base g (n + 189)) (top : Owner base g owner)
    (ns : Owner base g root) (diff : owner ≠ root) :
    ∃ h ids, prelude.mathematics g owner root = .ok h ∧ Ready base h n ∧
      Pairs g h owner root functions ids := by
  change Available base g n owner root functions _
  simp only [prelude.mathematics,lift,bind_ok,functions]
  repeat
    refine next s top ns diff ?_ ?_ ?_
    · rfl
    · rfl
    intro _ s top ns
  rw [← Aeneas.Std.bind_pure (prelude.math _ _ _ _ _ _ _)]
  refine next s top ns diff ?_ ?_ ?_
  · rfl
  · rfl
  intro _ s _ _
  exact ⟨_,[],rfl,s,Pairs.empty _ _ _ s.room diff⟩

end RustM4.SourceImage.Allocation
