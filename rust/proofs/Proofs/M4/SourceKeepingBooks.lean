import Proofs.M4.SourceKeepingLoop
import Generated.KatlangKernel

/-! An occurrence and everything that it calls keep the table of lifted names. Only the change of a
parameter list writes to it. -/

namespace RustM4.Configured.SourceKeeping.Booking

open Aeneas Aeneas.Std Result katlang_kernel
open Access.Root
open Access.Placement.Pass (uncurryPair)

/-- The tables inside a result. -/
private class Output (α : Type) where
  book : α → rewrite.Rewrites

private instance : Output rewrite.Rewrites := ⟨id⟩
private instance {β : Type} : Output (rewrite.Rewrites × β) := ⟨Prod.fst⟩
private instance (priority := low) {α β : Type} [Output β] : Output (α × β) :=
  ⟨fun p => Output.book p.2⟩

private abbrev Keeps (r : rewrite.Rewrites) {α : Type} [Output α] (call : Result α) :=
  Returns (fun p => (Output.book p).lifted = r.lifted) call

variable {r : rewrite.Rewrites} {α β : Type}

private theorem finish [Output α] (p : α) (same : (Output.book p).lifted = r.lifted) :
    Keeps r (.ok p) := by
  intro q call
  cases Result.ok_injective call
  exact same

private theorem skip [Output β] {call : Result α} {k : α → Result β}
    (tail : ∀ a, Keeps r (k a)) : Keeps r (Aeneas.Std.bind call k) := by
  intro p run
  obtain ⟨a,_,rest⟩ := returned run
  exact tail a p rest

private theorem chain [Output α] [Output β] {call : Result α} {k : α → Result β}
    (first : Keeps r call) (tail : ∀ a, Keeps (Output.book a) (k a)) :
    Keeps r (Aeneas.Std.bind call k) := by
  intro p run
  obtain ⟨a,step,rest⟩ := returned run
  exact (tail a p rest).trans (first a step)

local macro "still" : tactic => `(tactic| first
  | (apply finish; rfl)
  | (apply chain; rotate_left; port_arg)
  | (apply skip; port_arg)
  | simp only [uncurryPair]
  | split)

private theorem register (r k rows) : Keeps r (rewrite.Rewrites.register r k rows) := by
  unfold rewrite.Rewrites.register
  repeat' still

private theorem suffix (r g m b ps t) : Keeps r (katlang_kernel.rewrite.Rewrites.suffix r g m b ps t) := by
  unfold katlang_kernel.rewrite.Rewrites.suffix
  repeat' first | apply register | still

private theorem composed (r g m b ps t) :
    Keeps r (katlang_kernel.rewrite.Rewrites.composed r g m b ps t) := by
  unfold katlang_kernel.rewrite.Rewrites.composed
  repeat' first | apply suffix | still

private theorem share (r g m b c i d) : Keeps r (katlang_kernel.rewrite.Rewrites.share r g m b c i d) := by
  unfold katlang_kernel.rewrite.Rewrites.share
  repeat' first | apply register | apply composed | still

private theorem demanded (r g m s c i z) :
    Keeps r (katlang_kernel.rewrite.Rewrites.demanded r g m s c i z) := by
  unfold katlang_kernel.rewrite.Rewrites.demanded
  repeat' first | apply share | still

private theorem insert_call (r g m i d n a) :
    Keeps r (rewrite.Rewrites.insert_call r g m i d n a) := by
  unfold rewrite.Rewrites.insert_call
  repeat' still

private theorem ordinary (r g s i ps z) :
    Keeps r (rewrite.forward.Rewrites.ordinary r g s i ps z) := by
  unfold rewrite.forward.Rewrites.ordinary
  repeat' still

private theorem refused (r g s i d z) :
    Keeps r (rewrite.forward.Rewrites.refused_ordinary r g s i d z) := by
  unfold rewrite.forward.Rewrites.refused_ordinary
  repeat' first | apply ordinary | still

private theorem arguments (r g s i d z) :
    Keeps r (katlang_kernel.rewrite.forward.Rewrites.arguments r g s i d z) := by
  unfold katlang_kernel.rewrite.forward.Rewrites.arguments
  repeat' first | apply refused | still

private theorem forward (r g m s c i z) :
    Keeps r (katlang_kernel.rewrite.forward.Rewrites.forward r g m s c i z) := by
  unfold katlang_kernel.rewrite.forward.Rewrites.forward
  repeat' first | apply arguments | still

private theorem occurs (r g m s c i z) :
    Keeps r (katlang_kernel.rewrite.Rewrites.occurrence r g m s c i z) := by
  unfold katlang_kernel.rewrite.Rewrites.occurrence
  repeat' first | apply forward | apply demanded | apply insert_call | still

/-- An occurrence lifts no name. -/
theorem occurrence {g m s c i z p}
    (run : katlang_kernel.rewrite.Rewrites.occurrence r g m s c i z = .ok p) : p.1.lifted = r.lifted :=
  occurs _ _ _ _ _ _ _ p run

end RustM4.Configured.SourceKeeping.Booking
