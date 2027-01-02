import Proofs.M4.SourceKeepingLoop
import Generated.KatlangKernel
import Proofs.M4.SourceChoosingClock

/-! An occurrence and everything that it calls only charge the meter. So its limits stay, its
counters grow, and a failure stays. -/

namespace RustM4.Configured.SourceKeeping.Metering

open Aeneas Aeneas.Std Result katlang_kernel
open Access.Root
open Access.Placement.Pass (uncurryPair)
open SourceChoosing (Later allocate_runs spend_runs)
open SourceAdmission.SourceBranches SourceScheduledSettlement

/-- The meter inside a result. -/
private class Clock (α : Type) where
  meter : α → budget.Meter

private instance : Clock budget.Meter := ⟨id⟩
private instance {β : Type} : Clock (budget.Meter × β) := ⟨Prod.fst⟩
private instance (priority := low) {α β : Type} [Clock β] : Clock (α × β) :=
  ⟨fun p => Clock.meter p.2⟩

/-- One loop returns the meter in parts. -/
private instance : Clock (alloc.vec.Vec rewrite.forward.Omission × Usize × Usize × Usize × Usize ×
    Usize × Usize × Usize × Usize × Option budget.Stop × Option Usize × scope.Index Unit) :=
  ⟨fun (_,a,b,c,d,e,f,g,h,i,j,_) => ⟨a,b,c,d,e,f,g,h,i,j⟩⟩

private abbrev Turns (m : budget.Meter) {α : Type} [Clock α] (call : Result α) :=
  Returns (fun p => Later m (Clock.meter p)) call

variable {m : budget.Meter} {α β : Type}

private theorem finish [Clock α] (p : α) (same : Later m (Clock.meter p)) : Turns m (.ok p) := by
  intro q call
  cases Result.ok_injective call
  exact same

private theorem skip [Clock β] {call : Result α} {k : α → Result β}
    (tail : ∀ a, Turns m (k a)) : Turns m (Aeneas.Std.bind call k) := by
  intro p run
  obtain ⟨a,_,rest⟩ := returned run
  exact tail a p rest

private theorem chain [Clock α] [Clock β] {call : Result α} {k : α → Result β}
    (first : Turns m call) (tail : ∀ a, Turns (Clock.meter a) (k a)) :
    Turns m (Aeneas.Std.bind call k) := by
  intro p run
  obtain ⟨a,step,rest⟩ := returned run
  exact (first a step).trans (tail a p rest)

local macro "still" : tactic => `(tactic| first
  | (apply finish; exact Later.refl _)
  | (apply chain; rotate_left; port_arg)
  | (apply skip; port_arg)
  | simp only [uncurryPair]
  | split)

private theorem allocate (m n) : Turns m (budget.Meter.allocate m n) := by
  intro p run
  obtain ⟨⟨_,_⟩,again,later,_⟩ := finishes (allocate_runs m n)
  cases Result.ok_injective (again.symm.trans run)
  exact later

private theorem spend (m n) : Turns m (budget.Meter.spend m n) := by
  intro p run
  obtain ⟨⟨_,_⟩,again,later,_⟩ := finishes (spend_runs m n)
  cases Result.ok_injective (again.symm.trans run)
  exact later

private theorem ordinary_loop0 (items) :
    ∀ m b i, Turns m (rewrite.forward.Rewrites.ordinary_loop0 m items b i) := by
  apply rewrite.forward.Rewrites.ordinary_loop0.fixpoint_induct items
    (motive := fun loop => ∀ m b i, Turns m (loop m b i))
  · frame_admissible
  intro loop ih m b i
  dsimp only
  repeat' first | apply ih | apply spend | still

private theorem ordinary_loop1 (s i items) :
    ∀ v m j names, Turns m (rewrite.forward.Rewrites.ordinary_loop1 v s i m items j names) := by
  apply rewrite.forward.Rewrites.ordinary_loop1.fixpoint_induct s i items
    (motive := fun loop => ∀ v m j names, Turns m (loop v m j names))
  · frame_admissible
  intro loop ih v m j names
  dsimp only
  repeat' first | apply ih | apply allocate | still

private theorem ordinary (r g s i ps m) :
    Turns m (rewrite.forward.Rewrites.ordinary r g s i ps m) := by
  unfold rewrite.forward.Rewrites.ordinary
  repeat' first | apply ordinary_loop0 | apply ordinary_loop1 | apply allocate | still

private theorem remaining_loop (i j names items) :
    ∀ m seen n k, Turns m (rewrite.forward.Ordinary.remaining_loop i j names items m seen n k) := by
  apply rewrite.forward.Ordinary.remaining_loop.fixpoint_induct i j names items
    (motive := fun loop => ∀ m seen n k, Turns m (loop m seen n k))
  · frame_admissible
  intro loop ih m seen n k
  dsimp only
  repeat' first | apply ih | apply spend | still

private theorem remaining (o items m) : Turns m (rewrite.forward.Ordinary.remaining o items m) := by
  unfold rewrite.forward.Ordinary.remaining
  repeat' first | apply remaining_loop | still

private theorem refused (r g s i d m) :
    Turns m (rewrite.forward.Rewrites.refused_ordinary r g s i d m) := by
  unfold rewrite.forward.Rewrites.refused_ordinary
  repeat' first | apply ordinary | apply remaining | apply allocate | still

private theorem arguments_loop (v b o v1 i i1 t c v3 g s n own first items) :
    ∀ v2 m missing b1 supplied i2, Turns m (katlang_kernel.rewrite.forward.Rewrites.arguments_loop
      v b o v1 v2 i i1 t c v3 g s n m own missing b1 supplied first items i2) := by
  apply katlang_kernel.rewrite.forward.Rewrites.arguments_loop.fixpoint_induct
    v b o v1 i i1 t c v3 g s n own first items
    (motive := fun loop => ∀ v2 m missing b1 supplied i2, Turns m (loop v2 m missing b1 supplied i2))
  · frame_admissible
  intro loop ih v2 m missing b1 supplied i2
  dsimp only
  repeat' first | apply ih | apply spend | apply allocate | still

private theorem arguments (r g s i d m) :
    Turns m (katlang_kernel.rewrite.forward.Rewrites.arguments r g s i d m) := by
  unfold katlang_kernel.rewrite.forward.Rewrites.arguments
  repeat' first | apply refused | apply arguments_loop | still

private theorem sources_loop (g r s i) :
    ∀ m b w, Turns m (katlang_kernel.rewrite.forward.Rewrites.sources_loop g r s i m b w) := by
  apply katlang_kernel.rewrite.forward.Rewrites.sources_loop.fixpoint_induct g r s i
    (motive := fun loop => ∀ m b w, Turns m (loop m b w))
  · frame_admissible
  intro loop ih m b w
  dsimp only
  repeat' first | apply ih | apply spend | still

private theorem sources (r g s i d m) :
    Turns m (katlang_kernel.rewrite.forward.Rewrites.sources r g s i d m) := by
  unfold katlang_kernel.rewrite.forward.Rewrites.sources
  repeat' first | apply sources_loop | still

private theorem forward (r g u s c i m) :
    Turns m (katlang_kernel.rewrite.forward.Rewrites.forward r g u s c i m) := by
  unfold katlang_kernel.rewrite.forward.Rewrites.forward
  repeat' first | apply arguments | apply allocate | still

private theorem demanded (r g u s c i m) :
    Turns m (katlang_kernel.rewrite.Rewrites.demanded r g u s c i m) := by
  unfold katlang_kernel.rewrite.Rewrites.demanded
  repeat' first | apply sources | apply spend | still

private theorem occurs (r g u s c i m) :
    Turns m (katlang_kernel.rewrite.Rewrites.occurrence r g u s c i m) := by
  unfold katlang_kernel.rewrite.Rewrites.occurrence
  repeat' first | apply forward | apply demanded | apply allocate | still

/-- An occurrence only charges the meter. -/
theorem occurrence {r g u s c i p}
    (run : katlang_kernel.rewrite.Rewrites.occurrence r g u s c i m = .ok p) : Later m p.2.2.2 :=
  occurs _ _ _ _ _ _ _ p run

end RustM4.Configured.SourceKeeping.Metering
