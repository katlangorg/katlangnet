import Proofs.M4.SourceKeepingLoop
import Generated.KatlangKernel
import Proofs.M4.SourceLocatingCopies

/-! A metered rewrite gives a new copy to the occurrence that it handles. Its other functions keep
the copies of all old places, and none of them changes a name or a declaration. -/

namespace RustM4.Configured.SourceKeeping.Keeping

open Aeneas Aeneas.Std Result katlang_kernel
open Access.Root
open Access.Placement.Pass (uncurryPair)
open SourceScheduledRewriting (place_edit)
open SourceLocating (Steady associated stamped)

/-- The map inside a result. -/
private class Output (α : Type) where
  map : α → overlay.Map

private instance : Output overlay.Map := ⟨id⟩
private instance {β : Type} : Output (overlay.Map × β) := ⟨Prod.fst⟩
private instance (priority := low) {α β : Type} [Output β] : Output (α × β) :=
  ⟨fun p => Output.map p.2⟩

private abbrev Keeps (m : overlay.Map) {α : Type} [Output α] (call : Result α) :=
  Returns (fun p => Steady m (Output.map p)) call

variable {m : overlay.Map} {α β : Type}

private theorem finish [Output α] (p : α) (same : Steady m (Output.map p)) :
    Keeps m (.ok p) := by
  intro q call
  cases Result.ok_injective call
  exact same

private theorem skip [Output β] {call : Result α} {k : α → Result β}
    (tail : ∀ a, Keeps m (k a)) : Keeps m (Aeneas.Std.bind call k) := by
  intro p run
  obtain ⟨a,_,rest⟩ := returned run
  exact tail a p rest

private theorem chain [Output α] [Output β] {call : Result α} {k : α → Result β}
    (first : Keeps m call) (tail : ∀ a, Keeps (Output.map a) (k a)) :
    Keeps m (Aeneas.Std.bind call k) := by
  intro p run
  obtain ⟨a,step,rest⟩ := returned run
  exact (first a step).trans (tail a p rest)

local macro "still" : tactic => `(tactic| first
  | (apply finish; exact Steady.refl _)
  | (apply chain; rotate_left; port_arg)
  | (apply skip; port_arg)
  | simp only [uncurryPair]
  | split)

private theorem associate (m n x) : Keeps m (overlay.Map.associate m n x) :=
  fun _ run => (associated run).2.2.1

private theorem stamp (m n r x) : Keeps m (overlay.Map.stamp m n r x) :=
  fun _ run => (stamped run).2

private theorem confirm (m n) : Keeps m (overlay.Map.confirm m n) := by
  intro u run
  unfold overlay.Map.confirm at run
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,place_edit] at run
  cases read : m.places.val[n.val]? with
  | none =>
    rw [read] at run
    dsimp only at run
    cases Result.ok_injective run
    simp only [RustM3.Slots.untouched]
    exact .refl m
  | some p =>
    rw [read] at run
    dsimp only at run
    cases Result.ok_injective run
    intro j q at_
    change ∃ z, (RustM3.write m.places n {p with confirmed := true}).val[j]? = some z ∧ _
    rw [RustM3.write_val]
    by_cases same : n.val = j
    · subst same
      cases Option.some.inj (read.symm.trans at_)
      exact ⟨_,List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose,rfl,rfl,rfl⟩
    exact ⟨q,by rw [List.getElem?_set_ne same]; exact at_,rfl,rfl,rfl⟩

private theorem copied (m g n t) : Keeps m (overlay.Map.from m g n t) := by
  unfold overlay.Map.from
  repeat' first | apply associate | apply stamp | still

private theorem spread (m g n x) : Keeps m (overlay.Map.spread m g n x) := by
  unfold overlay.Map.spread
  repeat' first | apply associate | still

private theorem children (m g n) : Keeps m (overlay.Map.children m g n) := by
  unfold overlay.Map.children
  repeat' first | apply copied | still

private theorem generated (g m t x) : Keeps m (rewrite.generated g m t x) := by
  unfold rewrite.generated
  repeat' first | apply associate | still

private theorem emit (b g m k own parent) :
    Keeps m (katlang_kernel.rewrite.Builder.emit b g m k own parent) := by
  unfold katlang_kernel.rewrite.Builder.emit
  repeat' first | apply generated | still

private theorem grouped (g m r l) : Keeps m (rewrite.group g m r l) := by
  unfold rewrite.group
  repeat' first | apply generated | still

private theorem part_loop (ps e) : ∀ b g m, Keeps m (katlang_kernel.rewrite.Builder.part_loop b g m ps e) := by
  apply katlang_kernel.rewrite.Builder.part_loop.fixpoint_induct ps e
    (motive := fun loop => ∀ b g m, Keeps m (loop b g m))
  · frame_admissible
  intro loop ih b g m
  dsimp only
  repeat' first | apply ih | apply emit | apply grouped | still

private theorem part (b g m ps i j) : Keeps m (katlang_kernel.rewrite.Builder.part b g m ps i j) := by
  unfold katlang_kernel.rewrite.Builder.part
  repeat' first | apply part_loop | still

private theorem build (b g m ps) : Keeps m (katlang_kernel.rewrite.Builder.build b g m ps) := by
  unfold katlang_kernel.rewrite.Builder.build
  repeat' first | apply part | still

private theorem suffix (r g m b ps t) : Keeps m (katlang_kernel.rewrite.Rewrites.suffix r g m b ps t) := by
  unfold katlang_kernel.rewrite.Rewrites.suffix
  repeat' first | apply part | still

private theorem composed (r g m b ps t) :
    Keeps m (katlang_kernel.rewrite.Rewrites.composed r g m b ps t) := by
  unfold katlang_kernel.rewrite.Rewrites.composed
  repeat' first | apply part | apply suffix | still

private theorem share (r g m b c i d) : Keeps m (katlang_kernel.rewrite.Rewrites.share r g m b c i d) := by
  unfold katlang_kernel.rewrite.Rewrites.share
  repeat' first | apply build | apply composed | still

private theorem demanded (r g m s c i z) :
    Keeps m (katlang_kernel.rewrite.Rewrites.demanded r g m s c i z) := by
  unfold katlang_kernel.rewrite.Rewrites.demanded
  repeat' first | apply share | still

private theorem invoke (g m n r) : Keeps m (rewrite.invoke g m n r) := by
  unfold rewrite.invoke
  repeat' first | apply copied | still

private theorem insert_call (r g m i d n a) :
    Keeps m (rewrite.Rewrites.insert_call r g m i d n a) := by
  unfold rewrite.Rewrites.insert_call
  repeat' first | apply invoke | still

private theorem lifted_receiver (g m c n o) :
    Keeps m (rewrite.Rewrites.lifted_receiver g m c n o) := by
  unfold rewrite.Rewrites.lifted_receiver
  repeat' first | apply copied | apply spread | still

private theorem forward (r g m s c i z) :
    Keeps m (katlang_kernel.rewrite.forward.Rewrites.forward r g m s c i z) := by
  unfold katlang_kernel.rewrite.forward.Rewrites.forward
  repeat' first | apply build | apply invoke | still

/-- The call keeps all old copies and replaces the copy of `n` at its end. -/
private abbrev Ends (n : graph.Node) (m : overlay.Map) {α : Type} [Output α] (call : Result α) :=
  Returns (fun p => ∃ w o, Steady m w ∧ overlay.Map.replace w n o = .ok (Output.map p)) call

variable {n : graph.Node}

private theorem skipped [Output β] {call : Result α} {k : α → Result β}
    (tail : ∀ a, Ends n m (k a)) : Ends n m (Aeneas.Std.bind call k) := by
  intro p run
  obtain ⟨a,_,rest⟩ := returned run
  exact tail a p rest

private theorem chained [Output α] [Output β] {call : Result α} {k : α → Result β}
    (first : Keeps m call) (tail : ∀ a, Ends n (Output.map a) (k a)) :
    Ends n m (Aeneas.Std.bind call k) := by
  intro p run
  obtain ⟨a,step,rest⟩ := returned run
  obtain ⟨w,o,kept,last⟩ := tail a p rest
  exact ⟨w,o,(first a step).trans kept,last⟩

/-- The calls after the replacement only charge the meter. -/
private theorem last [Output β] {o : graph.Node} {k : overlay.Map → Result β}
    (same : ∀ u, Returns (fun p => Output.map p = u) (k u)) :
    Ends n m (Aeneas.Std.bind (overlay.Map.replace m n o) k) := by
  intro p run
  obtain ⟨u,step,rest⟩ := returned run
  exact ⟨m,o,.refl m,by rw [same u p rest]; exact step⟩

private theorem charged (r : rewrite.Rewrites) (g : graph.Graph) (z : budget.Meter) (i : Usize)
    (u : overlay.Map) : Returns (fun p => Output.map p = u) (do
      let i1 ← katlang_kernel.rewrite.records g
      let i2 ← lift (core.num.Usize.saturating_sub i1 i)
      let (_, z1) ← budget.Meter.allocate z i2
      ok (r,g,u,z1)) := by
  intro p run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  rfl

private theorem occurs (r g m s c i n z) :
    Ends n m (katlang_kernel.rewrite.Rewrites.occurrence r g m s c (i,n) z) := by
  unfold katlang_kernel.rewrite.Rewrites.occurrence
  simp only [uncurryPair]
  repeat' first
    | (refine last fun u => ?_; exact charged _ _ _ _ u)
    | apply forward | apply children | apply demanded | apply insert_call
    | apply lifted_receiver | apply spread | apply stamp | apply confirm
    | (apply chained; rotate_left; port_arg)
    | (apply skipped; port_arg)
    | still

/-- An occurrence keeps all old copies and replaces its own one at the end. -/
theorem occurrence {r g s c i z p}
    (run : katlang_kernel.rewrite.Rewrites.occurrence r g m s c (i,n) z = .ok p) :
    ∃ w o, Steady m w ∧ overlay.Map.replace w n o = .ok p.2.2.1 := occurs _ _ _ _ _ _ _ _ p run

end RustM4.Configured.SourceKeeping.Keeping
