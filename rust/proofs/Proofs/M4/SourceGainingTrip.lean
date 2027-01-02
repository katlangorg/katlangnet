import Proofs.M4.SourceGainingCourse
import Proofs.M4.SourceScheduledReportsTrip

/-! The detection walk. It enters a
body once and expands an expression once. Between them it only takes steps
from the stack or moves along one list. -/

namespace RustM4.Configured.SourceGaining

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution SourceScheduledReports

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {u : overlay.Map}
  {z : budget.Meter} {i : graph.Instance} {n : graph.Node}
  {Fit : katlang_kernel.«structure».gain.Gains → Prop} {y : katlang_kernel.reports.detection.State}
  {o : reports.Reports} {bs ns : List Nat} {x : reports.detection.Step}
  {xs : List reports.detection.Step}

/-- The entered bodies and the expanded expressions. -/
structure Trip (g p : graph.Graph) (Fit : katlang_kernel.«structure».gain.Gains → Prop) (seen : scope.Index Unit)
    (gains : katlang_kernel.«structure».gain.Gains) (imports : scope.Index graph.Site) (bs ns : List Nat) : Prop where
  sound : Aligned seen
  count : seen.entries.val.length = bs.length + ns.length
  bodies : ∀ i : Usize, i.val ∈ bs → Entry seen 0#usize i ()
  nodes : ∀ n : Usize, n.val ∈ ns → Entry seen 1#usize n ()
  once : bs.Nodup ∧ ns.Nodup
  low : (∀ i ∈ bs, i < g.bodies.val.length) ∧ ∀ n ∈ ns, n < g.nodes.val.length
  fit : Fit gains
  filed : Filed (units p) imports

private theorem below_range {xs : List Nat} {k : Nat} (once : xs.Nodup) (low : ∀ x ∈ xs, x < k) :
    xs.length ≤ k := by
  have := (once.subperm (fun x hit => List.mem_range.mpr (low x hit)) :
    xs.Subperm (List.range k)).length_le
  simpa using this

private theorem fees_le {xs : List Nat} {k : Nat} (once : xs.Nodup) (low : ∀ x ∈ xs, x < k) :
    (xs.map (fee g s)).sum ≤ ((List.range k).map (fee g s)).sum := by
  rw [← List.sum_toFinset _ once,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  apply Finset.sum_le_sum_of_subset
  intro x hit
  exact Finset.mem_range.mpr (low x (List.mem_toFinset.mp hit))

private theorem fee_length (xs : List Nat) : xs.length ≤ (xs.map (fee g s)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have : 1 ≤ fee g s x := by unfold fee; omega
    omega

/-- The stack and the table stay below the sizes of the program. -/
theorem Trip.room {seen gains imports} (t : Trip g p Fit seen gains imports bs ns)
    (c : Course g p s f u z Fit) : cap g s bs ns + 1 ≤ Usize.max ∧
      seen.entries.val.length < Usize.max := by
  have one := fees_le (g := g) (s := s) t.once.1 t.low.1
  have two := below_range t.once.2 t.low.2
  have three := fee_length (g := g) (s := s) bs
  have := c.space
  have := t.count
  unfold cap
  omega

theorem Trip.bound {seen gains imports} (t : Trip g p Fit seen gains imports bs ns) :
    bs.length + ns.length ≤ g.bodies.val.length + g.nodes.val.length := by
  have := below_range t.once.1 t.low.1
  have := below_range t.once.2 t.low.2
  omega

theorem Trip.gains {seen gains imports gains'} (t : Trip g p Fit seen gains imports bs ns)
    (fit : Fit gains') : Trip g p Fit seen gains' imports bs ns := {t with fit}

/-- A body that the walk meets. -/
theorem Trip.body {seen gains imports} (t : Trip g p Fit seen gains imports bs ns)
    (c : Course g p s f u z Fit) (low : i.val < g.bodies.val.length) :
    ∃ fresh w, scope.Index.insert seen 0#usize i () = .ok (fresh,w) ∧
      (fresh = true → Trip g p Fit w gains imports (i.val::bs) ns) ∧ (¬fresh = true → w = seen) := by
  obtain ⟨fresh,w,put,good,new,size⟩ := Ownership.insert t.sound 0#usize i () (t.room c).2
  refine ⟨fresh,w,put,fun yes => ?_,fun no => by simpa [no] using size⟩
  subst yes
  simp only [↓reduceIte] at size
  have missing : i.val ∉ bs := fun hit => (new.mp rfl) ⟨(),t.bodies i hit⟩
  refine ⟨good,?_,?_,?_,⟨List.nodup_cons.mpr ⟨missing,t.once.1⟩,t.once.2⟩,⟨?_,t.low.2⟩,t.fit,t.filed⟩
  · rw [size.1,List.length_append,List.length_singleton,t.count,List.length_cons]
    omega
  · intro j hit
    rcases List.mem_cons.mp hit with same | old
    · exact (size.2 _ _ _).mpr (.inr ⟨rfl,RustM2.eqval.mpr same,trivial⟩)
    · exact (size.2 _ _ _).mpr (.inl (t.bodies j old))
  · intro m hit
    exact (size.2 _ _ _).mpr (.inl (t.nodes m hit))
  · intro j hit
    rcases List.mem_cons.mp hit with rfl | old
    · exact low
    · exact t.low.1 j old

/-- An expression that the walk meets. -/
theorem Trip.node {seen gains imports} (t : Trip g p Fit seen gains imports bs ns)
    (c : Course g p s f u z Fit) (low : n.val < g.nodes.val.length) :
    ∃ fresh w, scope.Index.insert seen 1#usize n () = .ok (fresh,w) ∧
      (fresh = true → Trip g p Fit w gains imports bs (n.val::ns)) ∧ (¬fresh = true → w = seen) := by
  obtain ⟨fresh,w,put,good,new,size⟩ := Ownership.insert t.sound 1#usize n () (t.room c).2
  refine ⟨fresh,w,put,fun yes => ?_,fun no => by simpa [no] using size⟩
  subst yes
  simp only [↓reduceIte] at size
  have missing : n.val ∉ ns := fun hit => (new.mp rfl) ⟨(),t.nodes n hit⟩
  refine ⟨good,?_,?_,?_,⟨t.once.1,List.nodup_cons.mpr ⟨missing,t.once.2⟩⟩,⟨t.low.1,?_⟩,t.fit,t.filed⟩
  · rw [size.1,List.length_append,List.length_singleton,t.count,List.length_cons]
    omega
  · intro j hit
    exact (size.2 _ _ _).mpr (.inl (t.bodies j hit))
  · intro m hit
    rcases List.mem_cons.mp hit with same | old
    · exact (size.2 _ _ _).mpr (.inr ⟨rfl,RustM2.eqval.mpr same,trivial⟩)
    · exact (size.2 _ _ _).mpr (.inl (t.nodes m old))
  · intro j hit
    rcases List.mem_cons.mp hit with rfl | old
    · exact low
    · exact t.low.2 j old

/-- The state after a step. A body or an expression is new, or less is left. -/
def Later (g p : graph.Graph) (s : scope.Scopes) (Fit : katlang_kernel.«structure».gain.Gains → Prop)
    (bs ns : List Nat) (m : Nat) (z : katlang_kernel.reports.detection.State × reports.Reports) : Prop :=
  ∃ bs' ns' xs', Trip g p Fit z.1.seen z.1.gains z.2.imports bs' ns' ∧ Todo g s bs' ns' xs' ∧
    RustM4.Stack z.1.work xs' ∧ (bs.length + ns.length < bs'.length + ns'.length ∨
      bs'.length + ns'.length = bs.length + ns.length ∧ efforts g s xs' < m)

/-- The step is gone and adds nothing. -/
theorem Trip.gone (t : Trip g p Fit y.seen y.gains o.imports bs ns)
    (h : Todo g s bs ns (x::xs)) (stack : RustM4.Stack y.work xs) :
    Later g p s Fit bs ns (efforts g s (x::xs)) (y,o) := by
  refine ⟨bs,ns,xs,t,h.rest,stack,.inr ⟨rfl,?_⟩⟩
  have := effort_pos (g := g) (s := s) x
  rw [efforts_cons]
  omega

end RustM4.Configured.SourceGaining
