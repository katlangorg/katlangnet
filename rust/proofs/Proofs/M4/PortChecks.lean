import Proofs.M4.RootEdges

namespace RustM4.Access.Ports

open Aeneas.Std katlang_kernel Root

/-- A path consults several providers but always appends the single
reader of the enclosing word. Place lookups here select the source of
an edge, and do not supply a new reader. -/
abbrev Checks (g : graph.Graph) (k : Slot) (x : Flow) (r : Result Flow) :=
  Returns (fun y => Safe g x → Inside x k → Progress g x y) r

variable {g : graph.Graph} {k : Slot} {x y : Flow} {α : Type}

theorem done (sets : y.sets = x.sets) (levels : y.levels = x.levels)
    (locations : y.places = x.places) : Checks g k x (.ok y) := by
  intro z call s _
  cases Result.ok_injective call
  exact same s sets levels locations

theorem omitCall {m : Result α} {f : α → Result Flow}
    (tail : ∀ a, Checks g k x (f a)) : Checks g k x (Aeneas.Std.bind m f) := by
  intro z call
  obtain ⟨a,_,step⟩ := returned call
  exact tail a z step

theorem compose {m : Result Flow} {f : Flow → Result Flow}
    (first : Checks g k x m) (tail : ∀ v, Checks g k v (f v)) :
    Checks g k x (Aeneas.Std.bind m f) := by
  intro z call s v
  obtain ⟨a,h,step⟩ := returned call
  have move := first a h s v
  exact move.thenDo (tail a z step move.safe (move.keep v))

theorem charged {call : Result (α × budget.Meter)} {f : α × budget.Meter → Result Flow}
    (tail : ∀ a m, Checks g k {x with clock := m} (f (a,m))) :
    Checks g k x (Aeneas.Std.bind call f) := by
  intro z run s v
  obtain ⟨⟨a,m⟩,_,step⟩ := returned run
  have move : Progress g x {x with clock := m} := same s rfl rfl rfl
  exact move.thenDo (tail a m z step move.safe v)

theorem edgeTo (g : graph.Graph) (x : Flow) (i k : Slot) :
    Checks g k x (exposure.Flow.edge x i k) :=
  fun _ h => (Root.connected 0#usize x i k h).2 g

theorem need (g : graph.Graph) (x : Flow) (k : Slot) (n : exposure.Need) :
    Checks g k x (exposure.settle.Flow.include x k n) :=
  fun _ h s _ => (Root.included 0#usize x k n h).2 g s

scoped macro "check_step" : tactic => `(tactic|
  first
  | apply edgeTo
  | apply need
  | exact done rfl rfl rfl
  | (apply charged; intro; intro)
  | (apply compose; rotate_left; intro)
  | (apply omitCall; port_arg)
  | split
  | simp only [uncurry_apply_pair,Function.uncurry_apply_pair])

theorem reading (x : Flow) (g : graph.Graph) (m : graph.Member)
    (k : Slot) : Checks g k x (exposure.Flow.read x g m k) := by
  unfold exposure.Flow.read
  repeat' check_step

set_option maxHeartbeats 650000 in
theorem crossing (x : Flow) (g : graph.Graph) (i : graph.Instance)
    (k : Slot) (mode : exposure.paths.Trail) :
    Checks g k x (exposure.paths.Flow.crossing x g i k mode) := by
  unfold exposure.paths.Flow.crossing
  repeat' check_step

end RustM4.Access.Ports
