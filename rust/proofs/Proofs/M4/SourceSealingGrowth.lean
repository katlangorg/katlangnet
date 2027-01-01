import Proofs.M4.SourceReplayingSealing
import Proofs.M4.PlacementCalls

/-! A choice writes the table of parameter lists and nothing else in the program. This holds for
every run that returns, so no state is needed. -/

namespace RustM4.Configured.SourceSealing

open Aeneas Aeneas.Std Result katlang_kernel Access.Root
open Access.Placement.Pass (Output)

/-- Only the table of parameter lists may differ, and it does not become shorter. -/
structure Enlarged (g h : graph.Graph) : Prop where
  frame : h = {g with patterns := h.patterns}
  longer : g.patterns.val.length ≤ h.patterns.val.length

variable {g h j : graph.Graph} {α β : Type}

theorem Enlarged.refl (g : graph.Graph) : Enlarged g g := ⟨rfl,Nat.le_refl _⟩

theorem Enlarged.trans (a : Enlarged g h) (b : Enlarged h j) : Enlarged g j :=
  ⟨by rw [b.frame,a.frame],a.longer.trans b.longer⟩

private theorem Enlarged.members (a : Enlarged g h) : h.members = g.members := by rw [a.frame]

theorem Enlarged.bodies (a : Enlarged g h) : h.bodies = g.bodies := by rw [a.frame]

private theorem Enlarged.nodes (a : Enlarged g h) : h.nodes = g.nodes := by rw [a.frame]

/-- Stored markers and demands stay stored. -/
theorem Enlarged.neat (a : Enlarged g h) {u : signature.Use} (neat : Neat g u) : Neat h u := by
  refine ⟨fun i hi => a.members ▸ neat.1 i hi,fun q hq => ?_⟩
  obtain ⟨reference,callee,patterns⟩ := neat.2 q hq
  exact ⟨a.nodes ▸ reference,a.bodies ▸ callee,patterns.trans_le a.longer⟩

/-- Stored plans stay stored. -/
theorem Enlarged.planned (a : Enlarged g h) {x : signature.seal.Plan} (planned : Planned g x) : Planned h x := by
  obtain ⟨own,parameters,dependencies⟩ := planned
  refine ⟨own.trans_le a.longer,parameters.trans_le a.longer,fun q hq => ?_⟩
  obtain ⟨reference,callee,patterns⟩ := dependencies q hq
  exact ⟨a.nodes ▸ reference,a.bodies ▸ callee,patterns.trans_le a.longer⟩

/-- Every run that returns leaves a grown program. -/
abbrev Enlarges (g : graph.Graph) {α : Type} [Output α] (r : Result α) : Prop :=
  Returns (fun p => Enlarged g (Output.arena p)) r

theorem grown_skip [Output β] {m : Result α} {k : α → Result β} (next : ∀ a, Enlarges g (k a)) :
    Enlarges g (Aeneas.Std.bind m k) := by
  intro v run
  obtain ⟨a,_,last⟩ := returned run
  exact next a v last

theorem grown_on [Output α] [Output β] {m : Result α} {k : α → Result β} (one : Enlarges g m)
    (next : ∀ a, Enlarges (Output.arena a) (k a)) : Enlarges g (Aeneas.Std.bind m k) := by
  intro v run
  obtain ⟨a,go,last⟩ := returned run
  exact (one a go).trans (next a v last)

theorem grown_end [Output α] {a : α} (same : Enlarged g (Output.arena a)) : Enlarges g (.ok a) := by
  intro v run
  cases Result.ok_injective run
  exact same

scoped macro "growth_step" : tactic => `(tactic| first
  | (apply grown_end; exact ⟨rfl,Nat.le_refl _⟩)
  | (apply grown_on; rotate_left; port_arg)
  | (apply grown_skip; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair])

/-- A push that returned. -/
theorem push_ran {v w : alloc.vec.Vec α} {x : α} (run : alloc.vec.Vec.push v x = .ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · cases Result.ok_injective run
    simp
  · simp at run

/-- A new list goes to the end of the table. -/
theorem signature_grows (g xs) : Enlarges g (graph.Graph.signature g xs) := by
  intro v run
  unfold graph.Graph.signature at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨t,push,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨rfl,by simp [Output.arena,push_ran push]⟩

private theorem set_length (v : alloc.vec.Vec α) (i : Usize) (o : Option α) :
    v.val.length ≤ (v.slice.set_opt i o).val.length := by
  rw [Slice.set_opt_val_eq,List.length_set_opt]
  exact Nat.le_refl _

theorem put_grows (g list p) : Enlarges g (signature.shapes.put g list p) := by
  intro v run
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec graph.Pattern))
      g.patterns.slice list = .ok (g.patterns.val[list.val]?,g.patterns.slice.set_opt list) := RustM3.update _ _
  simp only [signature.shapes.put,lift,alloc.vec.Vec.deref_mut,bind_ok,write,uncurry_apply_pair] at run
  cases read : g.patterns.val[list.val]? with
  | none => simp [read] at run
  | some xs =>
    rw [read] at run
    obtain ⟨ys,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨rfl,set_length _ _ _⟩

theorem replace_grows (g list i b) : Enlarges g (signature.shapes.replace g list i b) := by
  intro v run
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec graph.Pattern))
      g.patterns.slice list = .ok (g.patterns.val[list.val]?,g.patterns.slice.set_opt list) := RustM3.update _ _
  simp only [signature.shapes.replace,lift,alloc.vec.Vec.deref_mut,bind_ok,write,uncurry_apply_pair] at run
  cases read : g.patterns.val[list.val]? with
  | none =>
    rw [read] at run
    cases Result.ok_injective run
    exact ⟨rfl,set_length _ _ _⟩
  | some xs =>
    rw [read] at run
    obtain ⟨⟨o,back⟩,_,run⟩ := returned run
    cases o <;> cases Result.ok_injective run <;> exact ⟨rfl,set_length _ _ _⟩

end RustM4.Configured.SourceSealing
