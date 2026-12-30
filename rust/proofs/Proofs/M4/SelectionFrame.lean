import Proofs.M4.PlacementCalls

/-! Selection can replace a parameter list or rebuild a row. Until
ordered rewrite it cannot change the definition kind. Keep this field
along with all fields protected by physical placement. -/

namespace RustM4.Access.Placement.SelectionFrame

open Aeneas.Std katlang_kernel Root
open Pass (Output)

def written (a : graph.Algorithm) := (retained a,a.kind)

structure Same (g h : graph.Graph) : Prop where
  members : h.members = g.members
  names : h.names = g.names
  levels : h.levels = g.levels
  fields : h.bodies.val.map written = g.bodies.val.map written

variable {g h j : graph.Graph} {α β : Type}

theorem Same.stable (p : Same g h) : Stable g h := by
  refine ⟨p.members,p.names,p.levels,?_⟩
  have eq := congrArg (List.map Prod.fst) p.fields
  simp only [List.map_map] at eq
  exact eq

theorem Same.branches (p : Same g h) :
    h.bodies.val.map (fun b => (b.kind,b.pending)) =
      g.bodies.val.map (fun b => (b.kind,b.pending)) := by
  have eq := congrArg (List.map (fun b => (b.2,b.1.pending))) p.fields
  simp only [List.map_map] at eq
  exact eq

theorem Same.trans (first : Same g h) (next : Same h j) : Same g j :=
  ⟨next.members.trans first.members,next.names.trans first.names,
    next.levels.trans first.levels,next.fields.trans first.fields⟩

theorem Same.edit {i a back} (edit : graph.Graph.edit g i = .ok (a,back))
    (x : graph.Algorithm) (same : written x = written a) : Same g (back x) := by
  cases get : g.bodies.val[i.val]? with
  | none =>
    have getAt : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.Algorithm) g.bodies.slice i =
        .ok (g.bodies.val[i.val]?,g.bodies.slice.set_opt i) := RustM3.update _ _
    simp [graph.Graph.edit,lift,alloc.vec.Vec.deref_mut,getAt,get] at edit
  | some b =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (edit.symm.trans (Lowering.edit get)))
    refine ⟨rfl,rfl,rfl,?_⟩
    obtain ⟨lt,atA⟩ := List.getElem?_eq_some_iff.mp get
    simp only [Lowering.put,RustM3.write_val,List.map_set]
    rw [same,← atA]
    have ok : i.val < (g.bodies.val.map written).length := by simpa using lt
    rw [← List.getElem_map written (h := ok),List.set_getElem_self]

abbrev Preserves (g : graph.Graph) {α : Type} [Output α] (r : Result α) :=
  Returns (fun p => Same g (Output.arena p)) r

theorem ignoreResult [Output β] {m : Result α} {k : α → Result β}
    (tail : ∀ a, Preserves g (k a)) : Preserves g (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨a,_,step⟩ := returned get
  exact tail a v step

theorem sequence [Output α] [Output β] {m : Result α} {k : α → Result β}
    (first : Preserves g m) (tail : ∀ a, Preserves (Output.arena a) (k a)) :
    Preserves g (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨a,call,step⟩ := returned get
  exact (first a call).trans (tail a v step)

theorem editing [Output β] {i} {k : graph.Algorithm × (graph.Algorithm → graph.Graph) → Result β}
    (tail : ∀ a back, (∀ x, written x = written a → Same g (back x)) → Preserves g (k (a,back))) :
    Preserves g (Aeneas.Std.bind (graph.Graph.edit g i) k) := by
  intro v get
  obtain ⟨⟨a,b⟩,call,step⟩ := returned get
  exact tail a b (Same.edit call) v step

theorem continuing [Output β] {i h} {k : graph.Algorithm × (graph.Algorithm → graph.Graph) → Result β}
    (prior : Same g h)
    (tail : ∀ a back, (∀ x, written x = written a → Same g (back x)) → Preserves g (k (a,back))) :
    Preserves g (Aeneas.Std.bind (graph.Graph.edit h i) k) := by
  intro v get
  obtain ⟨⟨a,b⟩,call,step⟩ := returned get
  exact tail a b (fun x eq => prior.trans (Same.edit call x eq)) v step

theorem finish [Output α] (a : α) (same : Same g (Output.arena a)) :
    Preserves g (.ok a) := by
  intro b get
  cases Result.ok_injective get
  exact same

scoped macro "selection_step" : tactic => `(tactic|
  first
  | (apply SelectionFrame.finish; exact ⟨rfl,rfl,rfl,rfl⟩)
  | (apply SelectionFrame.finish; apply_assumption; rfl)
  | (apply SelectionFrame.editing; intro; intro; intro)
  | (apply SelectionFrame.continuing; (apply_assumption; rfl); intro; intro; intro)
  | (apply SelectionFrame.sequence; rotate_left; port_arg)
  | (apply SelectionFrame.ignoreResult; port_arg)
  | split
  | simp only [Pass.uncurryPair,Function.uncurry])

theorem patternVector (g : graph.Graph) (xs : alloc.vec.Vec graph.Pattern) :
    Preserves g (graph.Graph.signature g xs) := by
  unfold graph.Graph.signature
  repeat' selection_step

theorem stable [Output α] {call : Result α} (run : Preserves g call) :
    Pass.Preserves g call := fun v h => (run v h).stable

end RustM4.Access.Placement.SelectionFrame
