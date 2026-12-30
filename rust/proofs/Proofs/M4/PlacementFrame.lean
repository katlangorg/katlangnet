import Proofs.M4.Edits
import Proofs.M4.RootReturns

/-! The two algorithm fields that govern physical parents. Publication
can update outputs, signatures, kinds and declaration identities while
preserving both these fields and every member record. -/

namespace RustM4.Access.Placement

open Aeneas.Std katlang_kernel Root

def mark (b : graph.Algorithm) := (b.assignment,b.module)

structure Fixed (g h : graph.Graph) : Prop where
  members : h.members = g.members
  bodies : h.bodies.val.map mark = g.bodies.val.map mark

variable {g h k : graph.Graph}

theorem Fixed.refl (g : graph.Graph) : Fixed g g := ⟨rfl,rfl⟩

theorem Fixed.trans (a : Fixed g h) (b : Fixed h k) : Fixed g k :=
  ⟨b.members.trans a.members,b.bodies.trans a.bodies⟩

theorem Fixed.length (f : Fixed g h) : h.bodies.val.length = g.bodies.val.length := by
  simpa only [List.length_map] using congrArg List.length f.bodies

/-- Normalize only fields the passes edit in place. In particular a
fresh identity is distinct from the original written identity. -/
def retained (b : graph.Algorithm) : graph.Algorithm :=
  {b with
    identity := 0#usize
    kind := .Inferred
    parameters := 0#usize
    opens := 0#usize
    output := 0#usize}

structure Stable (g h : graph.Graph) : Prop where
  members : h.members = g.members
  names : h.names = g.names
  levels : h.levels = g.levels
  fields : h.bodies.val.map retained = g.bodies.val.map retained

theorem Stable.refl (g : graph.Graph) : Stable g g := ⟨rfl,rfl,rfl,rfl⟩

theorem Stable.trans (a : Stable g h) (b : Stable h k) : Stable g k :=
  ⟨b.members.trans a.members,b.names.trans a.names,b.levels.trans a.levels,b.fields.trans a.fields⟩

theorem Stable.fixed (s : Stable g h) : Fixed g h := by
  refine ⟨s.members,?_⟩
  have eq := congrArg (List.map mark) s.fields
  simp only [List.map_map] at eq
  exact eq

private theorem update {α : Type} (f : graph.Algorithm → α) {i a back} (edit : graph.Graph.edit g i = .ok (a,back))
    (x : graph.Algorithm) (same : f x = f a) :
    (back x).members = g.members ∧ (back x).names = g.names ∧ (back x).levels = g.levels ∧
      (back x).bodies.val.map f = g.bodies.val.map f := by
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
    have ok : i.val < (g.bodies.val.map f).length := by simpa using lt
    rw [← List.getElem_map f (h := ok),List.set_getElem_self]

theorem Fixed.edit {i a back} (edit : graph.Graph.edit g i = .ok (a,back))
    (x : graph.Algorithm) (same : mark x = mark a) : Fixed g (back x) := by
  obtain ⟨members,_,_,bodies⟩ := update mark edit x same
  exact ⟨members,bodies⟩

theorem Stable.edit {i a back} (edit : graph.Graph.edit g i = .ok (a,back))
    (x : graph.Algorithm) (same : retained x = retained a) : Stable g (back x) := by
  obtain ⟨members,names,levels,fields⟩ := update retained edit x same
  exact ⟨members,names,levels,fields⟩

/-- Identification changes only the declaration identity within a
body. In particular it cannot turn a pending clause into an alias. -/
def unstamped (b : graph.Algorithm) : graph.Algorithm := {b with identity := 0#usize}

structure Stamped (g h : graph.Graph) : Prop where
  members : h.members = g.members
  names : h.names = g.names
  levels : h.levels = g.levels
  fields : h.bodies.val.map unstamped = g.bodies.val.map unstamped

theorem Stamped.refl (g) : Stamped g g := ⟨rfl,rfl,rfl,rfl⟩

theorem Stamped.trans (a : Stamped g h) (b : Stamped h k) : Stamped g k :=
  ⟨b.members.trans a.members,b.names.trans a.names,b.levels.trans a.levels,b.fields.trans a.fields⟩

theorem Stamped.edit {i a back} (edit : graph.Graph.edit g i = .ok (a,back))
    (x : graph.Algorithm) (same : unstamped x = unstamped a) : Stamped g (back x) := by
  obtain ⟨members,names,levels,fields⟩ := update unstamped edit x same
  exact ⟨members,names,levels,fields⟩

theorem Stamped.stable (s : Stamped g h) : Stable g h := by
  refine ⟨s.members,s.names,s.levels,?_⟩
  have eq := congrArg (List.map retained) s.fields
  simp only [List.map_map] at eq
  exact eq

end RustM4.Access.Placement
