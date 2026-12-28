import Proofs.M4.PortBounds
import Proofs.Frames

namespace RustM4.Access.Root

open Aeneas.Std katlang_kernel RustM2

variable {i : graph.Instance} {x : Flow} {k : Slot} {p : Port}

/-- Appending a slot does not change any earlier reader. -/
theorem grow (i : graph.Instance) (x : Flow) (filter : exposure.Filter) :
    Preserves i x (exposure.Flow.slot x filter) := by
  rintro ⟨j,y⟩ h
  refine ⟨?_,recorded_slot h⟩
  unfold exposure.Flow.slot at h
  obtain ⟨v,push,eq⟩ := returned h
  cases Result.ok_injective eq
  have added := appended push
  change Intact i x {x with sets := v}
  refine ⟨by simp [added],rfl,?_⟩
  rintro n ⟨q,get,keep⟩
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  exact ⟨q,by simp [added,List.getElem?_append_left lt,get],keep⟩

private theorem update (read : x.sets.val[k.val]? = some p)
    (q : Port) (filter : q.filter = p.filter) (back : ∀ a ∈ p.readers.val, a ∈ q.readers.val) :
    Intact i x {x with sets := RustM3.write x.sets k q} := by
  refine ⟨by simp [RustM3.write_val],rfl,?_⟩
  rintro j ⟨b,get,tag,inside⟩
  by_cases eq : j = k
  · subst j
    cases Option.some.inj (get.symm.trans read)
    have lt := (List.getElem?_eq_some_iff.mp read).choose
    exact ⟨q,by simp [RustM3.write_val,lt],filter.trans tag,back i inside⟩
  · have ne : k.val ≠ j.val := fun h => eq (UScalar.eq_of_val_eq h.symm)
    exact ⟨b,by simp [RustM3.write_val,ne,get],tag,inside⟩

theorem connected (i : graph.Instance) (x : Flow) (k reader : Slot) {y : Flow}
    (h : exposure.Flow.edge x k reader = .ok y) :
    Intact i x y ∧
    ∀ g, Ports.Safe g x → Ports.Inside x reader → Ports.Progress g x y := by
  have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Port)
      x.sets.slice k = .ok (x.sets.val[k.val]?,x.sets.slice.set_opt k) := RustM3.update _ _
  cases get : x.sets.val[k.val]? with
  | none =>
    simp [exposure.Flow.edge,lift,alloc.vec.Vec.deref_mut,edit,get] at h
    subst y
    rw [RustM3.Slots.untouched]
    exact ⟨Intact.self i x,fun _ s _ => Ports.same s rfl rfl rfl⟩
  | some p =>
    obtain ⟨r,added,rfl⟩ := edge get h
    constructor
    · apply update get {p with readers := r} rfl
      intro a inside
      rw [added]
      exact List.mem_append_left _ inside
    intro g safe valid
    apply Ports.update safe get (q := {p with readers := r}) rfl
    intro a hit
    change a ∈ r.val at hit
    rw [added,List.mem_append,List.mem_singleton] at hit
    rcases hit with h|rfl
    · exact safe.readers k p get a h
    · exact valid

theorem connect (i : graph.Instance) (x : Flow) (k reader : Slot) :
    Preserves i x (exposure.Flow.edge x k reader) :=
  fun _ h => ⟨(connected i x k reader h).1,recorded_edge h⟩

def Steady (i : graph.Instance) (x y : Flow) : Prop :=
  Intact i x y ∧ ∀ g, Ports.Safe g x → Ports.Progress g x y

theorem Steady.trans {x y z : Flow} (a : Steady i x y) (b : Steady i y z) : Steady i x z :=
  ⟨a.1.trans b.1,fun g s => (a.2 g s).thenDo (b.2 g (a.2 g s).safe)⟩

scoped macro "steady_fields" : tactic => `(tactic|
  exact ⟨⟨le_rfl,rfl,fun _ e => e⟩,fun _ s => Ports.same s rfl rfl rfl⟩)

theorem included (i : graph.Instance) (x : Flow) (k : Slot) (n : exposure.Need) {y : Flow}
    (h : exposure.settle.Flow.include x k n = .ok y) : Steady i x y := by
  unfold exposure.settle.Flow.include at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨b,_,h⟩ := returned h
  cases b with
  | false => cases Result.ok_injective h; steady_fields
  | true =>
    obtain ⟨⟨_,v⟩,key,h⟩ := returned h
    have same : Steady i x v := by
      unfold exposure.settle.Flow.key at key
      obtain ⟨o,_,key⟩ := returned key
      cases o with
      | none =>
        obtain ⟨_,_,key⟩ := returned key
        obtain ⟨⟨_,_⟩,_,key⟩ := returned key
        cases Result.ok_injective key
        steady_fields
      | some => cases Result.ok_injective key; steady_fields
    apply same.trans
    obtain ⟨⟨fresh,_⟩,_,h⟩ := returned h
    cases fresh with
    | false => cases Result.ok_injective h; steady_fields
    | true =>
      obtain ⟨⟨paid,_⟩,_,h⟩ := returned h
      cases paid with
      | false => cases Result.ok_injective h; steady_fields
      | true =>
        have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Port)
            v.sets.slice k = .ok (v.sets.val[k.val]?,v.sets.slice.set_opt k) := RustM3.update _ _
        cases get : v.sets.val[k.val]? with
        | none =>
          simp [lift,alloc.vec.Vec.deref_mut,edit,get] at h
          obtain ⟨_,_,h⟩ := returned h
          cases Result.ok_injective h
          rw [RustM3.Slots.untouched]
          steady_fields
        | some p =>
          simp [lift,alloc.vec.Vec.deref_mut,edit,get] at h
          obtain ⟨vs,_,h⟩ := returned h
          obtain ⟨_,_,h⟩ := returned h
          cases Result.ok_injective h
          refine ⟨update get {p with needs := vs} rfl (fun _ e => e),?_⟩
          intro g s
          have step := Ports.update s get (q := {p with needs := vs}) rfl (s.readers k p get)
          exact step.thenDo (Ports.same step.safe rfl rfl rfl)

theorem includeNeed (i : graph.Instance) (x : Flow) (k : Slot) (n : exposure.Need) :
    Preserves i x (exposure.settle.Flow.include x k n) :=
  fun _ h => ⟨(included i x k n h).1,recorded_include h⟩

end RustM4.Access.Root
