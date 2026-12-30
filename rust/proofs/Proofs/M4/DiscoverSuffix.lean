import Proofs.M4.DiscoverLinks

/-! A fresh module is scanned immediately after appending it.
Use the addresses allocated after the importer's saved offsets.
Revisiting an earlier module through a cache hit needs no new scan. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel Ownership Configured.Absent

def Since (base : graph.Graph) : Job → Prop
  | .body i => base.bodies.val.length ≤ i.val
  | .row i | .rest i _ => base.nodes.val.length ≤ i.val

def suffix (base g : graph.Graph) :=
  ((Host.Storage.addresses g.bodies).drop base.bodies.val.length).filterMap (atBody g) ++
  ((Host.Storage.addresses g.nodes).drop base.nodes.val.length).filterMap (atNode g)

variable {base g : graph.Graph} {root : graph.Instance}

private theorem later {α : Type} (v : RustM2.Vec α) {i : Usize} {k : Nat}
    (mem : i ∈ Host.Storage.addresses v) (low : k ≤ i.val) :
    i ∈ (Host.Storage.addresses v).drop k := by
  have high := (Host.Storage.covered v i).mp mem
  have ok : i.val - k < ((Host.Storage.addresses v).drop k).length := by
    simp [Host.Storage.addresses]
    omega
  apply List.mem_iff_getElem?.mpr
  refine ⟨_,(List.getElem?_eq_getElem ok).trans (congrArg some ?_)⟩
  rw [List.getElem_drop]
  apply UScalar.eq_of_val_eq
  simp [Host.Storage.addresses,Nat.add_sub_of_le low]

private theorem included {r : Record} (mem : r ∈ table g) (new : Since base r.head) :
    r ∈ suffix base g := by
  rcases List.mem_append.mp mem with body|node
  · obtain ⟨b,seen,atB⟩ := List.mem_filterMap.mp body
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp atB
    exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨b,later _ seen new,atB⟩)
  obtain ⟨i,seen,atI⟩ := List.mem_filterMap.mp node
  have low : base.nodes.val.length ≤ i.val := by
    unfold atNode at atI
    obtain ⟨e,_,tail⟩ := Option.bind_eq_some_iff.mp atI
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj eq
    cases eq : e.term <;> rw [eq] at new <;> exact new
  exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨i,later _ seen low,atI⟩)

theorem local_count (links : Edges g) (inside : root.val < g.bodies.val.length)
    (one : Single g root) (new : ∀ j, Needed g root j → Since base j) :
    Covered g root ((g.bodies.val.length - base.bodies.val.length) +
      (g.nodes.val.length - base.nodes.val.length)) := by
  have part : (suffix base g).Sublist (table g) :=
    ((List.drop_sublist _ _).filterMap _).append ((List.drop_sublist _ _).filterMap _)
  obtain ⟨rs,rest,written,balance,slots⟩ :=
    covered_by links inside one part (fun _ mem live => included mem (new _ live))
  refine ⟨rs,rest,written,balance,slots.trans ?_⟩
  unfold suffix
  rw [List.length_append]
  apply (Nat.add_le_add (List.length_filterMap_le _ _) (List.length_filterMap_le _ _)).trans
  simp [Host.Storage.addresses]

end RustM4.SourceImage.Discovery
