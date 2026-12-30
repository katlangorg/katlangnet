import Proofs.M4.BlockBudget

/-! A property destination, a holder and each arm need their own
body address. The order of publication can differ from allocation.
Count addresses in declaration order, including recovery records. -/

namespace RustM4.ParserRoom.Bundles

open Aeneas.Std katlang_kernel RustM3 parser

def destinations (a : raw.Tree) (d : raw.Declaration) : List Nat :=
  (Registry.posted d).flatMap (Registry.bodies a) ++ Blocks.prop d ++ Shells.cell d

def addresses (a : raw.Tree) (s : raw.Scope) : List Nat :=
  s.declarations.val.flatMap (destinations a)

variable {a : raw.Tree} {i : Nat}

private theorem sums (a : raw.Tree) (i : Nat) (ds : List raw.Declaration) :
    (ds.flatMap (destinations a)).count i =
      ((ds.flatMap Registry.posted).flatMap (Registry.bodies a)).count i +
      (ds.flatMap Blocks.prop).count i + (ds.flatMap Shells.cell).count i := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.flatMap_cons,List.count_append,ih]
    simp only [destinations,List.flatMap_cons,List.flatMap_append,List.count_append]
    omega

private theorem distribution (a : raw.Tree) (i : Nat) (ss : List raw.Scope) :
    (ss.flatMap (addresses a)).count i =
      ((ss.flatMap Registry.filed).flatMap (Registry.bodies a)).count i +
      (ss.flatMap Blocks.props).count i + (ss.flatMap Shells.held).count i := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    rw [List.flatMap_cons,List.count_append,ih,addresses,sums]
    simp only [Registry.filed,Blocks.props,Shells.held,List.flatMap_cons,
      List.flatMap_append,List.count_append]
    omega

private theorem outside (ok : Shells.Links a)
    (mem : i ∈ Registry.assigned a ++ Blocks.properties a) : Shells.Free a i := by
  rcases List.mem_append.mp mem with arm|single
  · obtain ⟨k,_,listed⟩ := List.mem_flatMap.mp arm
    obtain ⟨g,found,inside⟩ := List.mem_flatMap.mp listed
    obtain ⟨c,seen,rfl⟩ := List.mem_map.mp inside
    have get : a.groups.val[k]? = some g := by simpa using found
    exact ok.arms g (List.mem_of_getElem? get) c seen
  obtain ⟨s,m,item⟩ := List.mem_flatMap.mp single
  obtain ⟨d,h,atProp⟩ := List.mem_flatMap.mp item
  cases d with
  | Property =>
    cases List.mem_singleton.mp atProp
    exact ok.props _ m _ h _ _ _ _ rfl
  | Assignment | Clauses => cases atProp

theorem consumed {t cap profile} {d : raw.Document} (read : parser.parse t cap profile = .ok d) (i : Nat) :
    (d.tree.bodies.val.flatMap (addresses d.tree)).count i ≤
      if i < d.tree.bodies.val.length then 1 else 0 := by
  let a := d.tree
  let ordinary := Registry.assigned a ++ Blocks.properties a
  let all := ordinary ++ Shells.cells a
  have ok := (Shells.links read).1
  have first : ordinary.Nodup := by
    obtain ⟨xs,perm,part⟩ := Registry.arm_pool (Registry.records read)
    exact (perm.append_right _).nodup_iff.mp
      ((part.append_right _).nodup (Blocks.owned read))
  have one : all.Nodup := by
    refine List.nodup_append.mpr ⟨first,ok.unique,?_⟩
    intro x left y right eq
    exact (outside ok left).2 (eq.symm ▸ right)
  have eq : (a.bodies.val.flatMap (addresses a)).count i = all.count i := by
    rw [distribution]
    simp only [all,ordinary,List.count_append]
    rfl
  rw [eq]
  split
  · exact List.nodup_iff_count_le_one.mp one i
  rename_i absent
  suffices i ∉ all by simp [List.count_eq_zero_of_not_mem this]
  intro mem
  apply absent
  rcases List.mem_append.mp mem with left|right
  · exact (outside ok left).1
  exact (ok.inside _ right).2

end RustM4.ParserRoom.Bundles
