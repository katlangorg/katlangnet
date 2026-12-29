import Proofs.M4.BlockClaims

/-! Charge a property to its body, an assignment to its holder, and
a declared family to one of its arms. No count is inferred from how
many addresses survived lowering. -/

namespace RustM4.ParserRoom.Blocks

open Aeneas.Std katlang_kernel RustM3 parser

open Lowering

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {i j : Nat}
  {n : raw.Node} {out : raw.Bundle}

private theorem count_one (ds : List raw.Declaration) :
    ds.length = (ds.flatMap prop).length + (ds.flatMap Shells.cell).length +
      (ds.flatMap Registry.posted).length := by
  induction ds with
  | nil => rfl
  | cons h t ih =>
    cases h <;> simp only [List.flatMap_cons,List.length_append,prop,Shells.cell,
      Registry.posted,List.length_cons,List.length_nil] <;> omega

theorem count (a : raw.Tree) : Targets.declarations a =
    (properties a).length + (Shells.cells a).length + (Registry.published a).length := by
  unfold Targets.declarations properties Shells.cells Registry.published
  induction a.bodies.val with
  | nil => rfl
  | cons h t ih =>
    have part := count_one h.declarations.val
    simp only [List.flatMap_cons,List.length_append,props,Shells.held,Registry.filed] at ih ⊢
    omega

private theorem clear (ok : Shells.Links a) (mem : i ∈ claimed a) : Shells.Free a i := by
  rcases List.mem_append.mp mem with arm | single
  · obtain ⟨g,m,member⟩ := List.mem_flatMap.mp arm
    obtain ⟨c,seen,rfl⟩ := List.mem_map.mp member
    exact ok.arms g m c seen
  obtain ⟨s,m,item⟩ := List.mem_flatMap.mp single
  obtain ⟨d,h,atProp⟩ := List.mem_flatMap.mp item
  cases d with
  | Property =>
    cases List.mem_singleton.mp atProp
    exact ok.props _ m _ h _ _ _ _ rfl
  | Assignment | Clauses => cases atProp

theorem bounded (ok : Shells.Links a) (one : (claimed a).Nodup) :
    (claimed a).length + (Shells.cells a).length ≤ a.bodies.val.length := by
  have unique : (claimed a ++ Shells.cells a).Nodup := by
    refine List.nodup_append.mpr ⟨one,ok.unique,?_⟩
    intro i mem j cell eq
    exact (clear ok mem).2 (eq.symm ▸ cell)
  have each : (claimed a ++ Shells.cells a).Subperm (List.range a.bodies.val.length) := by
    apply unique.subperm
    intro x h
    apply List.mem_range.mpr
    rcases List.mem_append.mp h with ordinary | holder
    · exact (clear ok ordinary).1
    exact (ok.inside _ holder).2
  simpa using each.length_le

theorem charge {t ids} (ok : Registry.Contents t a ids) :
    (Registry.published a).length ≤ (Registry.allArms a).length := by
  apply Nat.le_trans _ (Registry.arm_pool ok).length_le
  have positive : ∀ i ∈ Registry.published a, 1 ≤ (Registry.bodies a i).length := by
    intro i mem
    obtain ⟨g,head,cs,hit,_,arms,_⟩ := ok.complete _ mem
    simp [Registry.bodies,hit,Registry.arms,arms]
  unfold Registry.assigned
  generalize Registry.published a = ds at positive ⊢
  induction ds with
  | nil => exact Nat.zero_le _
  | cons h t ih =>
    obtain ⟨pos,rest⟩ := List.forall_mem_cons.mp positive
    rw [List.length_cons,List.flatMap_cons,List.length_append,Nat.add_comm]
    exact Nat.add_le_add pos (ih rest)

theorem members {t ids} (links : Shells.Links a) (ok : Registry.Contents t a ids)
    (one : (claimed a).Nodup) : Targets.declarations a ≤ a.bodies.val.length := by
  have space := bounded links one
  rw [claimed,List.length_append] at space
  have arms := charge ok
  rw [count]
  omega

theorem budget {t cap profile} {d : raw.Document} {g : graph.Graph}
    (read : parser.parse t cap profile = .ok d) (fresh : graph.Graph.empty = .ok g)
    (one : (claimed d.tree).Nodup)
    (space : Nat.add (1 + TablesUsed d.tree)
      (Nat.add (13 * headCount d) (4 * d.tree.bodies.val.length)) ≤ Usize.max) :
    Budget 0#usize g t d := by
  by_cases le : t.val.length ≤ 2097152
  · have expand (u v : Nat) : Nat.add u v = u + v := rfl
    rw [expand,expand] at space
    have ok := Registry.records read
    have low := members (Shells.links read).1 ok one
    have cost := Targets.allocation read
    refine (Registry.requirements le read fresh).mpr ⟨by omega,Registry.distinct.mpr ?_⟩
    obtain ⟨_,perm,part⟩ := Registry.arm_pool ok
    exact perm.nodup_iff.mp (part.nodup (List.nodup_append.mp one).1)
  obtain ⟨_,_,again,init,ok,_⟩ := oversized t cap profile (by omega)
  cases Result.ok_injective (again.symm.trans read)
  cases Result.ok_injective (init.symm.trans fresh)
  exact ok

end RustM4.ParserRoom.Blocks
