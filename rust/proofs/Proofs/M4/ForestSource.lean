import Proofs.M4.ScopeForestRoots
import Proofs.M4.PatternClaimLists

/-! Inspect the child addresses in table order. Registration of
the source document preserves their order, shifting each address
past the initial empty list. -/

namespace RustM4.Configured.Absent.Forest

open Aeneas.Std katlang_kernel RustM2 Lowering
open Ownership.HeadLists
open ParserRoom.PatternSlots.Claims (shifted inner descendants)

variable {r : lower.Region} {g h : graph.Graph} {t : Slice U16} {d : raw.Document}

def edges (g : graph.Graph) := g.patterns.val.flatMap fun ps => children ps.val

theorem all_edges (g : graph.Graph) : nested g (slotsOf g) = edges g := by
  unfold nested edges
  rw [List.flatMap_def,List.flatMap_def]
  congr 1
  apply List.ext_getElem
  · simp [slotsOf]
  intro j hj _
  have low : j < g.patterns.val.length := by simpa [slotsOf] using hj
  simp [slotsOf,row,List.getElem?_eq_getElem low]

private theorem at_item {words entry p q}
    (base : r.patterns.val = 1) (order : Heads.Corresponds r t d words entry p q) :
    (Patterns.child q).map (·.val) = (inner p).map (fun i => 1 + i.val) := by
  cases p <;> simp only [Heads.Corresponds] at order
  case Bind => obtain ⟨_,_,rfl⟩ := order; rfl
  case Hole => obtain ⟨_,_,rfl⟩ := order; rfl
  case Text => obtain ⟨_,_,rfl⟩ := order; rfl
  case Number => obtain ⟨_,_,_,_,_,rfl⟩ := order; rfl
  case Boolean => subst q; rfl
  case Sequence i _ | List i _ =>
    obtain ⟨j,eq,rfl⟩ := order
    change some j.val = some (1 + i.val)
    rw [eq,base]

private theorem at_row {words id pos xs ys} (base : r.patterns.val = 1)
    (placed : Heads.Placed r t d words id pos xs ys) : children ys = shifted xs := by
  induction placed with
  | nil => rfl
  | cons _ first _ ih =>
    unfold children shifted at ih ⊢
    rw [List.filterMap_cons,List.filterMap_cons,at_item base first,ih]

theorem initial_edges (empty : graph.Graph.empty = .ok g) (old : Existing g h)
    (rows : Rebased (baseOf 0#usize g) t d h) (sizes : Sizes g h d.tree) :
    edges h = descendants d.tree := by
  have off := ParserRoom.offsets empty
  unfold edges descendants
  rw [List.flatMap_def,List.flatMap_def]
  suffices (h.patterns.val.map fun xs => children xs.val) =
      [] :: (d.tree.patterns.val.map fun xs => shifted xs.val) by rw [this]; simp
  apply List.ext_getElem
  · simp [sizes.patterns,off.patterns,Nat.add_comm]
  intro j hj _
  have low : j < h.patterns.val.length := by simpa using hj
  rw [sizes.patterns,off.patterns] at low
  cases j with
  | zero =>
    obtain ⟨_,init,_,_,_,_,_,_,table⟩ := Lowering.start
    cases Result.ok_injective (empty.symm.trans init)
    obtain ⟨v,hit,_⟩ := (SourceImage.Reserved.empty empty).signature
    have blank : v.val = [] := by
      have mem : v.val ∈ g.patterns.val.map (·.val) :=
        List.mem_map.mpr ⟨_,List.mem_of_getElem? hit,rfl⟩
      rwa [table,List.mem_singleton] at mem
    have found : h.patterns.val[0]? = some v := old.heads _ _ hit
    rw [List.getElem_map,(List.getElem?_eq_some_iff.mp found).choose_spec,blank]
    rfl
  | succ k =>
    have inside : k < d.tree.patterns.val.length := by omega
    obtain ⟨_,_,pos,stored,paired⟩ := rows.heads k _ (List.getElem?_eq_getElem inside)
    change _ = g.patterns.val.length + k at pos
    rw [pos,off.patterns,Nat.add_comm] at stored
    rw [List.getElem_map,(List.getElem?_eq_some_iff.mp stored).choose_spec,
      List.getElem_cons_succ,List.getElem_map]
    exact at_row (r := baseOf 0#usize g) off.patterns paired

end RustM4.Configured.Absent.Forest
