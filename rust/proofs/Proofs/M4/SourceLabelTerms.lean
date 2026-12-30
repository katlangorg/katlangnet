import Proofs.M4.SourceLabels

/-! A written expression uses earlier labels for operands and row lists.
A block uses the stored wiring of its body without reading a label for
that body. In particular a pending target contributes no missing key. -/

namespace RustM4.SourceAdmission.Labels

open Aeneas.Std katlang_kernel Structural Completion Written.Keys

variable {g : graph.Graph} {xs : List Part} {l m : Written.Keys.Labels}

theorem concat_eq {α β} {ys : List α} {f h : α → List β}
    (same : ∀ i ∈ ys, f i = h i) : ys.flatMap f = ys.flatMap h := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.flatMap_cons,List.flatMap_cons,same y List.mem_cons_self,
      ih (fun i hi => same i (List.mem_cons_of_mem _ hi))]

theorem term_eq {x : graph.Term} {paths} (edges : Ownership.children g x = some paths)
    (under : ∀ e ∈ termEdges x paths, available g e.part → e.part ∈ xs)
    (same : Agree (Addresses g xs) l m) : term g l x = term g m x := by
  have node (n) (hit : rowEdge n ∈ termEdges x paths) : l 0#usize n = m 0#usize n :=
    same _ _ (.inl ⟨rfl,under _ hit rfl⟩)
  have rows (r b) (hit : bare (.Rows r b) ∈ termEdges x paths) : l 1#usize r = m 1#usize r :=
    same _ _ (.inr (.inl ⟨rfl,b,under _ hit rfl⟩))
  cases x with
  | Number | Text | Boolean | Empty | Read | Parameter | Hole | Block => rfl
  | Capture r => simp only [term,rows r false (by simp [termEdges])]
  | List r => simp only [term,rows r true (by simp [termEdges])]
  | Call n r => simp only [term,node n (by simp [termEdges]),rows r false (by simp [termEdges])]
  | Select n r => simp only [term,node n (by simp [termEdges]),rows r true (by simp [termEdges])]
  | Dot n _ _ args k =>
    have left := node n (by simp [termEdges])
    have right := node k (by simp [termEdges])
    cases args with
    | none => simp [term,left,right]
    | some r =>
      have group := rows r false (by simp [termEdges])
      simp [term,left,right,group]
  | Spread n _ | Grace n _ _ | Unary _ n =>
    simp [Ownership.children] at edges
    subst paths
    simp only [term,node n (by simp [termEdges,Ownership.tagged])]
  | Binary _ n k =>
    simp [Ownership.children] at edges
    subst paths
    simp only [term,node n (by simp [termEdges,Ownership.tagged]),
      node k (by simp [termEdges,Ownership.tagged])]
  | Comparison n k =>
    simp only [Ownership.children] at edges
    obtain ⟨links,get,rfl⟩ := Option.map_eq_some_iff.mp edges
    have head := node n (by simp [termEdges,Ownership.tagged])
    have rest : links.val.flatMap (step l) = links.val.flatMap (step m) := by
      apply concat_eq
      intro q mem
      have child := node q.operand (List.mem_map.mpr ⟨Ownership.tagged .Operand q.operand,
        List.mem_cons_of_mem _ (List.mem_map_of_mem mem),rfl⟩)
      simp [step,child]
    simp [term,get,head,rest]

end RustM4.SourceAdmission.Labels
