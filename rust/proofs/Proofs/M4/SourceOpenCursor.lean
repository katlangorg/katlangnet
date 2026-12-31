import Proofs.M4.SourceOpenTarget
import Proofs.M4.SourceFrontierOpen
import Proofs.M4.BlockOpen
import Proofs.M4.ExtentDestination

/-! The target loop advances in the written list. Rebuilding the
current dot path retires that root and installs the corrected one.
The old nodes remain readable. A clean reader loses no path. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM2 parser ParserRoom SourceImage.Discovery
open SourceFormJobs parser.declarations

variable {a : raw.Tree} {out : raw.Bundle} {j : Usize} {n i : raw.Node}
    {p q : Parser} {js : List Job}

theorem target_read (read : raw.Tree.item a out j = .ok (some n)) :
    (rows a out).drop j.val =
      .row n :: (rows a out).drop (core.num.Usize.saturating_add j 1#usize).val := by
  rw [(Extent.advance read rfl).2]
  simp only [raw.Tree.item,fetch,deref_val,bind_ok] at read
  cases h : a.bundles.val[out.val]? with
  | none => simp [h] at read
  | some items =>
    rw [h] at read
    cases item : items.val[j.val]? with
    | none => simp [item] at read
    | some x =>
      simp [item] at read
      subst x
      obtain ⟨low,eq⟩ := List.getElem?_eq_some_iff.mp item
      simp only [SourceFormJobs.rows,h,Option.map_some,Option.getD_some]
      have slot : j.val < (items.val.map Job.row).length := by simpa using low
      rw [List.drop_eq_getElem_cons slot,List.getElem_map,eq]

theorem targets_done (read : raw.Tree.item a out j = .ok none) :
    (rows a out).drop j.val = [] := by
  simp only [raw.Tree.item,fetch,deref_val,bind_ok] at read
  cases h : a.bundles.val[out.val]? with
  | none => simp [h] at read
  | some items =>
    rw [h] at read
    cases item : items.val[j.val]? with
    | some => simp [item] at read
    | none =>
      apply List.drop_eq_nil_of_le
      simpa [SourceFormJobs.rows,h] using List.getElem?_eq_none_iff.mp item

theorem normalized_target (prior : Frontier p.tree (.row n :: js))
    (call : opens.Parser.normalize_open p n = .ok (i,q)) :
    q.tree = {p.tree with nodes := q.tree.nodes} ∧ Frontier q.tree (.row i :: js) ∧
      (Journal.Clean (Journal.stamp q.input) → Covers p.tree (.row n :: js) →
        Covers q.tree (.row i :: js)) := by
  obtain ⟨shape,front⟩ := prior.normalize call
  refine ⟨shape,front,?_⟩
  have fixed := Blocks.Path.normalize_open p n (i,q) call
  have grow := (fixed.tree []).nodes
  intro clean cover b s get full
  obtain ⟨k,mem,path⟩ := cover b s (by rw [shape] at get;exact get) full
  have carry : Contains q.tree b k := by
    refine path.transport (fun z e hit => ⟨e,grow _ _ hit,?_⟩) ?_
    · rw [shape]
      cases e.form <;> exact List.Subset.refl _
    intro z u hit
    rw [shape]
    exact ⟨u,hit,List.Subset.refl _,fun _ h => ⟨h,by rfl⟩⟩
  rcases List.mem_cons.mp mem with rfl | other
  · exact ⟨_,List.mem_cons_self,(Contains.normalize call).2 clean carry⟩
  exact ⟨_,List.mem_cons_of_mem _ other,carry⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
