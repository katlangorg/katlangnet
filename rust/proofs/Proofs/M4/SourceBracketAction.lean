import Proofs.M4.SourceBracketResult
import Proofs.M4.SourceOpenStart

/-! A list and a selection both take their finished items from the
bracket frame. The selector also takes its saved receiver. Neither
needs the old register. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery SourceFormJobs

theorem node_extension {a b : raw.Tree} {i : raw.Body} {j : Job}
    (shape : b = {a with nodes := b.nodes}) (nodes : a.nodes.val <+: b.nodes.val)
    (prior : Contains a i j) : Contains b i j := by
  apply prior.transport
  · intro k e get
    obtain ⟨_,eq⟩ := nodes
    refine ⟨e,by rwa [←eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose],?_⟩
    have same : uses b e.form = uses a e.form := by
      rw [shape]
      cases e.form with
      | Dot _ _ opts _ => cases opts <;> rfl
      | _ => rfl
    rw [same]
  intro k s get
  rw [shape]
  exact ⟨s,get,List.Subset.refl _,fun d h => ⟨h,by cases d <;> exact List.Subset.refl _⟩⟩

theorem brackets_action (lhs : Option raw.Node) (items : raw.Bundle) (start : layout.Index) :
    Preserves (.Expr (.Brackets lhs items start)) := by
  intro w p s xs q seen _ pop tail root step live
  have before : jobs p (.Expr (.Brackets lhs items start) :: xs) =
      (lhs.toList.map Job.row ++ rows p.tree items) ++ parked p xs := by
    simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.key,Registry.levels]
  unfold Roots at root
  rw [before] at root
  obtain ⟨stack,tables,shape,nodes,n,get,front,paths⟩ :=
    source_bracket_result (p := {p with stack := s}) (lhs := lhs)
      (items := items) (start := start) root.1 step live
  change q.tree = {p.tree with nodes := q.tree.nodes} at shape
  have savedEq := parked_before (q := q) seen pop tail (by rw [tables])
    (by rw [shape]) (by rw [shape]) (by rw [shape])
  apply returned_row (q := q) (xs := xs) (by rw [stack]; exact tail)
  · rw [savedEq]
    exact ⟨n,get,front⟩
  intro clean
  obtain ⟨covers,on,route⟩ := root.2 ((Journal.dispatch step).clean clean)
  refine ⟨on rfl,route,n,get,?_⟩
  rw [savedEq]
  intro i b hit nonempty
  have same : q.tree.bodies = p.tree.bodies := by rw [shape]
  obtain ⟨j,mem,path⟩ := covers i b (by rwa [←same]) nonempty
  rcases List.mem_append.mp mem with item | other
  · exact ⟨_,List.mem_cons_self,paths i j item path⟩
  exact ⟨j,List.mem_cons_of_mem _ other,node_extension shape nodes path⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
