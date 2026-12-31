import Proofs.M4.SourceFrontier
import Proofs.M4.SourceGroupPaths

/-! A group can consume one scope and the expression it contains.
The old node stays in storage but its outgoing edges are now counted
at the new handle. The other roots keep their records. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel SourceImage.Discovery SourceFormJobs

variable {a t : raw.Tree} {xs : List Job}

private theorem stable (frame : t = {a with nodes := t.nodes}) (f : raw.Form) :
    uses t f = uses a f := by
  rw [frame]
  cases f <;> rfl

theorem Frontier.group {i : raw.Body} {span : source.Span} {n : raw.Node}
    (prior : Frontier a (.body i :: xs)) (call : raw.Tree.group a i span = .ok (n,t)) :
    Frontier t (.row n :: xs) := by
  obtain ⟨s,e,get,frame,address,written,shape⟩ := source_group_paths call
  have fresh : a.nodes.val[n.val]? = none := by simp [address]
  have read : t.nodes.val[n.val]? = some e := by simp [written,address]
  refine expression ?_ fresh read ?_
  · rw [stable frame]
    rcases shape with asBlock | ⟨empty,closed,kind⟩
    · rwa [asBlock,uses,List.singleton_append]
    have body := prior.release (.scope get)
    change Frontier a ((source_rows a s ++ declared a s.declarations.val) ++ xs) at body
    simp only [source_rows,closed,List.nil_append,empty,declared,
      List.flatMap_nil,List.map_nil,List.append_nil] at body
    rcases kind with ⟨form,noRows⟩ | form | ⟨k,x,one,old,form,_⟩
    · rw [form,uses]
      rw [noRows] at body
      exact body
    · rw [form,uses]
      exact body
    rw [form]
    rw [one,List.singleton_append] at body
    exact body.release (.row old)
  intro p valid
  cases valid with
  | @row k x old =>
    rw [←stable frame]
    apply Original.row
    rwa [written,List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).choose]
  | scope old =>
    rw [frame]
    exact .scope old

end RustM4.SourceAdmission.SourceBranches.Expansion
