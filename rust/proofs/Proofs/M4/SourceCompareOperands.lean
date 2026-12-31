import Proofs.M4.SourceFrontierOperand
import Proofs.M4.SourceCompareBodies

/-! A pending operand has no incoming edge in the live forest. In
particular, a spread around it cannot already be a live record.
This gives both directions of the operand equivalence used when
extending a comparison. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel SourceImage.Discovery SourceFormJobs parser

variable {a : raw.Tree} {xs : List Job} {n i : raw.Node}

theorem Frontier.spread_iff {e : raw.Expr} {marker}
    (read : a.nodes.val[n.val]? = some e) (form : e.form = .Spread i marker) :
    Frontier a (.row n :: xs) ↔ Frontier a (.row i :: xs) := by
  refine ⟨fun old => old.spread read form,?_⟩
  rintro ⟨rs,source,bal,once⟩
  let r : Record := ⟨.row n,[.row i],0⟩
  have new : Original a r := by
    have row : Original a ⟨.row n,uses a e.form,0⟩ := .row read
    rw [form] at row
    exact row
  have fresh : Job.row n ∉ rs.map Record.head := by
    intro h
    obtain ⟨p,mem,head⟩ := List.mem_map.mp h
    have incoming : Job.row i ∈ rs.flatMap Record.below := by
      refine List.mem_flatMap.mpr ⟨p,mem,?_⟩
      cases source p mem with
      | scope => cases head
      | row get =>
        cases head
        cases Option.some.inj (get.symm.trans read)
        rw [form]
        exact .head _
    have clean := List.Perm.nodup_iff bal |>.mp once
    rw [List.cons_append] at clean
    exact (List.nodup_cons.mp clean).1 (List.mem_append_right _ incoming)
  refine ⟨r :: rs,?_,?_,List.nodup_cons.mpr ⟨fresh,once⟩⟩
  · intro p h
    rcases List.mem_cons.mp h with rfl | old
    · exact new
    exact source p old
  unfold Balance at *
  rw [List.map_cons,List.flatMap_cons,List.cons_append]
  exact (bal.trans (List.perm_middle (a := Job.row i) (l₁ := xs)).symm).cons _

namespace ParserJobs

theorem compared_operands {first last lhs rhs : raw.Node} {c : Option raw.Chain}
    (prior : Frontier a (.row last :: (comparison a first c ++ xs)))
    (transparent : ∀ P : raw.Node → Prop, (∀ (k : raw.Node) e j marker,
      a.nodes.val[k.val]? = some e → e.form = .Spread j marker → (P k ↔ P j)) →
      (P lhs ↔ P first) ∧ (P rhs ↔ P last))
    (same : ∀ k, c = some k → lhs = first) :
    Frontier a (comparison a lhs c ++ .row rhs :: xs) := by
  have right := (transparent (fun n => Frontier a (.row n :: (comparison a first c ++ xs)))
    (fun _ _ _ _ get form => Frontier.spread_iff get form)).2.mpr prior
  have next := right.permute List.perm_middle.symm
  cases c with
  | some k => rw [same k rfl]; exact next
  | none =>
    exact (transparent (fun n => Frontier a (.row n :: .row rhs :: xs))
      (fun _ _ _ _ get form => Frontier.spread_iff get form)).1.mpr next

end ParserJobs
end RustM4.SourceAdmission.SourceBranches.Expansion
