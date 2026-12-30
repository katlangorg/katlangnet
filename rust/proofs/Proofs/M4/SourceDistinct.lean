import Proofs.M4.SourceLabelParts

/-! No repeated identity. Construct the inventory on the actual
postorder and read it in first-encounter order. This case does not
assume that running the unused tracker would have succeeded. -/

namespace RustM4.SourceAdmission.Labels

open Aeneas.Std katlang_kernel Structural Completion ParentGraph Admit.Walk Written Written.Keys

variable {g : graph.Graph} {acc : Slice host.Access} {i : graph.Node} {r : Network}
    {s : admission.order.Order} {xs : List Part}

theorem included (active : Active g i r) (tour : Tour r [] [.Expr i] xs) : xs ⊆ r.nodes := by
  intro p mem
  have reached := (tour.exact p).mp mem
  clear mem
  induction reached with
  | here => exact active.start
  | next _ step ih =>
    obtain ⟨e,edge,rfl⟩ := List.mem_map.mp step
    exact active.closed _ ih _ edge

private theorem items (g : graph.Graph) (l : Written.Keys.Labels) (xs : List Part) :
    ∃ os, List.Forall₂ (Item g l) (xs.filterMap (Admit.Walk.written g)) os ∧
      os.map Occurrence.identity = stamps g xs := by
  induction xs with
  | nil => exact ⟨[],.nil,rfl⟩
  | cons p xs ih =>
    obtain ⟨os,data,keys⟩ := ih
    cases get : Admit.Walk.written g p with
    | none => exact ⟨os,by simpa [get] using data,by simpa [stamps,get] using keys⟩
    | some pair =>
      obtain ⟨id,key⟩ := pair
      obtain ⟨_,b,read,same,_⟩ := writtenBody get
      let o : Occurrence := ⟨id,key,l 3#usize id,l 1#usize b.opens,format l id b⟩
      have entry : Item g l (id,key) o := ⟨b,read,same,rfl⟩
      exact ⟨o::os,by simpa [get] using List.Forall₂.cons entry data,by simp [o,keys,stamps,get]⟩

theorem distinct (active : Active g i r) (sequence : Sequence g r (.Expr i) s)
    (flag : s.repeated = false) {c}
    (call : admission.declarations.conflict g acc s = .ok c) :
    FirstConflict g acc r (.Expr i) c := by
  obtain ⟨xs,tour,_,result⟩ := sequence.visit
  have same := sequence.same _ tour
  have inside : s.after.val ⊆ r.nodes :=
    fun _ h => included active tour (same.mem_iff.mpr h)
  obtain ⟨_,l,_,faith⟩ := completed active sequence.post inside acc
  obtain ⟨os,data,keys⟩ := items g l xs
  have transport (t j) : Addresses g xs t j ↔ Addresses g s.after.val t j := by
    simp only [Addresses,same.mem_iff]
  refine ⟨xs,os,tour,⟨l,fun t j k hj hk => faith t j k ((transport t j).mp hj)
    ((transport t k).mp hk),data⟩,?_⟩
  exact Result.ok_injective (call.symm.trans (no_repeat (os := os) flag
    (by rw [keys]; exact result.collision.mp flag)))

end RustM4.SourceAdmission.Labels
