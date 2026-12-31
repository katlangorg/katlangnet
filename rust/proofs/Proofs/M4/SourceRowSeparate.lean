import Proofs.M4.SourceRowBalance

/-! The two lists of plain body rows and arm bodies do not depend
on member destinations. For the remaining list only, inspect the
holder tag before applying the bound on references. -/

namespace RustM4.SourceAdmission.SourceBranches.LoadedRows

open Aeneas.Std katlang_kernel Configured.Absent Configured.Absent.Bill
open Ownership Ownership.RowStorage SourceImage.PropertyOwners

variable {g : graph.Graph} {k : Nat}

private theorem plain (paid : Paid g) :
    Bill.Safe {g with members := alloc.vec.Vec.new graph.Property} := by
  refine ⟨paid.blank,paid.physical,?_,paid.arms⟩
  intro i _
  simp only [members,stock,destinations,alloc.vec.Vec.new]
  split <;> simp

private theorem from_member (paid : Paid g) {m : graph.Member} (hit : k ∈ held g m) :
    ∃ p a, g.members.val[m.val]? = some p ∧ g.bodies.val[p.body.val]? = some a ∧
      k = a.output.val ∧ 0 < k ∧ Access.Placement.Holder g p.body.val := by
  unfold held at hit
  split at hit
  · cases hit
  rename_i p read
  split at hit
  · cases hit
  rename_i a body
  split at hit
  · rename_i prior
    obtain ⟨eq,pos⟩ := (plain paid).nonzero (x := a.output) hit
    refine ⟨p,a,read,body,eq,pos,?_⟩
    unfold beforeAssignment at prior
    split at prior
    · rename_i tag value
      exact ⟨tag,by simp [body,value]⟩
    contradiction
  cases hit

private theorem unique (paid : Paid g) {m n} (left : k ∈ held g m) (right : k ∈ held g n) :
    m = n := by
  obtain ⟨p,x,read,atX,first,pos,holder⟩ := from_member paid left
  obtain ⟨q,y,found,atY,second,_⟩ := from_member paid right
  have eq := located Bill.pair ((plain paid).once pos) atX atY
    (by simp [Bill.pair,first]) (by simp [Bill.pair,second])
  have bound := paid.references p.body.val ⟨x,atX,by omega⟩ holder
  have once : (destinations g).count p.body.val ≤ 1 := by
    unfold members stock at bound
    split at bound <;> omega
  have list : destinations g = g.members.val.flatMap (fun p => [p.body.val]) := by
    unfold destinations
    generalize g.members.val = xs
    induction xs with
    | nil => rfl
    | cons h t ih => simp [ih]
  rw [list] at once
  exact UScalar.eq_of_val_eq
    (located (fun t : graph.Property => [t.body.val]) once read found
      (List.mem_singleton_self _) (List.mem_singleton.mpr eq))

theorem Paid.separate (paid : Paid g) (listed : Listed g)
    (distinct : SourceImage.PropertyOwners.Distinct g) : RowStorage.Separate g := by
  refine ⟨(plain paid).owned_once,?_,?_⟩
  · have one := properties listed distinct
    change (g.bodies.val.flatMap fun a => a.properties.val.flatMap (held g)).Nodup
    rw [←List.flatMap_assoc]
    apply collected
    · intro i m _
      unfold held
      split
      · exact .nil
      split
      · exact .nil
      split
      · unfold used
        split <;> simp
      exact .nil
    intro i j m n read found k left right
    cases unique paid left right
    exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp read).choose one).mp
      (read.trans found.symm)
  apply List.nodup_iff_count_le_one.mpr
  intro i
  have bound := paid.arms i
  unfold Bill.arms stock at bound
  split at bound <;> omega

end RustM4.SourceAdmission.SourceBranches.LoadedRows
