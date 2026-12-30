import Proofs.M4.BillDistinct

/-! A charged assignment has a nonempty output. It determines
both its target body and a unique member position. Together with
the unshared property lists this also separates the spliced rows. -/

namespace RustM4.Configured.Absent.Bill

open Aeneas.Std katlang_kernel Ownership RowStorage SourceImage.PropertyOwners

variable {g : graph.Graph} {k : Nat}

theorem Safe.once (safe : Safe g) (pos : 0 < k) :
    (g.bodies.val.flatMap pair).count k ≤ 1 := by
  have bound := safe.physical k pos
  unfold rows stock at bound
  split at bound <;> omega

theorem Safe.nonzero (safe : Safe g) {x : graph.Rows} (mem : k ∈ used g x) :
    k = x.val ∧ 0 < k := by
  unfold used at mem
  split at mem
  · cases mem
  rename_i nonempty
  have eq := List.mem_singleton.mp mem
  refine ⟨eq,?_⟩
  by_contra absent
  have zero : x.val = 0 := by omega
  apply nonempty
  have := safe.blank
  simp only [Blank] at this
  simp [rowWidth,zero,this]

private theorem raw_count (g : graph.Graph) (xs : List graph.Algorithm) (k : Nat) :
    (xs.flatMap (owned g)).count k ≤ (xs.flatMap pair).count k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.count_append,List.flatMap_cons,List.count_append]
    apply Nat.add_le_add _ ih
    change ((used g a.opens ++ used g a.output).count k) ≤
      (([a.opens.val] ++ [a.output.val]).count k)
    rw [List.count_append,List.count_append]
    unfold used
    split_ifs <;> simp

theorem Safe.owned_once (safe : Safe g) : (g.bodies.val.flatMap (owned g)).Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  intro i
  by_cases present : i ∈ g.bodies.val.flatMap (owned g)
  · obtain ⟨a,_,use⟩ := List.mem_flatMap.mp present
    apply (raw_count _ _ _).trans
    apply safe.once
    rcases List.mem_append.mp use with h|h <;> exact (safe.nonzero h).2
  exact (List.count_eq_zero_of_not_mem present).le.trans (Nat.zero_le _)

private theorem held_read (safe : Safe g) {m : graph.Member} (hit : k ∈ held g m) :
    ∃ p a, g.members.val[m.val]? = some p ∧ g.bodies.val[p.body.val]? = some a ∧
      k = a.output.val ∧ 0 < k := by
  unfold held at hit
  split at hit
  · cases hit
  rename_i p read
  split at hit
  · cases hit
  rename_i a body
  split at hit
  · exact ⟨p,a,read,body,safe.nonzero hit⟩
  cases hit

private theorem target_list (ps : List graph.Property) :
    ps.map (·.body.val) = ps.flatMap (fun p => [p.body.val]) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [ih]

theorem Safe.same (safe : Safe g) {m n} (left : k ∈ held g m) (right : k ∈ held g n) :
    m = n := by
  obtain ⟨p,x,read,atX,first,pos⟩ := held_read safe left
  obtain ⟨q,y,found,atY,second,_⟩ := held_read safe right
  have eq := located pair (safe.once pos) atX atY
    (by simp [pair,first]) (by simp [pair,second])
  have bound := safe.references p.body.val ⟨x,atX,by omega⟩
  have once : (destinations g).count p.body.val ≤ 1 := by
    unfold members stock at bound
    split at bound <;> omega
  rw [destinations,target_list] at once
  exact UScalar.eq_of_val_eq
    (located (fun t : graph.Property => [t.body.val]) once read found
      (List.mem_singleton_self _) (List.mem_singleton.mpr eq))

theorem Safe.separate (safe : Safe g) (listed : Listed g) (distinct : SourceImage.PropertyOwners.Distinct g) :
    RowStorage.Separate g := by
  refine ⟨safe.owned_once,?_,?_⟩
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
    cases safe.same left right
    exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp read).choose one).mp
      (read.trans found.symm)
  apply List.nodup_iff_count_le_one.mpr
  intro i
  have bound := safe.arms i
  unfold Bill.arms stock at bound
  split at bound <;> omega

end RustM4.Configured.Absent.Bill
