import Proofs.M4.SourceClauseArrivalMass
import Proofs.M4.SourceClauseArrivalAccepted

/-! Charges for the full indexing stack. Replacing a reference by
a module root cannot add an assignment traversal. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel Ownership SourceEntering SourceImage
open SourceAdmission SourceAdmission.SourceBranches

variable {a g h source : graph.Graph} {p : Nat}

private theorem set_body {x y : graph.Algorithm} {bs : alloc.vec.Vec graph.Algorithm} {i : Nat}
    (get : g.bodies.val[i]? = some x) (eq : bs.val = g.bodies.val.set i y)
    (out : y.output = x.output) (tag : y.assignment = x.assignment)
    (same : bodyCost g x = bodyCost g y) : mass {g with bodies := bs} = mass g := by
  let v := {g with bodies := bs}
  have identical : fromHolder v = fromHolder g := by
    funext m
    unfold fromHolder
    simp only [v,rowWidth]
    cases g.members.val[m.val]? with
    | none => rfl
    | some z =>
      by_cases hit : i = z.body.val
      · simp only [eq,←hit,List.getElem?_set_self (List.getElem?_eq_some_iff.mp get).choose,
          get,beforeAssignment,tag,out]
        rfl
      simp only [eq,List.getElem?_set_ne hit]
  have equal : bodyCost v = bodyCost g := by
    funext b
    unfold bodyCost rowCount
    rw [identical]
    rfl
  change g.nodes.val.length + total (bodyCost v) bs.val = _
  rw [equal,eq]
  have bill := change_total (bodyCost g) get y
  unfold mass
  omega

private theorem splice_mass {i node holder} (free : LoadedRows.Unassigned g i)
    (edit : Replacement g h node holder i) : mass h ≤ mass g := by
  cases holder with
  | none =>
    obtain ⟨_,ns,_,rfl,set⟩ := edit
    change ns.val.length + total (bodyCost g) g.bodies.val ≤ mass g
    rw [set,List.length_set]
    exact le_rfl
  | some m =>
    obtain ⟨x,ms,old,rfl,set⟩ := edit
    let v := {g with members := ms}
    have smaller : ∀ j, fromHolder v j ≤ fromHolder g j := by
      intro j
      change fromHolder {g with members := ms} j ≤ _
      unfold fromHolder
      by_cases hit : m.val = j.val
      · obtain ⟨b,read,none⟩ := free
        simp [set,←hit,List.getElem?_set_self (List.getElem?_eq_some_iff.mp old).choose,
          read,beforeAssignment,none]
      simp [set,List.getElem?_set_ne hit,rowWidth]
    apply Nat.add_le_add_left
    apply List.sum_le_sum
    intro b _
    have width : total (fromHolder v) b.properties.val ≤ total (fromHolder g) b.properties.val :=
      List.sum_le_sum (fun j _ => smaller j)
    change bodyCost v b ≤ bodyCost g b
    unfold bodyCost rowCount
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (le_refl _) width) _) _) _

private theorem Trail.workload (trail : Trail source a g p) :
    mass g + p ≤ mass a + 3691067760 := by
  induction trail with
  | @start base item n x q first words get small =>
    have stable : mass (opened {base with names := n} item x) = mass base :=
      set_body (g := base) (y := {x with pending := false}) get (RustM3.write_val _ _ _) rfl rfl rfl
    rw [stable]
    have := first.price
    have := first.nodes
    unfold mass
    omega
  | spend _ _ ih => omega
  | words _ _ ih => exact ih
  | @mark base _ _ i unit _ edit ih =>
    obtain ⟨x,bs,get,rfl,set⟩ := edit
    cases unit <;> rw [set_body get set rfl rfl rfl] <;> exact ih
  | splice _ _ free edit ih =>
    have := splice_mass free edit
    omega
  | append earlier access stored read clean index fit call stay left ih =>
    have next := earlier.append access stored read clean index fit call stay left
    have := append_mass read clean access stored next.distinct earlier.distributed next.distributed
      index fit call stay
    omega

theorem Trail.space {s : scope.Scopes} (trail : Trail source a g p)
    (nodes : HostRules.nodeUnits a ≤ 33554432)
    (old : total (bodyCost a) a.bodies.val ≤ 301989888)
    (levels : s.levels.val.length ≤ a.bodies.val.length) :
    1 + g.nodes.val.length + vacancy (feeAt g (bodyCost g)) (grown g s) ≤ Usize.max := by
  have longer := (prior% SourceEnteringRested Configured.SourceEntering.Extends.size) trail.keeps
  have len : (grown g s).length = g.bodies.val.length := by
    rw [grown,List.length_append,List.length_replicate]
    omega
  have fee := vacancy_bodies (g := g) (bodyCost g) len
  have bound := trail.workload
  unfold mass at bound
  unfold HostRules.nodeUnits at nodes
  have := RustM3.Driver.platform
  omega

end RustM4.Configured.SourceClauseArrival
