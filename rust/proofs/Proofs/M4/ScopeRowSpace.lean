import Proofs.M4.ScopeRowBill
import Proofs.M4.WiringConnected
import Proofs.M4.SourceStops

/-! No caller-supplied numerical allowance. The meter bounds the
combined length of all stored rows. Each family of uses consumes
at most that many slots. Members are counted once by distribution,
and a separate body is available for each arm. -/

namespace RustM4.Ownership.RowStorage

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {xs : List graph.Algorithm}

structure Separate (g : graph.Graph) : Prop where
  rows : (g.bodies.val.flatMap (owned g)).Nodup
  assignments : (g.bodies.val.flatMap (spliced g)).Nodup
  arms : (g.bodies.val.flatMap branches).Nodup

private theorem truncate (g : graph.Graph) (ids : List Nat) :
    total (lengthAt g) (ids.filter fun i => decide (i < g.rows.val.length)) =
      total (lengthAt g) ids := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    by_cases small : i < g.rows.val.length
    · simp [total] at ih
      simp [total,small,ih]
    have zero : lengthAt g i = 0 := by
      simp [lengthAt,List.getElem?_eq_none (Nat.le_of_not_gt small)]
    simp [total] at ih
    simp [total,small,ih,zero]

theorem paid (g : graph.Graph) {ids : List Nat} (h : ids.Nodup) :
    total (lengthAt g) ids ≤ (g.rows.val.map fun v => v.val.length).sum := by
  have fit : (ids.filter fun i => decide (i < g.rows.val.length)).Subperm
      (List.range g.rows.val.length) := by
    apply (h.filter _).subperm
    intro i mem
    exact List.mem_range.mpr (of_decide_eq_true (List.mem_filter.mp mem).2)
  rw [←truncate g ids]
  apply (subcost fit (lengthAt g)).trans
  apply Nat.le_of_eq
  congr 1
  apply List.ext_getElem
  · simp
  intro j hj _
  have low : j < g.rows.val.length := by simpa using hj
  simp [lengthAt,List.getElem?_eq_getElem low]

theorem Separate.bound {policy} (h : Separate g)
    (clear : Configured.Absent.initialFailure g policy = none)
    (valid : Configured.Absent.Wiring.Sound g) (placed : Distributed g) : StackSpace g := by
  have arm : (g.bodies.val.flatMap branches).Subperm (List.range g.bodies.val.length) := by
    apply h.arms.subperm
    intro i hit
    obtain ⟨a,mem,here⟩ := List.mem_flatMap.mp hit
    obtain ⟨b,seen,rfl⟩ := List.mem_map.mp here
    exact List.mem_range.mpr ((valid.bodies a mem).arms b seen).1
  have links := arm.length_le
  rw [List.length_range] at links
  have left := paid g h.rows
  have right := paid g h.assignments
  have size := (Configured.Absent.clear_limits clear).2
  have := RustM3.Driver.platform
  simp only [Configured.Excess,Configured.bytes,HostRules.nodeUnits,HostRules.linkUnits] at size
  unfold StackSpace
  rw [bill,show total propertyCount g.bodies.val = g.members.val.length from placed]
  omega

end RustM4.Ownership.RowStorage
