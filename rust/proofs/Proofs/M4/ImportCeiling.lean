import Proofs.M4.ImportPrice
import Proofs.M4.ResourceStart
import Proofs.M4.InitialImage

/-! Initial credit after the root and before resource registration.
The aggregate already includes the submitted source. Do not count
its length a second time when reserving future graph slots. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.source

def ceiling (table : Inputs) := min table.limits.aggregate.val 8388608

def requests (table : Inputs) := min table.limits.count.val 256

def allowance (price : Nat) (table : Inputs) (t : Slice U16) :=
  price * (ceiling table - t.val.length) + 296 * requests table

def Fits (price : Nat) (table : Inputs) : Prop :=
  4 * (price * ceiling table + 296 * (requests table + 1) + 360) ≤ 3 * Usize.max

private theorem fits_of {table : Inputs} {price limit width : Nat}
    (size : ceiling table ≤ limit) (platform : width ≤ Usize.max)
    (room : 4 * (price * limit + 296 * (256 + 1) + 360) ≤ 3 * width) :
    Fits price table := by
  have count : requests table ≤ 256 := Nat.min_le_right _ _
  exact (Nat.mul_le_mul_left 4 (Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_left price size)
      (Nat.mul_le_mul_left 296 (Nat.add_le_add_right count 1))) 360)).trans
        (room.trans (Nat.mul_le_mul_left 3 platform))

theorem wide (table : Inputs) (width : 8589934592 ≤ Usize.max) : Fits 700 table :=
  fits_of (limit := 8388608) (Nat.min_le_right _ _) width (by decide)

theorem bounded {table : Inputs} (limit : table.limits.aggregate.val ≤ 4600000) :
    Fits 700 table :=
  fits_of ((Nat.min_le_left _ _).trans limit) RustM3.Driver.platform (by decide)

theorem narrow (table : Inputs) : Fits 380 table :=
  fits_of (limit := 8388608) (Nat.min_le_right _ _) RustM3.Driver.platform (by decide)

variable {table : Inputs} {price : Nat} {t : Slice U16} {cap : Usize} {profile : reader.Profile}
  {d : raw.Document} {ops : Slice prelude.Operation}

theorem credit (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (legal : ¬Loading.Over t (some table)) (rate : Rate price) (fit : Fits price table) :
    4 * (Lowering.allocationCount d + allowance price table t + 360) ≤ 3 * Usize.max ∧
    d.tree.links.val.length + allowance price table t + 1 ≤ Usize.max := by
  have short : t.val.length ≤ 2097152 := by
    by_contra long
    obtain ⟨_,again,_,_,_,_,_,_,error⟩ := RustM3.source_limit t cap profile (by omega)
    cases Result.ok_injective (read.symm.trans again)
    omega
  have inside : t.val.length ≤ ceiling table := by
    apply le_min _ (by omega)
    exact Nat.le_of_not_gt fun over => legal ⟨table,rfl,short,over⟩
  have eq := congrArg (price * ·) (Nat.add_sub_of_le inside)
  rw [Nat.mul_add] at eq
  obtain ⟨one,two⟩ := rate _ _ _ _ read clean
  unfold Fits at fit
  unfold allowance
  omega

theorem opening (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (legal : ¬Loading.Over t (some table)) (rate : Rate price) (fit : Fits price table)
    (data : CallerTables.Fits ops (some table)) :
    Lowering.allocationCount d + ((358 + Allocation.cost ops.val : Nat) +
      (Resources.count table.resources.val + allowance price table t + 1 : Nat) : Nat) + 1 ≤ Usize.max := by
  have bound := (credit read clean legal rate fit).1
  simp only [CallerTables.Fits,CallerTables.resources] at data
  simp only [Allocation.cost,Resources.count,SourceImage.Resource]
  omega

end RustM4.SourceImage.Imported
