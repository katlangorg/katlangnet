import Proofs.M4.SourceChildCharge

/-! Allocate the structural reserve once, before the first visit.
The caller operation bound pays for the namespace. Only the remaining
aggregate and Imported.requests can create later source records. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire Configured.Absent

private theorem first_slots {t cap profile d table ops}
    (fit : CallerTables.Fits ops (some table))
    (legal : ¬Loading.Over t (some table)) (read : parser.parse t cap profile = .ok d)
    (clean : d.diagnostics.errors.val = 0) (price : SlotPrice) :
    additions d.tree + 4 * ops.val.length + allowance 380 table t +
      5 * Imported.requests table + 220 ≤ Usize.max := by
  have short : t.val.length ≤ 2097152 := by
    by_contra long
    obtain ⟨_,again,_,_,_,_,_,_,error⟩ := RustM3.source_limit t cap profile (by omega)
    cases Result.ok_injective (read.symm.trans again)
    omega
  have inside : t.val.length ≤ ceiling table := by
    apply le_min _ (by omega)
    exact Nat.le_of_not_gt fun over => legal ⟨table,rfl,short,over⟩
  have large := RustM3.Driver.platform
  have width := price _ _ _ _ read
  have hi : ceiling table ≤ 8388608 := Nat.min_le_right _ _
  have small : Imported.requests table ≤ 256 := Nat.min_le_right _ _
  simp only [CallerTables.Fits] at fit
  unfold allowance
  omega

theorem SlotRoom.initial {o l g n tasks} (price : SlotPrice) (charge : AppendCharge)
    (first : Departure 380 o l g n tasks) : SlotRoom g (futureSlots l) := by
  cases first with
  | @start t cap empty lowered root a reports prior names xs fit legal read clean stage _
      _ _ _ _ built _ _ w _ =>
    have total := first_slots fit legal read clean price
    have pay := Imported.balance (t := t) built rfl 380
    have rest : remaining prior = Imported.requests o.table := by
      simp only [remaining,Imported.requests,built.amount,built.requests,List.length_nil,Nat.sub_zero]
    obtain ⟨index,budget⟩ := root_budget read stage.first
    obtain ⟨delta,fan,_⟩ := charge _ _ _ _ _ _ _ read index budget stage.appended
    have origin := ParserRoom.offsets stage.first
    have emptyBodies : empty.bodies.val = [] := List.length_eq_zero_iff.mp origin.bodies
    have blank : Host.Storage.cells empty = 4 := by
      have levels : empty.levels.val = [] := (PropertyOwners.empty empty stage.first).1
      simp [Host.Storage.cells,origin.nodes,origin.rows,origin.patterns,origin.bodies,levels]
    have narrow : Narrow empty 0 := by simp [Narrow,emptyBodies]
    have growth := Growth.install stage.install
    have future : futureSlots prior =
        (allowance 380 o.table t + 1 + 5 * Imported.requests o.table : Nat) := by
      rw [futureSlots,pay,rest]
    change SlotRoom {o.graph with names} (futureSlots prior)
    constructor
    · change Host.Storage.cells o.graph + futureSlots prior + 2 ≤ Usize.max
      have := growth.slots
      omega
    · refine ⟨_,growth.arms (fan _ narrow),?_⟩
      unfold additions at total
      omega
    change ∀ x ∈ o.graph.links.val, x.val.length < Usize.max
    rw [growth.links]
    exact lowered_chains stage read (ParserRoom.Extent.indices read)

end RustM4.SourceAdmission.SourceBranches
