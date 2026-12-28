import Proofs.M4.TakeMask
import Proofs.M4.SupportResult

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

variable {h : Table} {mask : List Nat}

def cells (h : Table) (mask : List Nat) : Cells :=
  (evalVector h.model (classOf mask) h.fuel).get

theorem at_mask (d : h.keys.Nodup) (valid : validClass h.keys mask) :
    h.bits (positions h.keys mask) = cells h mask := by
  unfold Table.bits meanings cells
  rw [back_class valid d]

theorem refutes (c : Cells) (mask : List Nat) (k : Key) :
    refutesClass c (classOf mask) k.val = false ↔
      ∀ b, bit c k = some b → classOf mask k.val = b := by
  unfold refutesClass bit undecidedLink stillCalculation
  cases c k.val <;> simp
  rename_i f
  cases f.patterns <;> cases classOf mask k.val <;> simp

theorem matches_iff (d : h.keys.Nodup) (valid : validClass h.keys mask) :
    h.goal (positions h.keys mask) ↔
      (ids h.keys).any (refutesClass (cells h mask) (classOf mask)) = false := by
  unfold Table.goal Matches
  rw [at_mask d valid]
  simp only [ids,List.any_map,List.any_eq_false,Function.comp_apply,Bool.not_eq_true]
  constructor
  · intro test k mem
    obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
    rw [refutes,back _ _ j k hit]
    exact fun b h => test j k b hit h
  intro test j k b hit known
  rw [←back h.keys mask j k hit]
  exact (refutes _ _ _).mp (test k (List.mem_of_getElem? hit)) b known

theorem rejected_row (d : h.keys.Nodup) (all : h.total) (valid : validClass h.keys mask)
    (rejected : ¬h.goal (positions h.keys mask)) : h.row mask = .refuted := by
  have failed := mt (matches_iff d valid).mpr rejected
  have yes : (ids h.keys).any (refutesClass (cells h mask) (classOf mask)) = true := by
    simpa using failed
  have ok : noVerdict h.model (cells h mask) = false := all mask valid
  unfold cells at ok yes
  simp [Table.row,rowOf,ok,yes]

theorem no_exhausted (d : h.keys.Nodup) (all : h.total) (valid : validClass h.keys mask) :
    (h.row mask).isExhausted = false := by
  have ok := all mask valid
  have settled := resolved_ground d valid all
  simp only [Table.row,rowOf,ok,Bool.false_eq_true,↓reduceIte,settled]
  split_ifs <;> rfl

theorem confirm (d : h.keys.Nodup) (all : h.total) (valid : validClass h.keys mask)
    (good : h.goal (positions h.keys mask)) :
    h.row mask =
      if h.model.keys.any (fun k => cells h mask k == .meaningless) then .meaningless
      else .consistent (groundednessOf h.model h.fuel (ids h.keys) (classOf mask))
        (fun k => factOf (cells h mask k)) := by
  have settled := resolved_ground d valid all
  have no := (matches_iff d valid).mp good
  unfold cells at no ⊢
  simp only [Table.row,rowOf,all mask valid,no,Bool.false_eq_true,↓reduceIte,settled]
  split_ifs <;> rfl

end RustM4.Support
