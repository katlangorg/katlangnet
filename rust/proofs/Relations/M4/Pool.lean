import Relations.M4.Challenges
import Relations.M4.Columns

/-! The search consumes reference rows in arbitrary order. A pool tracks
the unused masks, including refuted masks which the production search
may omit. Each consumed mask accounts for exactly one full row. -/

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

structure Table where
  model : System
  fuel : Nat
  keys : List Key

abbrev Masks := List (List Nat)
abbrev Rows := List Row

def Table.bits (h : Table) := meanings h.model h.fuel h.keys

def Table.choices (h : Table) := subsetsOf (ids h.keys)

def Table.row (h : Table) (mask : List Nat) :=
  rowOf h.model h.fuel (ids h.keys) (classOf mask)

def Table.goal (h : Table) := Matches h.keys h.bits

def Table.rows (h : Table) := h.choices.map h.row

def Table.total (h : Table) := Computable h.model h.fuel h.keys

structure Pool (h : Table) (pending : SearchSpace) (seen : Rows) (left : Masks) : Prop where
  permutation : h.rows.Perm (seen ++ left.map h.row)
  once : left.Nodup
  valid : ∀ mask ∈ left, validClass h.keys mask
  remains : ∀ mask, validClass h.keys mask →
    (mask ∈ left ∧ h.goal (positions h.keys mask) ↔
      compatible h.goal pending (positions h.keys mask))

def agrees (h : Table) (o : Outlook) (d : Domain) (read : Votes.Decoding) : Prop :=
  h.keys = d.links.val ∧ ids h.keys = links h.model ∧ o.meaning = h.bits ∧
  h.total ∧ Checked o d.links.val ∧
  ∀ (a : Assignment) (s : Reading), o.computed a s → ∀ v, Extends a.values.val v →
    Rounds.valid s d.keys.val ∧ ids d.keys.val = h.model.keys ∧
    (∀ k ∈ d.keys.val, (Rounds.cell s k).isNone = (h.bits v k.val == .meaningless)) ∧
    ∀ facts : Votes.Vector, facts.val = d.keys.val.map (Rounds.cell s) →
      (∀ k ∈ d.keys.val, (Rounds.cell s k).isSome) →
      read facts (fun k => factOf (h.bits v k))

end RustM4.Support
