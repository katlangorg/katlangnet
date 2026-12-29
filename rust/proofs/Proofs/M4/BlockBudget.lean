import Proofs.M4.BlockReached

/-! No parser-output assumptions are needed to separate the body
indices edited by lowering. This includes all recovery paths. The
physical space and separate ordinary-use conditions remain explicit. -/

namespace RustM4.ParserRoom.Blocks

open Aeneas.Std katlang_kernel RustM3 parser

open Lowering CoreView

variable {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}

theorem distinct (read : parser.parse t cap profile = .ok d) :
    (Registry.assigned d.tree).Nodup := by
  obtain ⟨_,perm,part⟩ := Registry.arm_pool (Registry.records read)
  exact perm.nodup_iff.mp (part.nodup (List.nodup_append.mp (owned read)).1)

theorem edits (read : parser.parse t cap profile = .ok d) (r) :
    (touched r d.tree d.tree.bodies.val).Nodup :=
  Registry.distinct.mpr (distinct read)

theorem declarations (read : parser.parse t cap profile = .ok d) :
    Targets.declarations d.tree ≤ d.tree.bodies.val.length :=
  members (Shells.links read).1 (Registry.records read) (owned read)

theorem allocation (read : parser.parse t cap profile = .ok d) :
    allocationCount d ≤ TablesUsed d.tree + 13 * headCount d + 4 * d.tree.bodies.val.length := by
  have work := Targets.allocation read
  have room := declarations read
  omega

theorem storage :
    Completion.ParserStorage ↔
      ∀ (t : Units) (cap : Usize) (profile : reader.Profile) (d : raw.Document),
        t.val.length ≤ 2097152 → parser.parse t cap profile = .ok d → d.tokens.val ≠ [] →
        1 + allocationCount d ≤ Usize.max ∧
          (d.diagnostics.errors.val = 0 → ∀ r, SeparateUses r d.tree d.root) := by
  rw [Registry.storage]
  constructor
  · intro all t cap profile d le read tokens
    obtain ⟨fits,_,clean⟩ := all t cap profile d le read tokens
    exact ⟨fits,clean⟩
  intro all t cap profile d le read tokens
  obtain ⟨fits,clean⟩ := all t cap profile d le read tokens
  exact ⟨fits,distinct read,clean⟩

end RustM4.ParserRoom.Blocks
