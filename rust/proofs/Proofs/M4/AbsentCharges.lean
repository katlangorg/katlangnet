import Proofs.M4.AbsentBudget
import Proofs.M4.MeterDocument

/-! Structural preflight allocates two positions for every row and
pattern list. A holder and its two signatures cost five, a projection
and helper together cost thirteen. An ordinary or conditional declaration
also fits in five, with two more per published arm. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM3 ParserRoom

def memberSlots (tree : raw.Tree) (ds : List raw.Declaration) : Nat :=
  (5 * ds.length +
    2 * ((ds.flatMap Registry.posted).flatMap (Registry.bodies tree)).length : Nat) +
    13 * ((ds.flatMap Targets.slot).map (Targets.width tree)).sum

def laterSlots (tree : raw.Tree) (ss : List raw.Scope) : Nat :=
  (5 * (ss.flatMap (·.declarations.val)).length +
    2 * ((ss.flatMap Registry.filed).flatMap (Registry.bodies tree)).length : Nat) +
    13 * ((ss.flatMap Targets.inScope).map (Targets.width tree)).sum

theorem next_slots {s : raw.Scope} {ss : List raw.Scope} {tree : raw.Tree} :
    laterSlots tree (s::ss) = memberSlots tree s.declarations.val + laterSlots tree ss := by
  simp only [laterSlots,memberSlots,List.flatMap_cons,Registry.filed,Targets.inScope,
    List.flatMap_append,List.length_append,List.map_append,List.sum_append]
  omega

variable {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}

theorem arm_count (read : parser.parse t cap profile = .ok d) :
    (Registry.assigned d.tree).length ≤ d.tree.bodies.val.length := by
  obtain ⟨_,perm,part⟩ := Registry.arm_pool (Registry.records read)
  have byArm := perm.length_eq.symm.le.trans part.length_le
  have room := Blocks.bounded (Shells.links read).1 (Blocks.owned read)
  rw [Blocks.claimed,List.length_append] at room
  omega

theorem slot_charge (read : parser.parse t cap profile = .ok d) :
    d.tree.bodies.val.length + d.tree.nodes.val.length + 2 * d.tree.bundles.val.length +
      2 * d.tree.patterns.val.length + laterSlots d.tree d.tree.bodies.val ≤
      2 * Meter.cells d.tree := by
  have decl := Blocks.declarations read
  have arms := arm_count read
  have names := targets read
  unfold Targets.declarations at decl
  unfold Registry.assigned Registry.published at arms
  unfold Targets.assigned Targets.written at names
  unfold laterSlots Meter.cells TablesUsed
  omega

end RustM4.Configured.Absent
