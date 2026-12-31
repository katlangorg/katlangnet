import Proofs.M4.BillHistory
import Proofs.M4.PhysicalOrder

/-! A cache hit can make several declarations refer to the same module
root. Only assignment holders supply an extra traversal of an output.
Count destinations at those bodies, and count all arm and row slots. -/

namespace RustM4.SourceAdmission.SourceBranches.LoadedRows

open Aeneas.Std katlang_kernel Configured.Absent Configured.Absent.Bill
open Access.Placement (Holder)
open Ownership.RowStorage (branches)
open ParserRoom Lowering

structure Paid (g : graph.Graph) : Prop where
  blank : Bill.Blank g
  physical : ∀ i, 0 < i → 0 ≤ Bill.rows g i
  references : ∀ i, Live g i → Holder g i → 0 ≤ members g i
  arms : ∀ i, 0 ≤ Bill.arms g i

variable {g a h : graph.Graph} {unit : graph.Unit} {tree : raw.Tree}
  {t : Slice U16} {cap : Usize} {profile : reader.Profile} {d : raw.Document}

theorem of_safe (safe : Bill.Safe g) : Paid g :=
  ⟨safe.blank,safe.physical,fun i live _ => safe.references i live,safe.arms⟩

private theorem offset_cost {xs : List Nat} (offset len : Nat)
    (bound : ∀ i, (xs.count i : Int) ≤ stock len i) (k : Nat) :
    stock offset k + Bill.cost (xs.map (offset + ·)) k ≤ stock (offset+len) k := by
  by_cases old : k < offset
  · have no : k ∉ xs.map (offset + ·) := by
      intro hit
      obtain ⟨i,_,eq⟩ := List.mem_map.mp hit
      omega
    simp [stock,Bill.cost,List.count_eq_zero_of_not_mem no,old,show k < offset + len by omega]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt old)
  unfold Bill.cost
  rw [List.count_map_of_injective _ (fun j => offset + j) (fun _ _ h => Nat.add_left_cancel h) i]
  simpa [stock] using bound i

/-- Declarations in the new document may pay only from its own body
interval. The first interval has already paid for the older graph. -/
theorem body_cost (read : parser.parse t cap profile = .ok d) (k : Nat) :
    stock g.bodies.val.length k +
      Bill.cost ((d.tree.bodies.val.flatMap (Bundles.addresses d.tree)).map
        (g.bodies.val.length + ·)) k ≤ stock (g.bodies.val.length + d.tree.bodies.val.length) k := by
  apply offset_cost
  intro i
  have bound := Bundles.consumed read i
  unfold stock
  split_ifs at * <;> omega

theorem row_cost (read : parser.parse t cap profile = .ok d) (k : Nat) :
    stock g.rows.val.length k + Bill.cost ((Bundles.owned d.tree).map (g.rows.val.length + ·)) k ≤
      stock (g.rows.val.length + d.tree.bundles.val.length) k := by
  apply offset_cost
  intro i
  have bound := raw_space read i
  unfold Bundles.balance at bound
  unfold stock
  omega

/-- Compute both projections of precisely the same intermediate
body table, before the declaration loop creates any extra bodies. -/
theorem tables
    (len : a.bodies.val.length = g.bodies.val.length + tree.bodies.val.length)
    (bs : Bodies (baseOf unit g) g.next_identity.val tree a)
    (unused : ∀ (i : Nat) s, tree.bodies.val[i]? = some s →
      ∃ b, a.bodies.val[g.bodies.val.length+i]? = some b ∧ Empty b)
    (stay : ∀ j, j < g.bodies.val.length → a.bodies.val[j]? = g.bodies.val[j]?) :
    a.bodies.val.flatMap pair = g.bodies.val.flatMap pair ++
      (Bundles.owned tree).map (g.rows.val.length + ·) ∧
    a.bodies.val.flatMap branches = g.bodies.val.flatMap branches := by
  have both : a.bodies.val.map (fun b => (pair b,branches b)) =
      g.bodies.val.map (fun b => (pair b,branches b)) ++
        tree.bodies.val.map (fun s => ((Bundles.pair s).map (g.rows.val.length + ·),[])) := by
    apply List.ext_getElem
    · simp [len]
    intro i hi _
    rw [List.getElem_map]
    by_cases earlier : i < g.bodies.val.length
    · have kept := (stay i earlier).trans (List.getElem?_eq_getElem earlier)
      rw [List.getElem_append_left (by simpa),List.getElem_map,
        (List.getElem?_eq_some_iff.mp kept).choose_spec]
    have low : i - g.bodies.val.length < tree.bodies.val.length := by
      rw [List.length_map] at hi
      omega
    have read := List.getElem?_eq_getElem low
    obtain ⟨b,slot,⟨_,front,back⟩,_⟩ := bs _ _ read
    obtain ⟨x,hit,_,_,empty,_⟩ := unused _ _ read
    change a.bodies.val[g.bodies.val.length + _]? = some b at slot
    cases Option.some.inj (hit.symm.trans slot)
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt earlier)] at slot
    rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt earlier),List.getElem_map,
      (List.getElem?_eq_some_iff.mp slot).choose_spec]
    unfold Edge at front back
    simp [pair,branches,Bundles.pair,empty,front,back,baseOf]
  constructor
  · have first := congrArg (List.flatMap Prod.fst) both
    simpa [List.flatMap_map,Function.comp_def,Bundles.owned,List.map_flatMap] using first
  have last := congrArg (List.flatMap Prod.snd) both
  have nil : tree.bodies.val.flatMap (fun _ => ([] : List Nat)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    simp
  simpa [List.flatMap_map,Function.comp_def,nil] using last

end RustM4.SourceAdmission.SourceBranches.LoadedRows
