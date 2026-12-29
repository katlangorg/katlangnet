import Proofs.M4.AbsentInstall

/-! One new family per published group costs three slots. Each
assignment target needs two bodies and four expressions. Charge
each group and each target vector only once, including on stopped
parser histories. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 modules

variable {g : graph.Graph} {s u : Walk} {xs ys : List Visit} {x : Visit}
  {i : Usize} {n : graph.Node} {b : graph.Instance} {o : Option graph.Node}

open ParserRoom RustM3

def membersCost (tree : raw.Tree) (ds : List raw.Declaration) : Nat :=
  3 * (ds.flatMap Registry.posted).length +
    10 * ((ds.flatMap Targets.slot).map (Targets.width tree)).sum

def laterCost (tree : raw.Tree) (ss : List raw.Scope) : Nat :=
  3 * (ss.flatMap Registry.filed).length +
    10 * ((ss.flatMap Targets.inScope).map (Targets.width tree)).sum

def volume (tree : raw.Tree) : Nat :=
  3 * tree.bodies.val.length + tree.nodes.val.length + laterCost tree tree.bodies.val

theorem one_more {s : raw.Scope} {ss : List raw.Scope} {tree : raw.Tree} :
    laterCost tree (s::ss) = membersCost tree s.declarations.val + laterCost tree ss := by
  simp only [laterCost,membersCost,List.flatMap_cons,Registry.filed,Targets.inScope,
    List.length_append,List.map_append,List.sum_append]
  omega

private theorem published (tree : raw.Tree) :
    (Registry.published tree).length ≤ Targets.declarations tree := by
  unfold Registry.published Targets.declarations
  generalize tree.bodies.val = ss
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.flatMap_cons,List.length_append]
    refine Nat.add_le_add ?_ ih
    unfold Registry.filed
    generalize s.declarations.val = ds
    induction ds with
    | nil => simp
    | cons d ds tail =>
      cases d <;> simp only [Registry.posted,List.flatMap_cons,List.length_append,
        List.length_cons,List.length_nil] <;> omega

private theorem subcost {xs ys : List Nat} (sp : xs.Subperm ys) (f : Nat → Nat) :
    (xs.map f).sum ≤ (ys.map f).sum := by
  obtain ⟨_,perm,part⟩ := sp
  rw [←(perm.map f).sum_eq]
  clear perm
  induction part with
  | slnil => exact le_rfl
  | cons | cons_cons => simp only [List.map_cons,List.sum_cons] at *; omega

variable {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}

theorem targets (read : parser.parse t cap profile = .ok d) :
    Targets.assigned d.tree ≤ (d.tree.patterns.val.map fun v => v.val.length).sum := by
  obtain ⟨unique,stored⟩ := Targets.targets read
  have within : (Targets.written d.tree).Subperm (List.range d.tree.patterns.val.length) :=
    unique.subperm fun {i} mem => List.mem_range.mpr (stored i mem).bound
  apply (subcost within (Targets.width d.tree)).trans
  apply Nat.le_of_eq
  congr 1
  apply List.ext_getElem
  · simp
  intro i hi _
  have lt : i < d.tree.patterns.val.length := by simpa using hi
  simp [Targets.width,List.getElem?_eq_getElem lt]

theorem charge (read : parser.parse t cap profile = .ok d) :
    volume d.tree ≤ Meter.cells d.tree := by
  obtain ⟨_,perm,part⟩ := Registry.covered (Registry.records read)
  have byGroup := perm.length_eq.symm.le.trans part.length_le
  rw [List.length_range] at byGroup
  have byScope := (published d.tree).trans (Blocks.declarations read)
  have byTarget := targets read
  unfold volume laterCost Meter.cells TablesUsed
  unfold Registry.published at byGroup byScope
  unfold Targets.assigned Targets.written at byTarget
  omega

theorem small (read : parser.parse t cap profile = .ok d) :
    volume d.tree ≤ 2936013796 := by
  by_cases le : t.val.length ≤ 2097152
  · obtain ⟨_,_,_,_,_,p,seen,_,tree⟩ := actual le read
    apply (charge read).trans
    rw [←tree]
    exact Meter.reached Meter.actions seen
  obtain ⟨_,again,_,blank,_⟩ := source_limit t cap profile (by omega)
  rw [Result.ok_injective (again.symm.trans read)] at blank
  have zero := (empty_with_cost read blank).1
  unfold Lowering.allocationCount at zero
  have scopes : d.tree.bodies.val = [] := List.length_eq_zero_iff.mp (by omega)
  simp only [volume,scopes,laterCost,List.flatMap_nil,List.length_nil,List.map_nil,List.sum_nil]
  omega

end RustM4.Configured.Absent
