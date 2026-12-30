import Proofs.M4.AbsentChains
import Proofs.M4.ExtentComplete

/-! Storage for a document appended to a populated graph. The shell pass
keeps earlier bodies intact. Only the declaration pass can increase fanout. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Configured.Absent Lowering RustM2

namespace SourceChildFootprint

private theorem shells {g a : graph.Graph} {ss : List raw.Scope} {p : Nat}
    (prior : Narrow g p) (count : a.bodies.val.length = g.bodies.val.length + ss.length)
    (kept : ∀ i, i < g.bodies.val.length → a.bodies.val[i]? = g.bodies.val[i]?)
    (blank : ∀ i s, ss[i]? = some s →
      ∃ b, a.bodies.val[g.bodies.val.length + i]? = some b ∧ Lowering.Empty b) :
    Narrow a p := by
  intro b mem
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  by_cases old : i < g.bodies.val.length
  · rw [kept i old] at hit
    exact prior b (List.mem_of_getElem? hit)
  have inside := (List.getElem?_eq_some_iff.mp hit).choose
  have localId : i - g.bodies.val.length < ss.length := by omega
  obtain ⟨_,get,_,properties,arms,_⟩ := blank _ _ (List.getElem?_eq_getElem localId)
  rw [Nat.add_sub_of_le (Nat.le_of_not_gt old)] at get
  cases Option.some.inj (get.symm.trans hit)
  simp [fanout,properties,arms]

end SourceChildFootprint

theorem source_child_footprint {unit : graph.Unit} {t : Slice U16} {cap : Usize} {profile : reader.Profile}
    {d : raw.Document} {g h : graph.Graph}
    (read : parser.parse t cap profile = .ok d)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) :
    Host.Storage.cells h ≤ Host.Storage.cells g + d.tree.bodies.val.length +
      d.tree.nodes.val.length + 2 * d.tree.bundles.val.length +
      2 * d.tree.patterns.val.length + laterSlots d.tree d.tree.bodies.val ∧
    (∀ p, Narrow g p → Narrow h (p + laterSlots d.tree d.tree.bodies.val)) ∧
    ((∀ xs ∈ g.links.val, xs.val.length < Usize.max) →
      ∀ xs ∈ h.links.val, xs.val.length < Usize.max) := by
  obtain ⟨_,levels,ys,links,pairs⟩ := appended_arrays index fit.tables call
  obtain ⟨a,_,_,_,_,_,count,_,_,_,blank,kept,sizes,run⟩ :=
    initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,members,done⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have rest : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have growth := Growth.owners rest (by simp [enumerated]) members
  refine ⟨growth.slots.trans ?_,?_,?_⟩
  · unfold Host.Storage.cells
    rw [count,←growth.levels,levels,sizes.nodes,sizes.rows,sizes.patterns]
    omega
  · intro p prior
    exact growth.arms (SourceChildFootprint.shells prior count kept blank)
  intro prior chain mem
  rw [links] at mem
  rcases List.mem_append.mp mem with old | fresh
  · exact prior chain old
  -- Match the new chain to its raw vector at the same suffix index.
  obtain ⟨⟨i,inside⟩,rfl⟩ := List.get_of_mem fresh
  have rawAt : i < d.tree.links.val.length := by rwa [pairs.length_eq]
  rw [←(pairs.get rawAt inside).length_eq]
  exact (ParserRoom.Extent.indices read).chain _ (List.get_mem ..)

end RustM4.SourceAdmission
