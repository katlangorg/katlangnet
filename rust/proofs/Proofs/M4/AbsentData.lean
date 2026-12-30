import Proofs.M4.SourceOrigins

/-! Cover every expression, row and comparison slot in the
acquired graph. The original source slots retain their addresses.
The empty row precedes them and only projection helpers add more. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel Lowering ParserRoom SourceImage
open Host.Storage (TermAddress)

variable {g a h u v : graph.Graph} {d : raw.Document} {p : prelude.Prelude}
  {t : Slice U16} {ops : Slice prelude.Operation} {cap : Usize} {profile : reader.Profile}

structure Data (g : graph.Graph) : Prop where
  terms : ∀ e ∈ g.nodes.val, TermAddress g g.bodies.val.length e.term ∨ Projection g e.term
  items : ∀ v ∈ g.rows.val, ∀ x ∈ v.val, x.val < g.nodes.val.length
  links : ∀ v ∈ g.links.val, ∀ l ∈ v.val, l.operand.val < g.nodes.val.length

theorem data {n k : Nat} (base : graph.Graph.empty = .ok g) (tab : Tables g a t d)
    (earlier : Existing g a) (later : Routed a u n k)
    (edges : SourceEdges (baseOf 0#usize g) d u)
    (width : u.links.val.length = d.tree.links.val.length) : Data u := by
  have off := offsets base
  constructor
  · intro x seen
    rcases later.adds.terms _ seen with old|fresh
    · left
      obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp old
      have low := (List.getElem?_eq_some_iff.mp get).choose
      rw [tab.lengths.nodes,off.nodes,Nat.zero_add] at low
      apply edges.nodes i low x
      simpa [baseOf,off.nodes] using later.adds.preserved _ _ get
    exact .inr fresh
  · intro xs seen
    rcases later.adds.items _ seen with old|fresh
    · obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp old
      have low := (List.getElem?_eq_some_iff.mp get).choose
      rw [tab.lengths.rows,off.rows] at low
      cases i with
      | zero =>
        obtain ⟨_,first,empty⟩ := (Reserved.empty base).rows
        cases Option.some.inj (get.symm.trans (earlier.rows _ _ first))
        simp [empty]
      | succ i =>
        apply edges.rows i (by omega) _
        simpa [baseOf,off.rows,Nat.add_comm] using later.adds.original _ _ get
    exact fresh
  intro xs seen
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp seen
  have low := (List.getElem?_eq_some_iff.mp get).choose
  rw [width] at low
  apply edges.links i low xs
  simpa [baseOf,off.links] using get

theorem installed_data {i : graph.Instance}
    (stage : Initial t d ops g h p v) (read : parser.parse t cap profile = .ok d)
    (slot : graph.Graph.slot v .Inferred = .ok (i,u))
    (edges : SourceEdges (baseOf 0#usize g) d u) : Data u ∧ Safe u := by
  obtain ⟨a,tables,existing,_,_,change⟩ := assembled stage read
  have extension := (Growth.install stage.install).trans (Growth.fresh slot)
  have later := change.trans extension
  have safe := later.holds (tables.safe (offsets stage.first) (Extent.indices read))
  refine ⟨data stage.first tables existing later edges ?_,safe⟩
  obtain ⟨_,_,again,first,budget,_⟩ := Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  cases Result.ok_injective (first.symm.trans stage.first)
  obtain ⟨_,start,index,_⟩ := Lowering.start
  cases Result.ok_injective (start.symm.trans stage.first)
  obtain ⟨_,exactly,pairs⟩ := appended_links index budget.tables stage.appended
  rw [extension.links,exactly,List.length_eq_zero_iff.mp (offsets stage.first).links,
    List.nil_append,pairs.length_eq]

end RustM4.Configured.Absent
