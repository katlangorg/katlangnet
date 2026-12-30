import Proofs.M4.AbsentChains
import Proofs.M4.AbsentIndex

/-! Space for structural preflight on an actual graph. The original
two sentinels each have two addresses. The prelude and recovery
body are charged after all declarations and projections. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 Lowering SourceImage ParserRoom
open Host.Storage (cells)

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {g h v : graph.Graph} {p : prelude.Prelude} {cap : Usize} {profile : reader.Profile}

private theorem short_chains {r : lower.Region} {xs : List (Vec raw.Link)}
    {ys : List (Vec graph.Link)}
    (pairs : List.Forall₂ (fun x y => List.Forall₂ (Link r) x.val y.val) xs ys)
    (room : ∀ x ∈ xs, x.val.length + 1 ≤ Usize.max) :
    ∀ y ∈ ys, y.val.length < Usize.max := by
  induction pairs with
  | nil => simp
  | cons rel _ ih =>
    intro y mem
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [←rel.length_eq]
      exact room _ (List.mem_cons_self ..)
    exact ih (fun x h => room x (List.mem_cons_of_mem _ h)) y tail

theorem lowered_chains (stage : Initial t d ops g h p v)
    (read : parser.parse t cap profile = .ok d) (valid : Indices d.tree) :
    ∀ y ∈ h.links.val, y.val.length < Usize.max := by
  obtain ⟨_,_,again,first,budget,_⟩ := Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  cases Result.ok_injective (first.symm.trans stage.first)
  obtain ⟨_,start,index,_⟩ := Lowering.start
  cases Result.ok_injective (start.symm.trans stage.first)
  obtain ⟨ys,exactly,pairs⟩ := appended_links index budget.tables stage.appended
  rw [exactly,List.length_eq_zero_iff.mp (offsets stage.first).links,List.nil_append]
  exact short_chains pairs valid.chain

theorem lowered_cells (stage : Initial t d ops g h p v)
    (read : parser.parse t cap profile = .ok d) :
    cells h ≤ 2 * Meter.cells d.tree + 4 ∧ Narrow h (2 * Meter.cells d.tree) := by
  obtain ⟨a,tables,empty,change⟩ := constructed stage read
  have count := slot_charge read
  have base := offsets stage.first
  have listed := PropertyOwners.append _ _ _ _ (PropertyOwners.empty g stage.first) _ stage.appended
  have levels : a.levels.val = [] := by rw [←change.levels];exact listed.1
  constructor
  · apply change.slots.trans
    unfold cells
    rw [tables.count,levels,List.length_nil,tables.lengths.nodes,tables.lengths.rows,
      tables.lengths.patterns,base.nodes,base.rows,base.patterns]
    omega
  intro b mem
  exact (change.arms empty b mem).trans (by omega)

theorem recovered_space {u : graph.Graph} {i : graph.Instance}
    (stage : Initial t d ops g h p v)
    (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops none)
    (valid : Indices d.tree) (slot : graph.Graph.slot v .Inferred = .ok (i,u)) :
    Host.Storage.Space u [] := by
  have change := (Growth.install stage.install).trans (Growth.fresh slot)
  obtain ⟨low,thin⟩ := lowered_cells stage read
  have limit := Meter.document_cells read
  have wide := RustM3.Driver.platform
  simp only [CallerTables.Fits] at fit
  have bound : (2 * Meter.cells d.tree + 4 * ops.val.length : Nat) + 209 ≤ Usize.max := by
    omega
  clear fit limit wide
  refine ⟨?_,?_,by simp,?_⟩
  · have := change.slots
    rw [List.length_nil]
    omega
  · intro a mem
    change fanout a + 4 ≤ Usize.max
    have := change.arms thin a mem
    omega
  rw [change.links]
  exact lowered_chains stage read valid

end RustM4.Configured.Absent
