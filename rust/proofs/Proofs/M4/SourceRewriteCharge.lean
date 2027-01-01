import Proofs.M4.SourcePublishPrice
import Proofs.M4.SourceOccurrencePrice

/-! Address space and the final allocation of one rewrite visit.
The extent includes both tables. Account for the row publications
separately, without charging them to the enclosing occurrence. -/

namespace RustM4.Configured.SourceGraphRoom

open Aeneas.Std katlang_kernel

variable {g h : graph.Graph} {m u : overlay.Map} {id : graph.Instance}
  {n : graph.Node} {s : scope.Scopes} {sel : signature.Selection}
  {a z : rewrite.Rewrites} {b t : budget.Meter}

/-- The budget already proven for prior occurrences, augmented by the
actual publication rather than a blanket storage debit. -/
theorem source_publish_extent {cost room : Nat}
    (initial : extent g ≤ room) (space : room + 2 ≤ 692060160)
    (price : Price m g id cost) :
    ∃ h, overlay.Map.publish m g id = .ok h ∧ Publication g h cost ∧
      extent h = extent g + cost ∧ extent h ≤ room + 2 := by
  have platform := RustM3.Driver.platform
  have rows : g.rows.val.length + 2 ≤ Usize.max := by unfold extent at initial; omega
  obtain ⟨k,run,ok,bound⟩ := source_two_rows price rows
  refine ⟨k,run,ok,?_,?_⟩
  · rw [extent,extent,ok.length,ok.nodes,Nat.add_assoc]
  · unfold extent at initial ⊢
    omega

/-- Count a partially completed construction as well as a finished
one. Each open group has its row but may lack its final expression. -/
structure Built (g h : graph.Graph) (nodes rows : Nat) : Prop where
  start : extent g ≤ 692060160
  nodeCount : h.nodes.val.length = g.nodes.val.length + nodes
  rowCount : h.rows.val.length = g.rows.val.length + rows
  patterns : ∃ first second third binds groups : Nat,
    first ≤ 402653184 ∧ second ≤ 402653184 ∧ third ≤ 402653184 ∧
    binds + groups ≤ first + second + third ∧
    nodes ≤ 2 * binds + groups + 8 ∧ rows ≤ groups + 8

theorem source_built_space {nodes rows} (built : Built g h nodes rows) :
    extent h = extent g + nodes + rows ∧ extent h ≤ 3107979280 ∧ extent h ≤ Usize.max := by
  obtain ⟨first,second,third,binds,groups,x,y,w,total,one,two⟩ := built.patterns
  have bound := (records_exact built.start x y w total one two).2
  have platform := RustM3.Driver.platform
  have eq : extent h = extent g + nodes + rows := by
    unfold extent
    rw [built.nodeCount,built.rowCount]
    omega
  exact ⟨eq,by omega,by omega⟩

/-- The arithmetic applies to the actual return and the storage clock
of the occurrence. No assumption about a successful final charge is
needed. The bound also covers the work preceding that charge. -/
theorem source_built_charge {nodes rows}
    (run : rewrite.Rewrites.occurrence a g m s sel (id,n) b = .ok (z,h,u,t))
    (built : Built g h nodes rows) :
    ∃ before flag amount, During a g s sel id n b before ∧
      budget.Meter.allocate before amount = .ok (flag,t) ∧
      amount.val = nodes + rows ∧
      (flag = true ↔ t.failure = none) ∧
      (t.failure = none → t.storage.val = before.storage.val + (nodes + rows)) ∧
      (before.failure ≠ none → t.failure = before.failure) ∧
      (nodes + rows = 0 → t = before) := by
  obtain ⟨eq,_,room⟩ := source_built_space built
  have delta : extent h - extent g = nodes + rows := by omega
  obtain ⟨before,flag,amount,steps,charge,size,clear,count,sticky,reuse⟩ :=
    source_occurrence_charge run room (by omega)
  rw [delta] at count size
  exact ⟨before,flag,amount,steps,charge,size,clear,count,sticky,fun no => reuse (by omega)⟩

end RustM4.Configured.SourceGraphRoom
