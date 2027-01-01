import Proofs.M4.SourceHolderPrice
import Proofs.M4.SourceRewriteCharge

/-! Address space after all holder publications and the publication
of their owner. The holder addresses come from the original written
order, before either pass edits the graph. -/

namespace RustM4.Configured.SourceGraphRoom

open Aeneas.Std katlang_kernel RustM2 AliasTrace SourceScheduledRewriting Ownership

variable {m : overlay.Map} {g raw : graph.Graph} {id : graph.Instance}
  {it : Iter} {xs : List scope.Row} {owner : graph.Algorithm}

/-- Both the number of written rows and the number of declarations
bound the count. The latter can be smaller if one assignment has
many output rows. No hypothesis about the meter after rewriting is
needed. -/
theorem source_level_publications (pending : Rest it xs)
    (read : raw.bodies.val[id.val]? = some owner) (written : Written raw id xs)
    (members : ∀ p ∈ raw.members.val, p.body.val < raw.bodies.val.length)
    (preserved : raw.bodies.val.length ≤ g.bodies.val.length)
    (idx : RowIndex m g)
    (room : g.rows.val.length + 2 * (min xs.length owner.properties.val.length + 1) ≤ Usize.max) :
    ∃ k h cost, HolderCalls it m g id id k ∧ Containers g m id xs k ∧
      overlay.Map.publish m k id = .ok h ∧ RowIndex m h ∧ Publication g h cost ∧
      cost ≤ 2 * (turns id id xs + 1) ∧ cost ≤ 2 * (min xs.length owner.properties.val.length + 1) := by
  have bound : turns id id xs ≤ min xs.length owner.properties.val.length :=
    Nat.le_min.mpr ⟨turns_le_length id id xs,written_turns read written id⟩
  have low := (List.getElem?_eq_some_iff.mp read).choose
  have valid : ∀ r ∈ xs, r.container.val < g.bodies.val.length :=
    fun r hit => (written_holders written members r hit).trans_le preserved
  obtain ⟨k,a,calls,ready,first,small⟩ :=
    source_holder_publications pending idx valid id id (by omega)
  obtain ⟨h,b,publish,final,last,two⟩ :=
    source_publish_next (id := id) ready (by rw [first.bodies]; omega) (by rw [first.length]; omega)
  exact ⟨k,h,a+b,calls,⟨it,pending,.detector calls.detect⟩,publish,final,first.trans last,by omega,by omega⟩

/-- The conservative per-pass reserve covers the publications even
after the last unpaid occurrence. Earlier publications can be charged
against the same reserve by decreasing the remaining site count. -/
theorem source_level_headroom {visits : Nat}
    (used : extent g ≤ 3107979280) (sites : xs.length + 1 ≤ visits)
    (limit : visits ≤ 33554432) :
    g.rows.val.length + 2 * (min xs.length owner.properties.val.length + 1) ≤ Usize.max ∧
      extent g + 2 * visits ≤ Usize.max := by
  have platform := RustM3.Driver.platform
  unfold extent at used ⊢
  omega

/-- Remaining publication space is carried across a whole level,
including the edit of the owner itself. Every newly allocated record
comes out of this reserve. -/
theorem source_level_reserve {later : Nat} (pending : Rest it xs)
    (read : raw.bodies.val[id.val]? = some owner) (written : Written raw id xs)
    (members : ∀ p ∈ raw.members.val, p.body.val < raw.bodies.val.length)
    (preserved : raw.bodies.val.length ≤ g.bodies.val.length) (idx : RowIndex m g)
    (space : extent g + 2 * (xs.length + 1 + later) ≤ Usize.max) :
    ∃ k h cost, HolderCalls it m g id id k ∧ Containers g m id xs k ∧
      overlay.Map.publish m k id = .ok h ∧ RowIndex m h ∧ Publication g h cost ∧
      extent h = extent g + cost ∧ extent h + 2 * later ≤ Usize.max ∧
      cost ≤ 2 * (owner.properties.val.length + 1) := by
  obtain ⟨k,h,cost,calls,held,pub,final,delta,_,bound⟩ :=
    source_level_publications pending read written members preserved idx (by unfold extent at space; omega)
  have size : extent h = extent g + cost := by
    unfold extent
    rw [delta.nodes,delta.length,Nat.add_assoc]
  exact ⟨k,h,cost,calls,held,pub,final,delta,size,by omega,by omega⟩

/-- When the final charge stops the visit, the following publications
are still safe. They use the actual map and graph returned by the
occurrence. All fresh records in the occurrence contribute to the one
charge, while only changed rows contribute to the later growth. -/
theorem source_after_rewrite {m' : overlay.Map} {p : graph.Graph} {n : graph.Node}
    {a z : rewrite.Rewrites} {b t : budget.Meter} {s : scope.Scopes}
    {sel : signature.Selection} {nodes rows}
    (call : rewrite.Rewrites.occurrence a p m' s sel (id,n) b = .ok (z,g,m,t))
    (made : Built p g nodes rows) (pending : Rest it xs)
    (read : raw.bodies.val[id.val]? = some owner) (written : Written raw id xs)
    (members : ∀ q ∈ raw.members.val, q.body.val < raw.bodies.val.length)
    (preserved : raw.bodies.val.length ≤ g.bodies.val.length)
    (idx : RowIndex m g) (sites : xs.length + 1 ≤ 33554432) :
    ∃ before flag amount k h cost,
      During a p s sel id n b before ∧ budget.Meter.allocate before amount = .ok (flag,t) ∧
      amount.val = nodes + rows ∧ (flag = true ↔ t.failure = none) ∧
      (before.failure ≠ none → t.failure = before.failure) ∧
      HolderCalls it m g id id k ∧ overlay.Map.publish m k id = .ok h ∧
      RowIndex m h ∧ Publication g h cost ∧ cost ≤ 2 * (xs.length + 1) ∧
      extent h = extent p + nodes + rows + cost ∧ extent h ≤ Usize.max := by
  obtain ⟨before,flag,amount,steps,charge,size,clear,_,sticky,_⟩ :=
    source_built_charge call made
  obtain ⟨eq,small,_⟩ := source_built_space made
  have room := (source_level_headroom (owner := owner) small sites le_rfl).1
  obtain ⟨k,h,cost,calls,_,pub,ready,delta,_,bound⟩ :=
    source_level_publications pending read written members preserved idx room
  have final : extent h = extent g + cost := by
    unfold extent
    rw [delta.nodes,delta.length,Nat.add_assoc]
  have platform := RustM3.Driver.platform
  exact ⟨before,flag,amount,k,h,cost,steps,charge,size,clear,sticky,calls,pub,ready,delta,
    by omega,by rw [final,eq],by omega⟩

end RustM4.Configured.SourceGraphRoom
