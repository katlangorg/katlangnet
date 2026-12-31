import Proofs.M4.SourceJoinDistinct
import Proofs.M4.SourceCopyResult

/-! Charge the incoming declaration order to body slots, even if
several of them denote one written declaration. Filtering happens
after the postorder pass and can only shorten the incoming list. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

variable {ready g : graph.Graph} {xs : List graph.Instance}
  {root : preflight.Part} {order : admission.order.Order}
  {start : admission.declarations.Tracker} {i : graph.Instance}

theorem order_length (scan : admission.order.declarations g root = .ok order) :
    order.before.val.length ≤ g.bodies.val.length := by
  have sub : order.before.val.map UScalar.val ⊆ List.range g.bodies.val.length := by
    intro k hit
    obtain ⟨j,mem,rfl⟩ := List.mem_map.mp hit
    obtain ⟨a,get,_⟩ := source_join_reads scan j mem
    exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp get).choose
  have once := source_join_distinct scan
  have size := (once.map (f := UScalar.val) (fun _ _ eq => UScalar.eq_of_val_eq eq)).length_le_of_subset sub
  simpa only [List.length_map,List.length_range] using size

def Compared (g : graph.Graph) (start : admission.declarations.Tracker)
    (order : admission.order.Order) :=
  ∃ (filled : admission.declarations.Tracker) (seen : List Written.Occurrence),
    admission.declarations.Tracker.add_loop0
      ⟨alloc.vec.Vec.deref order.after,0⟩ start g empty_access = .ok filled ∧
    Ownership.Aligned filled.exact.table ∧
    (∀ i ∈ order.before.val, ∃ o, Written.Stored g filled.exact i o) ∧
    (∀ b ∈ seen, Written.Stored g filled.exact b.id b) ∧
    Ownership.Aligned start.first ∧ Written.First seen start.first

theorem stored_sequence {t : admission.written.Shapes} {ids : List graph.Instance}
    (each : ∀ i ∈ ids, ∃ o, Written.Stored g t i o) :
    ∃ os, List.Forall₂ (Written.Stored g t) ids os := by
  induction ids with
  | nil => exact ⟨[],.nil⟩
  | cons j js ih =>
    obtain ⟨o,head⟩ := each j List.mem_cons_self
    obtain ⟨os,tail⟩ := ih fun i m => each i (List.mem_cons_of_mem _ m)
    exact ⟨o :: os,.cons head tail⟩

theorem Compared.joined (classes : Compared g start order)
    (scan : admission.order.declarations g root = .ok order)
    (room : start.first.entries.val.length + g.bodies.val.length ≤ Usize.max) :
    JoinedOrder ready g xs order start := by
  intro v eq
  obtain ⟨filled,seen,run,ok,each,prior,valid,first⟩ := classes
  have sub : v.val.Sublist order.before.val := by rw [eq]; exact List.filter_sublist
  obtain ⟨os,packed⟩ := stored_sequence (ids := v.val) fun i hit => each i (sub.subset hit)
  exact ⟨filled,seen,os,run,ok,packed,prior,valid,first,
    (Nat.add_le_add_left (sub.length_le.trans (order_length scan)) _).trans room⟩

theorem pending_comparison
    (room : start.first.entries.val.length + g.bodies.val.length ≤ Usize.max)
    (entries : ∀ a, g.bodies.val[i.val]? = some a → a.pending = true →
      ∃ s, admission.order.declarations (shown g i a) (.Body i) = .ok s ∧
        Compared (shown g i a) start s) : PendingCopy ready xs g start i := by
  intro a get flag
  obtain ⟨s,scan,classes⟩ := entries a get flag
  refine ⟨s,scan,classes.joined scan ?_⟩
  simpa only [shown,RustM3.write_val,List.length_set] using room

end RustM4.Clauses
