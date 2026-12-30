import Proofs.M4.DiscoverLinks

/-! The pinned Aeneas vector model identifies each stored body or
expression by its index. An extension keeps the records used by the
original scan, even if it adds disconnected edges into that scan. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel SourceImage.Discovery

namespace SourceExtendedScan

variable {g h : graph.Graph} {root : graph.Instance} {r : Record}

private theorem expression_head (n : graph.Node) (es : List Ownership.Address) (t : graph.Term) :
    (expression n es t).head = .row n := by
  cases t <;> rfl

private theorem unique {s : Record} (a : Written g r) (b : Written g s)
    (same : r.head = s.head) : r = s := by
  let lookup : Job → Option Record
    | .body i => atBody g i
    | .row i => atNode g i
    | .rest .. => none
  have found {x : Record} (item : Written g x) : lookup x.head = some x := by
    cases item with
    | body read => simp [lookup,atBody,read]
    | row read order =>
      rw [expression_head]
      simp [lookup,atNode,read,order]
  exact Option.some.inj (by rw [← found a,← found b,same])

/-- Balance supplies an old record for the root and every child of
a supplied record. At each step the old record is still the one read. -/
private theorem original {limit : Nat} (count : Covered g root limit)
    (safe : Configured.Absent.Readable g) (keep : SourceImage.Preserved g h)
    (j : Job) (path : Needed h root j) :
    Needed g root j ∧ ∃ x, Written g x ∧ x.head = j := by
  obtain ⟨rs,rest,rules,balance,_⟩ := count
  unfold Balance at balance
  suffices Needed g root j ∧ j ∈ rs.map Record.head by
    obtain ⟨x,hit,eq⟩ := List.mem_map.mp this.2
    exact ⟨this.1,x,rules x hit,eq⟩
  induction path with
  | start => exact ⟨.start,balance.symm.subset (List.mem_append_left _ List.mem_cons_self)⟩
  | @next x _ item _ edge ih =>
    obtain ⟨y,hit,eq⟩ := List.mem_map.mp ih.2
    have old := rules y hit
    have same := unique (old.kept keep safe) item eq
    subst y
    exact ⟨.next old ih.1 edge,balance.symm.subset
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,hit,edge⟩))⟩

private theorem addresses_once {α : Type} (v : RustM2.Vec α) :
    (Host.Storage.addresses v).Nodup := by
  apply List.nodup_iff_injective_getElem.mpr
  intro i j eq
  apply Fin.ext
  simpa [Host.Storage.addresses] using congrArg (fun u : Usize => u.val) eq

private theorem body_head {b : graph.Instance} (get : atBody g b = some r) :
    r.head = .body b := by
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp get
  rfl

private theorem node_head {n : graph.Node} (get : atNode g n = some r) :
    r.head = .row n := by
  unfold atNode at get
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp get
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases Option.some.inj eq
  exact expression_head _ _ _

/-- Distinct table positions give distinct records. Their outgoing
edges need not be disjoint outside the reachable part of the table. -/
private theorem table_once (g : graph.Graph) : (table g).Nodup := by
  refine List.nodup_append.mpr ⟨?_,?_,?_⟩
  · refine List.Nodup.filterMap ?_ (addresses_once _)
    intro a b x left right
    exact Job.body.inj ((body_head left).symm.trans (body_head right))
  · refine List.Nodup.filterMap ?_ (addresses_once _)
    intro a b x left right
    exact Job.row.inj ((node_head left).symm.trans (node_head right))
  intro x left y right eq
  subst y
  obtain ⟨_,_,body⟩ := List.mem_filterMap.mp left
  obtain ⟨_,_,node⟩ := List.mem_filterMap.mp right
  cases (body_head body).symm.trans (node_head node)

end SourceExtendedScan

open SourceExtendedScan

/-- Extending the graph preserves single use from the lowered root.
Every row requested from that root is still in the original document. -/
theorem source_extended_scan {g h : graph.Graph} {root : graph.Instance}
    (edges : Ownership.Edges g) (safe : Configured.Absent.Readable g)
    (inside : root.val < g.bodies.val.length) (one : Single g root)
    (keep : SourceImage.Preserved g h) :
    Single h root ∧ ∀ n : graph.Node, Needed h root (.row n) → n.val < g.nodes.val.length := by
  have before := original (sufficient edges inside one) safe keep
  constructor
  · intro rs part live
    have included : rs ⊆ table g := by
      intro r hit
      obtain ⟨_,x,old,eq⟩ := before _ (live r hit)
      have same := unique (old.kept keep safe) (written (part.subset hit)) eq
      exact same ▸ listed old
    obtain ⟨ys,perm,sub⟩ := (part.nodup (table_once h)).subperm included
    have once := one ys sub fun r hit => (before _ (live r (perm.subset hit))).1
    have order : (requests ys root).Perm (requests rs root) :=
      (perm.flatMap_right Record.below).cons (Job.body root)
    exact order.nodup_iff.mp once
  intro n path
  obtain ⟨_,r,item,eq⟩ := before _ path
  cases item with
  | body => cases eq
  | row read _ =>
    rw [expression_head] at eq
    cases eq
    exact (List.getElem?_eq_some_iff.mp read).choose

/-- Production may retain obsolete rows after normalizing an open.
It suffices to account for a closed list of actual records, containing
the initial body. No order or exact visit count is required of that list. -/
theorem source_single_of_requests {g : graph.Graph} {root : graph.Instance}
    {records : List Record} (valid : ∀ r ∈ records, Written g r)
    (closed : requests records root ⊆ records.map Record.head)
    (once : (requests records root).Nodup) : Single g root := by
  have reached {j} (path : Needed g root j) : j ∈ records.map Record.head := by
    induction path with
    | start => exact closed List.mem_cons_self
    | @next item _ stored _ edge ih =>
      obtain ⟨x,hit,eq⟩ := List.mem_map.mp ih
      cases unique (valid x hit) stored eq
      exact closed (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,hit,edge⟩))
  intro rs part live
  have included : rs ⊆ records := by
    intro item hit
    obtain ⟨x,mem,eq⟩ := List.mem_map.mp (reached (live _ hit))
    cases unique (valid _ mem) (written (part.subset hit)) eq
    exact mem
  obtain ⟨ys,perm,sub⟩ := (part.nodup (table_once g)).subperm included
  obtain ⟨rest,order⟩ := sub.exists_perm_append
  have move := (order.flatMap_right Record.below).cons (Job.body root)
  have both := once.perm move
  rw [List.flatMap_append,←List.cons_append] at both
  have first := (List.nodup_append.mp both).1
  exact first.perm ((perm.flatMap_right Record.below).cons _)

end RustM4.SourceAdmission
