import Proofs.M4.SourceWrittenImage

/-! The parser has several live roots until the last body is closed.
Record the operands of each live handle exactly once. Replacing a
root by its operands retires its handle, including in a singleton
group that copies the form instead of storing a child edge. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel SourceImage.Discovery SourceFormJobs

def Frontier (t : raw.Tree) (xs : List Job) :=
  ∃ rs, (∀ a ∈ rs, Original t a) ∧ Balance rs xs ∧ (rs.map Record.head).Nodup

variable {a t : raw.Tree} {xs : List Job} {r : Record} {n : raw.Node} {e : raw.Expr}

private theorem unique_below {p q : Record} (left : Original a p) (right : Original a q)
    (same : p.head = q.head) : p.below = q.below := by
  cases left with
  | row v =>
    cases right with
    | scope => cases same
    | row w =>
      cases same
      cases Option.some.inj (v.symm.trans w)
      rfl
  | scope v =>
    cases right with
    | row => cases same
    | scope w =>
      cases same
      cases Option.some.inj (v.symm.trans w)
      rfl

/-- The order among pending parser actions is irrelevant to the use count. -/
theorem Frontier.permute {ys : List Job} (prior : Frontier a xs) (move : xs.Perm ys) :
    Frontier a ys := by
  obtain ⟨rs,source,bal,once⟩ := prior
  exact ⟨rs,source,List.Perm.trans bal (move.append_right _),once⟩

private theorem expose (prior : Frontier a (r.head :: xs)) (shape : Original a r) :
    ∃ rs, (∀ p ∈ rs, Original a p) ∧ Balance rs (r.below ++ xs) ∧
      (r.head :: rs.map Record.head).Nodup := by
  classical
  obtain ⟨rs,source,bal,once⟩ := prior
  unfold Balance at bal
  rw [List.cons_append] at bal
  obtain ⟨p,mem,eq⟩ := List.mem_map.mp (bal.symm.subset (List.mem_cons_self ..))
  have below := unique_below (source p mem) shape eq
  let tail := rs.erase p
  have move : rs.Perm (p :: tail) := List.perm_cons_erase mem
  have edges : (rs.flatMap Record.below).Perm ((p :: tail).flatMap Record.below) :=
    move.flatMap fun _ _ => .refl _
  have split := (move.map Record.head).symm.trans
    (bal.trans ((edges.append_left xs).cons r.head))
  rw [List.map_cons,eq,List.flatMap_cons,below,←List.append_assoc] at split
  exact ⟨tail,fun q h => source q (move.symm.subset (.tail _ h)),
    split.cons_inv.trans (List.perm_append_comm.append_right _),
    by rw [←eq]; exact (move.map Record.head).nodup_iff.mp once⟩

theorem Frontier.release (prior : Frontier a (r.head :: xs)) (shape : Original a r) :
    Frontier a (r.below ++ xs) := by
  obtain ⟨rs,source,bal,once⟩ := expose prior shape
  exact ⟨rs,source,bal,once.tail⟩

private theorem close {rs : List Record} (new : Original t r) (source : ∀ p ∈ rs, Original t p)
    (bal : Balance rs (r.below ++ xs)) (once : (r.head :: rs.map Record.head).Nodup) :
    Frontier t (r.head :: xs) := by
  refine ⟨r :: rs,?_,?_,once⟩
  · intro q h
    rcases List.mem_cons.mp h with rfl | earlier
    · exact new
    exact source q earlier
  unfold Balance at *
  rw [List.map_cons,List.flatMap_cons,List.cons_append,←List.append_assoc]
  exact (bal.trans (List.perm_append_comm.append_right _)).cons r.head

/-- An existing root can adopt the input handles immediately after
it. Every other record must still describe the same children. -/
theorem Frontier.adopt {q : Record} {ys : List Job} (prior : Frontier a (r.head :: (ys ++ xs)))
    (old : Original a r) (new : Original t q) (owner : q.head = r.head)
    (adds : (r.below ++ ys).Perm q.below)
    (keep : ∀ p, Original a p → p.head ≠ r.head → Original t p) :
    Frontier t (r.head :: xs) := by
  obtain ⟨rs,source,bal,once⟩ := expose prior old
  rw [←List.append_assoc] at bal
  rw [←owner]
  refine close new (fun p h => keep p (source p h) ?_) ?_ (by rwa [owner])
  · intro head
    exact (List.nodup_cons.mp once).1 (head ▸ List.mem_map_of_mem h)
  exact List.Perm.trans bal ((adds.append_right xs).append_right _)

/-- Close a new parent over precisely the pending roots that it uses. -/
theorem Frontier.pack (prior : Frontier a (r.below ++ xs)) (new : Original t r)
    (fresh : ∀ p, Original a p → p.head ≠ r.head)
    (keep : ∀ p, Original a p → Original t p) : Frontier t (r.head :: xs) := by
  obtain ⟨rs,source,bal,once⟩ := prior
  have unused : r.head ∉ rs.map Record.head := by
    intro hit
    obtain ⟨q,mem,head⟩ := List.mem_map.mp hit
    exact fresh q (source q mem) head
  exact close new (fun p h => keep p (source p h)) bal (List.nodup_cons.mpr ⟨unused,once⟩)

/-- Installing a fresh expression only needs stability of the old
records. The caller can change storage that no live handle uses. -/
theorem Frontier.expression (prior : Frontier a (uses t e.form ++ xs))
    (fresh : a.nodes.val[n.val]? = none) (stored : t.nodes.val[n.val]? = some e)
    (keep : ∀ p, Original a p → Original t p) : Frontier t (.row n :: xs) := by
  refine pack prior (.row stored) ?_ keep
  intro p valid head
  cases valid with
  | scope => cases head
  | row get =>
    cases head
    rw [fresh] at get
    contradiction

theorem Frontier.document {b} (front : Frontier a [.body b]) : Occurrences a b := front

end RustM4.SourceAdmission.SourceBranches.Expansion
