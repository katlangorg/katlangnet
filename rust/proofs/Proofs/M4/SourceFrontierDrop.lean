import Proofs.M4.SourceFrontier

/-! A recovered open can drop a whole argument list. To discard a
pending root, remove its record and discard its operands in turn.
This costs one distinct record at each step, even for an arbitrary
arena with unreachable cycles. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel SourceImage.Discovery SourceFormJobs

variable {a : raw.Tree} {xs ys : List Job}

theorem Frontier.discard (prior : Frontier a (ys ++ xs)) : Frontier a xs := by
  classical
  obtain ⟨rs,source,bal,once⟩ := prior
  generalize eq : rs.length = size
  induction size using Nat.strongRecOn generalizing ys rs with
  | ind size ih =>
    cases ys with
    | nil => exact ⟨rs,source,bal,once⟩
    | cons j ys =>
      unfold Balance at bal
      rw [List.cons_append,List.cons_append] at bal
      obtain ⟨r,mem,rfl⟩ := List.mem_map.mp (bal.symm.subset (List.mem_cons_self ..))
      let tail := rs.erase r
      have move : rs.Perm (r :: tail) := List.perm_cons_erase mem
      have count := move.length_eq
      rw [List.length_cons] at count
      have edges : (rs.flatMap Record.below).Perm ((r :: tail).flatMap Record.below) :=
        move.flatMap fun _ _ => .refl _
      have split := (move.map Record.head).symm.trans
        (bal.trans ((edges.append_left (ys ++ xs)).cons r.head))
      rw [List.map_cons,List.flatMap_cons,←List.append_assoc] at split
      have later : Balance tail ((r.below ++ ys) ++ xs) := by
        rw [List.append_assoc]
        exact split.cons_inv.trans (List.perm_append_comm.append_right _)
      exact ih tail.length (by omega) tail
        (fun p h => source p (move.symm.subset (.tail _ h))) later
        ((move.map Record.head).nodup_iff.mp once).tail rfl

theorem Frontier.receiver {n : raw.Node} {e : raw.Expr} {r x args fb}
    (prior : Frontier a (.row n :: xs)) (read : a.nodes.val[n.val]? = some e)
    (form : e.form = .Dot r x args fb) : Frontier a (.row r :: xs) := by
  have operands := prior.release (.row read)
  rw [form] at operands
  cases args with
  | none => exact operands
  | some k =>
    rw [uses,List.cons_append] at operands
    exact (operands.permute List.perm_middle.symm).discard

end RustM4.SourceAdmission.SourceBranches.Expansion
