import Proofs.M4.SourceFamilyCount
import Proofs.M4.SourceProjectionCount
import Proofs.M4.AllMembers

/-! Follow the actual step and continuation of the declaration loop.
The prefix can edit headers of later owners. It preserves their
property vectors and all the records in its own fresh interval. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel SourceImage.Discovery Lowering SourceDeclaredJobs RustM2

variable {g h : graph.Graph} {r : lower.Region} {cut left : Nat}
  {t : Slice U16} {tree : raw.Tree} {owner : graph.Instance}

theorem declaration {p : raw.Declaration} {ms : List graph.Member}
    (empty : Ownership.containsRows g 0#usize []) (low : owner.val < cut)
    (bound : cut ≤ g.bodies.val.length) (start : Prepared g (cost tree p + left))
    (valid : ValidMember r t tree cut p) (fresh : Fresh g (writes r tree p))
    (step : Lowering.Entered r t tree owner p g h ms left) :
    Pass cut r g h (declared tree [p]) ms := by
  cases valid with
  | single _ _ =>
    have moved := later step.growth low (by simp [writes])
    cases step.members with
    | cons direct tail =>
      cases tail
      cases direct with
      | property read _ pos => exact Pass.property moved read pos
  | family lookup front word one fits =>
    simp only [writes,lookup] at fresh
    exact grouped empty low bound lookup front word one fits fresh start step
  | assignment => exact assignment empty low bound step

theorem carries_zero (old : Ownership.containsRows g 0#usize [])
    (keep : Retains g h) : Ownership.containsRows h 0#usize [] := by
  obtain ⟨v,read,eq⟩ := old
  exact ⟨v,keep.rows _ _ read,eq⟩

theorem declarations {it : Iter raw.Declaration} {ds}
    (tail : Rest it ds) (valid : ∀ p ∈ ds, ValidMember r t tree cut p)
    (empty : Ownership.containsRows g 0#usize []) (low : owner.val < cut)
    (bound : cut ≤ g.bodies.val.length) (start : Prepared g (demand tree ds + left))
    (fresh : Fresh g (edits r tree ds)) (disjoint : (edits r tree ds).Nodup)
    (run : lower.Region.members_loop it r owner t tree g = .ok h) :
    ∃ ms, Added g h owner ms (edits r tree ds) left ∧
      Pass cut r g h (declared tree ds) ms := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨[],Added.refl (by simpa [demand] using start) _,Pass.empty _ _ _⟩
  | cons p ps ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    have load : demand tree (p::ps) = cost tree p + demand tree ps := by simp [demand]
    have split' : edits r tree (p::ps) = writes r tree p ++ edits r tree ps := by simp [edits]
    rw [load,Nat.add_assoc] at start
    rw [split'] at fresh disjoint ⊢
    obtain ⟨a,prior,done⟩ := enter (valid p (by simp)) bound start
      (low.trans_le bound) fresh.split.1
    have first := declaration empty low bound start (valid p (by simp)) fresh.split.1 done
    have free := fresh.remaining done.growth.steady disjoint
    rw [done.step it j get] at run
    obtain ⟨ms,more,after⟩ := ih rest (fun _ m => valid _ (List.mem_cons_of_mem _ m))
      (carries_zero empty done.growth.grows) (bound.trans done.growth.grows.length)
      done.growth.after free (List.nodup_append.mp disjoint).2.1 run
    refine ⟨_,done.growth.trans more,?_⟩
    simpa [declared] using first.join after

end RustM4.SourceAdmission.SourceBranches.Expansion
