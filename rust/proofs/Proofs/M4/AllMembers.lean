import Proofs.M4.Assignment

/-! Composition within a single declaration list. A future target
has not yet been touched. A prior member has already been published.
The two facts allow the inductions to proceed in opposite directions. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel RustM2 CoreView

variable {g : graph.Graph} {r : lower.Region} {t : Slice U16}
  {tree : raw.Tree} {owner : graph.Instance} {left bound : Nat}

theorem declarationList {it : Iter raw.Declaration} {ds}
    (tail : Rest it ds) (valid : ∀ p ∈ ds, ValidMember r t tree bound p)
    (inside : bound ≤ g.bodies.val.length) (start : Prepared g (demand tree ds + left))
    (ownerAt : owner.val < g.bodies.val.length)
    (fresh : Fresh g (edits r tree ds)) (disjoint : (edits r tree ds).Nodup) :
    ∃ h ms, lower.Region.members_loop it r owner t tree g = .ok h ∧
      Added g h owner ms (edits r tree ds) left ∧ Declarations r t tree h owner ds ms := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted tail,bind_ok]
    exact ⟨g,[],rfl,Added.refl (by simpa [demand] using start) _,.nil⟩
  | cons p ps ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    have load : demand tree (p::ps) = cost tree p + demand tree ps := by simp [demand]
    have split' : edits r tree (p::ps) = writes r tree p ++ edits r tree ps := by simp [edits]
    rw [load,Nat.add_assoc] at start
    rw [split'] at fresh disjoint ⊢
    obtain ⟨a,prior,done⟩ := enter (valid p (by simp)) inside start ownerAt fresh.split.1
    have cells := done.growth.grows.length
    have free := fresh.remaining done.growth.steady disjoint
    obtain ⟨h,ms,run,added,ds⟩ := ih rest (fun _ m => valid _ (List.mem_cons_of_mem _ m))
      (inside.trans cells) done.growth.after (ownerAt.trans_le cells) free
      (List.nodup_append.mp disjoint).2.1
    have head := done.members.later added.grows (free.classified added.steady)
    exact ⟨h,prior++ms,(done.step it j get).trans run,done.growth.trans added,head.join ds⟩

/-- States the information needed from old body headers without
assuming anything about the number or shape of their children. -/
def Blank (g : graph.Graph) (first count : Nat) : Prop :=
  ∀ (i : graph.Instance), first ≤ i.val → i.val < first+count →
    ∃ a, g.bodies.val[i.val]? = some a ∧ a.properties.val = []

def OwnerList (r : lower.Region) (t : Slice U16) (tree : raw.Tree) (h : graph.Graph)
    (i : graph.Instance) (s : raw.Scope) : Prop :=
  ∃ b, h.bodies.val[i.val]? = some b ∧ Declarations r t tree h i s.declarations.val b.properties.val

theorem OwnerList.later {i s h} (old : OwnerList r t tree g i s) (keep : Retains g h)
    (stable : Classified g h)
    (same : ∀ a, g.bodies.val[i.val]? = some a → ∃ b, h.bodies.val[i.val]? = some b ∧
      b.properties.val = a.properties.val) : OwnerList r t tree h i s := by
  obtain ⟨a,read,rel⟩ := old
  obtain ⟨b,seen,eq⟩ := same a read
  exact ⟨b,seen,by rw [eq];exact rel.later keep stable⟩

theorem ownerList {s : raw.Scope}
    (valid : ∀ p ∈ s.declarations.val, ValidMember r t tree bound p)
    (inside : bound ≤ g.bodies.val.length)
    (start : Prepared g (demand tree s.declarations.val + left))
    (empty : ∃ a, g.bodies.val[owner.val]? = some a ∧ a.properties.val = [])
    (fresh : Fresh g (edits r tree s.declarations.val))
    (disjoint : (edits r tree s.declarations.val).Nodup) :
    ∃ h ms, lower.Region.members r owner s t tree g = .ok h ∧
      Added g h owner ms (edits r tree s.declarations.val) left ∧ OwnerList r t tree h owner s := by
  obtain ⟨a,read,unused'⟩ := empty
  obtain ⟨h,ms,run,added,stored⟩ := declarationList (iterates s.declarations) valid inside start
    (owner := owner) (List.getElem?_eq_some_iff.mp read).choose fresh disjoint
  obtain ⟨b,seen,eq⟩ := added.order owner a read
  simp [unused'] at eq
  exact ⟨h,ms,by simpa only [lower.Region.members,core.slice.Slice.iter,bind_ok] using run,
    added,b,seen,by rw [eq];exact stored⟩

end RustM4.Lowering
