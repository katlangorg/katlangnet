import Proofs.M4.SourceHolderSites
import Proofs.M4.FlagWrites

/-! A flag update does not move an assignment. A splice can erase
a writer or redirect a block, but its destination is the unassigned
root of an installed document. -/

namespace RustM4.SourceAdmission.SourceBranches.Placement

open Aeneas.Std katlang_kernel SourceImage
open Access.Placement (Holder Writer Authors)

variable {g h : graph.Graph} {i : graph.Instance}

def AtRoot (g : graph.Graph) (root : Option graph.Instance) :=
  ∀ j, root = some j → j.val < g.bodies.val.length ∧ ¬Holder g j.val

structure Located (g : graph.Graph) (root : Option graph.Instance) : Prop where
  sites : Sites g
  entry : AtRoot g root

variable {root : Option graph.Instance}

private theorem Located.transfer (prior : Located g root)
    (len : g.bodies.val.length ≤ h.bodies.val.length)
    (back : ∀ k, Holder h k → Holder g k)
    (kept : ∀ k p, Writer h k p → Writer g k p)
    (arms : ∀ a ∈ h.bodies.val, ∃ b ∈ g.bodies.val, a.arms = b.arms)
    (same : h.nodes = g.nodes) : Located h root := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro k p writer
    obtain ⟨bound,safe,uniq⟩ := prior.sites.authors k p (kept _ _ writer)
    exact ⟨bound.trans_le len,fun held => safe (back _ held),fun q hit => uniq _ (kept k q hit)⟩
  · intro a hit b mem
    obtain ⟨old,seen,eq⟩ := arms a hit
    rw [eq] at mem
    exact fun held => prior.sites.arms old seen b mem (back _ held)
  · rw [same]
    intro e mem j term
    exact fun held => prior.sites.blocks e mem j term (back _ held)
  intro j eq
  obtain ⟨bound,safe⟩ := prior.entry j eq
  exact ⟨bound.trans_le len,fun held => safe (back _ held)⟩

theorem Located.mark {unit} (prior : Located g root) (edit : Marked g h i unit) :
    Located h root := by
  obtain ⟨a,bs,read,rfl,set⟩ := edit
  have back : ∀ k, Holder {g with bodies := bs} k → Holder g k := by
    intro k held
    unfold Holder at held ⊢
    simp only [set] at held
    by_cases same : i.val = k
    · subst k
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose] at held
      rw [read]
      cases unit <;> exact held
    rwa [List.getElem?_set_ne same] at held
  refine prior.transfer (by simp [set]) back (fun k _ w => ⟨back k w.1,w.2⟩) ?_ rfl
  intro b hit
  change b ∈ bs.val at hit
  rw [set] at hit
  rcases List.mem_or_eq_of_mem_set hit with old|rfl
  · exact ⟨b,old,rfl⟩
  exact ⟨a,List.mem_of_getElem? read,by cases unit <;> rfl⟩

theorem Located.flags {ps} (prior : Located g root) (marks : SourceImage.Flags g ps h) :
    Located h root := by
  induction marks with
  | none => exact prior
  | next edit _ ih => exact ih (prior.mark edit)

theorem Located.splice {n holder} (prior : Located g root)
    (free : ¬Holder g i.val) (edit : Replacement g h n holder i) : Located h root := by
  cases holder with
  | none =>
    obtain ⟨a,xs,_,rfl,set⟩ := edit
    refine ⟨⟨prior.sites.authors,prior.sites.arms,?_⟩,prior.entry⟩
    intro e hit j term
    change e ∈ xs.val at hit
    rw [set] at hit
    rcases List.mem_or_eq_of_mem_set hit with old|rfl
    · exact prior.sites.blocks e old j term
    cases term
    exact free
  | some m =>
    obtain ⟨p,ms,_,rfl,set⟩ := edit
    suffices back : ∀ k q, Writer {g with members := ms} k q → Writer g k q from
      prior.transfer le_rfl (fun _ held => held) back (fun a mem => ⟨a,mem,rfl⟩) rfl
    rintro k q ⟨held,b,hit,body,owner⟩
    change b ∈ ms.val at hit
    rw [set] at hit
    rcases List.mem_or_eq_of_mem_set hit with old|rfl
    · exact ⟨held,b,old,body,owner⟩
    change i.val = k at body
    subst k
    exact (free held).elim

end RustM4.SourceAdmission.SourceBranches.Placement
