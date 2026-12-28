import Proofs.M4.FamilySlot

/-! A conditional reserves a new identity once, regardless of the
number of arms. Every body it marks was allocated before that reservation. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel RustM2

variable {r : lower.Region} {g : graph.Graph} {group : raw.Clauses}
  {t : Slice U16} {owner : graph.Instance} {head : raw.Clause}

private theorem priorMark {v : Vec graph.Algorithm} {cs u}
    (eq : v.val = g.bodies.val ++ [unused g.next_identity .Family])
    (all : Assembled r (reserved g v) (alloc.vec.Vec.len g.bodies)
      (unused g.next_identity .Family) cs u) (i : graph.Instance) (a : graph.Algorithm)
    (read : g.bodies.val[i.val]? = some a) :
    u.bodies.val[i.val]? = some (mark r cs i a) := by
  have lt := (List.getElem?_eq_some_iff.mp read).choose
  have seen : (reserved g v).bodies.val[i.val]? = some a := by
    change v.val[i.val]? = some a
    rwa [eq,List.getElem?_append_left lt]
  exact all.prior _ _ seen (by simp [UScalar.eq_equiv];omega)

private theorem priorFields (r : lower.Region) (cs : List raw.Clause)
    (i : graph.Instance) (a : graph.Algorithm) : Retained a (mark r cs i a) := by
  unfold mark
  split
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ m => m⟩
  exact Retained.refl _

theorem clauses {cs} (tag : group.grouping = .Conditional)
    (front : group.branches.val = head::cs) (count : Counted g)
    (fits : Addresses r g.bodies.val.length group.branches.val)
    (space : g.bodies.val.length < Usize.max) (ids : g.next_identity.val < Usize.max) :
    ∃ id u, Staged r t g u owner group head id := by
  let id := alloc.vec.Vec.len g.bodies
  let a := unused g.next_identity .Family
  obtain ⟨v,push,eq⟩ := slot g .Family space
  have start : (reserved g v).bodies.val[id.val]? = some a := at_end eq
  have fit : Addresses r id.val group.branches.val := fits
  obtain ⟨u,run,all⟩ := assemble (iterates group.branches) start fit (by simp [a,unused])
  obtain ⟨w,arms,root,same,agree⟩ := all.root
  have shape : w.val = arms := by simpa [a,unused] using same
  have length : u.bodies.val.length = g.bodies.val.length + 1 := by
    rw [all.size]
    simp [reserved,eq]
  have frame := all.frame
  have stored : u.members = g.members := by rw [frame];rfl
  have prior := priorMark eq all
  refine ⟨id,u,?_,?_,by rw [tag];exact length,?_,stored,by rw [frame];rfl,by rw [frame];exact ⟨rfl,rfl,rfl⟩,?_,?_,?_,?_,?_⟩
  · refine ⟨by rw [frame];exact Words.Embeds.refl _,by rw [frame];exact Keeps.refl _,
      by rw [frame];exact Keeps.refl _,by rw [frame];exact Keeps.refl _,
      by rw [frame];exact Keeps.refl _,by rw [frame];exact Keeps.refl _,by omega,?_⟩
    exact fun i x read => ⟨_,prior i x read,priorFields _ _ _ _⟩
  · intro i x read absent
    have found := prior i x read
    rw [mark,ite_eq_right absent] at found
    exact ⟨x,found,SameHead.refl _⟩
  · rw [frame,tag]
    exact RustM3.Layout.inc_val _ ids
  · intro i x read
    rw [stored]
    by_cases earlier : i.val < g.bodies.val.length
    · have old := List.getElem?_eq_getElem earlier
      have got := prior i _ old
      cases Option.some.inj (read.symm.trans got)
      have bound := count i _ old
      unfold mark
      split <;> exact bound
    have bound := (List.getElem?_eq_some_iff.mp read).choose
    have here : i = id := by apply UScalar.eq_of_val_eq;change i.val = g.bodies.val.length;omega
    subst i
    cases Option.some.inj (read.symm.trans root)
    simp [a,unused]
  · intro i x read
    exact ⟨_,prior i x read,by unfold mark;split <;> simp⟩
  · refine ⟨_,root,?_⟩
    unfold Arms
    rw [tag]
    refine ⟨?_,rfl,rfl,?_⟩
    · change List.Forall₂ _ _ w.val
      rwa [shape]
    · change ∀ x ∈ w.val, x.body ≠ id
      rw [shape]
      exact outside fit agree
  · intro _ i member
    have hit := member
    obtain ⟨c,mem,rfl⟩ := List.mem_map.mp hit
    have bound := (fits c mem).1
    obtain ⟨j,atJ⟩ := address (bound.trans_le g.bodies.property)
    have inRange : j.val < g.bodies.val.length := by rwa [atJ]
    have found := prior j _ (List.getElem?_eq_getElem inRange)
    have belongs : j.val ∈ targets r group.branches.val := by rwa [atJ]
    rw [mark,ite_eq_left belongs] at found
    rw [←atJ]
    exact ⟨_,found,rfl⟩
  · intro n y m z word declared
    rw [lower.Region.family,firstClause front,bind_ok]
    simp [tag,push,core.slice.Slice.iter,lower.Region.locate,Heads.atSite]
    simp [id] at run
    rw [run,bind_ok,word,bind_ok]
    simp
    simp [id,named] at declared
    rw [declared,bind_ok]
    rfl

end RustM4.Lowering
