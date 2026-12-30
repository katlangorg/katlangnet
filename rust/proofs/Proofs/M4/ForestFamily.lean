import Proofs.M4.ForestCore

/-! A selected source header can be used repeatedly, as both the
ordinary body's parameter list and an arm. Installing another branch
does not make it the child of a pattern. -/

namespace RustM4.Configured.Absent.Forest

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {g h v : graph.Graph} {i : graph.Instance} {r : lower.Region}

def Clause (r : lower.Region) (g : graph.Graph) (c : raw.Clause) :=
  Clear g (r.patterns.val + c.parameters.val)

theorem Clause.later {c} (valid : Clause r g c) (safe : Safe g) (more : Step g h) :
    Clause r h c := more.carry safe valid

private theorem arm {c x} (ok : Clause r g c) (call : lower.Region.arm r c = .ok x) :
    Clear g x.patterns.val := by
  rw [lower.Region.arm] at call
  obtain ⟨position,entry,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨id,again,slotId⟩ := Heads.signature_at r c.parameters
    (ok.1.le.trans g.patterns.property)
  cases Result.ok_injective (entry.symm.trans again)
  change Clear g position.val
  rw [slotId]
  exact ok

private theorem append_arms {it : Iter raw.Clause} {xs} (rest : Rest it xs)
    (call : lower.Region.family_loop it r g i = .ok h)
    (safe : Safe g) (valid : ∀ c ∈ xs, Clause r g c) : Step g h := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.family_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons head tail ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.family_loop,get,bind_ok] at call
    obtain ⟨_,place,call⟩ := returned call
    obtain ⟨⟨branch,_⟩,own,call⟩ := returned call
    obtain ⟨⟨family,_⟩,group,call⟩ := returned call
    obtain ⟨list,push,call⟩ := returned call
    have first := Step.revise own {branch with kind := .Branch} fun ok =>
      ⟨ok.head,ok.arms⟩
    have active := (valid head (List.mem_cons_self ..)).later safe first
    have step := Step.revise group {family with arms := list} (by
      intro ok
      refine ⟨ok.head,?_⟩
      intro x hit
      change x ∈ list.val at hit
      rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
      rcases hit with seen|rfl
      · exact ok.arms _ seen
      exact arm active place)
    have both := first.trans step
    exact both.trans (ih more call (both.keeps safe) fun c mem => (valid _ (List.mem_cons_of_mem _ mem)).later safe both)

theorem Step.family {text cs} (call : lower.Region.family r i cs text g = .ok h)
    (safe : Safe g) (valid : ∀ c ∈ cs.branches.val, Clause r g c) : Step g h := by
  unfold lower.Region.family at call
  obtain ⟨o,read,call⟩ := returned call
  cases o with
  | none => simp at call
  | some head =>
    have atHead : cs.branches.val[0]? = some head := by
      simpa [fetch] using read
    have ok := valid _ (List.mem_of_getElem? atHead)
    cases tag : cs.grouping <;> rw [tag] at call
    · obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨old,_⟩,edit,call⟩ := returned call
      obtain ⟨params,entry,call⟩ := returned call
      obtain ⟨_,place,call⟩ := returned call
      obtain ⟨list,push,call⟩ := returned call
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      cases Result.ok_injective call
      obtain ⟨_,again,slotId⟩ := Heads.signature_at r head.parameters
        (ok.1.le.trans g.patterns.property)
      cases Result.ok_injective (again.symm.trans entry)
      have step := Step.revise edit {old with
        kind := .Written,parameters := params,arms := list} (by
        intro before
        refine ⟨?_,?_⟩
        · change Clear g params.val
          rw [slotId]
          exact ok
        intro x hit
        change x ∈ list.val at hit
        rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
        rcases hit with seen|rfl
        · exact before.arms _ seen
        exact arm ok place)
      exact (step.trans (.names _ names)).trans (Step.declared stored)
    obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨_,rows,call⟩ := returned call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    cases Result.ok_injective call
    have made := Step.slot fresh
    have add := append_arms (rest_start _) rows (made.keeps safe) fun c seen =>
      (valid c (by simpa only [deref_val] using seen)).later safe made
    have step := (made.trans add).trans (.names _ names)
    exact step.trans (Step.declared stored)

end RustM4.Configured.Absent.Forest
