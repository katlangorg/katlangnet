import Proofs.M4.WiringEager
import Proofs.M4.Written
import Proofs.M4.HeadStorage

/-! The clause and its arm use the same body and list offsets.
For an ordinary definition the list is also the body's own head. -/

namespace RustM4.Configured.Absent.Wiring

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {g h v : graph.Graph} {i j : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph} {r : lower.Region}

def Clause (r : lower.Region) (g : graph.Graph) (c : raw.Clause) :=
  r.bodies.val + c.body.val < g.bodies.val.length ∧
  r.patterns.val + c.parameters.val < g.patterns.val.length

theorem Clause.later {c} (valid : Clause r g c) (more : Step g h) : Clause r h c :=
  ⟨valid.1.trans_le more.bodies,valid.2.trans_le more.lists⟩

theorem arm {c x} (ok : Clause r g c) (call : lower.Region.arm r c = .ok x) :
    x.body.val < g.bodies.val.length ∧ x.patterns.val < g.patterns.val.length := by
  have fit : RustM4.Fits r c :=
    ⟨ok.1.le.trans g.bodies.property,ok.2.le.trans g.patterns.property⟩
  obtain ⟨b,p,_⟩ := (arm_exact _ _ fit _).mp call
  rw [b,p]
  exact ok

theorem body {b : raw.Body} (ok : r.bodies.val + b.val < g.bodies.val.length)
    (call : lower.Region.body r b = .ok i) : i.val < g.bodies.val.length := by
  obtain ⟨_,again,atSlot⟩ := body_at r b (ok.le.trans g.bodies.property)
  cases Result.ok_injective (again.symm.trans call)
  rwa [atSlot]

private theorem append_arms {it : Iter raw.Clause} {xs} (rest : Rest it xs)
    (call : lower.Region.family_loop it r g i = .ok h)
    (valid : ∀ c ∈ xs, Clause r g c) : EagerStep g h := by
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
    have first := EagerStep.revise own {branch with kind := .Branch} (fun h => h) rfl fun ok =>
      ⟨ok.parent,by intro _ _ _;exact nofun,ok.signature,ok.arms⟩
    have active := (valid head (List.mem_cons_self ..)).later first.toStep
    have step := EagerStep.revise group {family with arms := list} (fun h => h) rfl (by
      intro ok
      refine ⟨ok.parent,ok.head,ok.signature,?_⟩
      intro x hit
      change x ∈ list.val at hit
      rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
      rcases hit with seen|rfl
      · exact ok.arms _ seen
      exact arm active place)
    have both := first.trans step
    exact both.trans (ih more call fun c mem => (valid _ (List.mem_cons_of_mem _ mem)).later both.toStep)

theorem EagerStep.family {text cs} (call : lower.Region.family r i cs text g = .ok h)
    (valid : ∀ c ∈ cs.branches.val, Clause r g c) : EagerStep g h := by
  unfold lower.Region.family at call
  obtain ⟨o,read,call⟩ := returned call
  cases o with
  | none => simp at call
  | some head =>
    have atHead : cs.branches.val[0]? = some head := by
      simpa [fetch] using read
    have ok := valid _ (List.mem_of_getElem? atHead)
    cases tag : cs.grouping <;> rw [tag] at call
    · obtain ⟨_,loc,call⟩ := returned call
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
        (ok.2.le.trans g.patterns.property)
      cases Result.ok_injective (again.symm.trans entry)
      have step := EagerStep.revise edit {old with
        kind := .Written,parameters := params,arms := list} (fun h => h) rfl (by
        intro before
        refine ⟨before.parent,by intro _ _ _;exact nofun,?_,?_⟩
        · change params.val < g.patterns.val.length
          rw [slotId]
          exact ok.2
        intro x hit
        change x ∈ list.val at hit
        rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
        rcases hit with seen|rfl
        · exact before.arms _ seen
        exact arm ok place)
      have inside := (body ok.1 loc).trans_le step.bodies
      exact (step.trans (.names _ names)).trans (EagerStep.declared stored inside)
    obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨_,rows,call⟩ := returned call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨made,inside⟩ := EagerStep.slot fresh (by intro _ _ _;exact nofun)
    have add := append_arms (rest_start _) rows fun c seen =>
      (valid c (by simpa only [deref_val] using seen)).later made.toStep
    have step := (made.trans add).trans (.names _ names)
    exact step.trans (EagerStep.declared stored (inside.trans_le add.bodies))

theorem Full.family {text cs} (call : lower.Region.family r i cs text g = .ok h)
    (valid : ∀ c ∈ cs.branches.val, Clause r g c) : Full g h :=
  (EagerStep.family call valid).toFull

theorem family {text cs} (call : lower.Region.family r i cs text g = .ok h)
    (valid : ∀ c ∈ cs.branches.val, Clause r g c) : Step g h :=
  (Full.family call valid).toStep

end RustM4.Configured.Absent.Wiring
