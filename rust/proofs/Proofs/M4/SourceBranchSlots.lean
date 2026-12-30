import Proofs.M4.SourceBranchQueue
import Proofs.M4.ListedMembers
import Proofs.M4.Lowering

/-! A later ordinary group writes a Written head, not a branch. Keep
each new family's targets out of the remaining writes. Declaration
ordering and the target disjointness in the lowering budget give the
required separation even across different owners. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel Lowering RustM2

/-- Only families allocated by this document need a new proof. A
previous document is protected by the earlier prefix relation. -/
def Tracked (g : graph.Graph) (first : Nat) (later : List Nat) : Prop :=
  ∀ (i : graph.Instance) a, first ≤ i.val → g.bodies.val[i.val]? = some a →
    a.kind = .Family → ∀ arm ∈ a.arms.val,
      arm.body.val ∉ later ∧ Stored g arm.body

variable {g h : graph.Graph} {first : Nat} {later : List Nat}
  {i : graph.Instance} {a : graph.Algorithm} {back : graph.Algorithm → graph.Graph}

theorem Tracked.names (ok : Tracked g first later) (n) :
    Tracked {g with names := n} first later := ok

theorem Tracked.move (ok : Tracked g first later)
    (keep : ∀ (j : graph.Instance) b, g.bodies.val[j.val]? = some b →
      ∃ c, h.bodies.val[j.val]? = some c ∧ c.kind = b.kind ∧ c.arms = b.arms)
    (new : ∀ (j : graph.Instance) c, g.bodies.val.length ≤ j.val →
      h.bodies.val[j.val]? = some c → c.kind ≠ .Family) : Tracked h first later := by
  intro j c low atJ family arm hit
  by_cases prior : j.val < g.bodies.val.length
  · have old := List.getElem?_eq_getElem prior
    obtain ⟨b,read,kind,arms⟩ := keep j _ old
    cases Option.some.inj (read.symm.trans atJ)
    rw [arms] at hit
    obtain ⟨away,u,seen,tag⟩ := ok j _ low old (kind.symm.trans family) arm hit
    obtain ⟨v,get,asBefore,_⟩ := keep arm.body u seen
    exact ⟨away,v,get,asBefore.trans tag⟩
  exact (new j c (Nat.le_of_not_gt prior) atJ family).elim

theorem Tracked.edit (ok : Tracked g first later)
    (call : graph.Graph.edit g i = .ok (a,back)) (v : graph.Algorithm)
    (kind : v.kind = a.kind) (arms : v.arms = a.arms) :
    Tracked (back v) first later := by
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  apply ok.move
  · intro j b get
    by_cases same : j = i
    · subst j
      cases Option.some.inj (read.symm.trans get)
      exact ⟨v,put_self read v,kind,arms⟩
    exact ⟨b,(put_other g same v).trans get,rfl,rfl⟩
  intro j c high get
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  rw [put_length] at lt
  exact (Nat.not_lt_of_ge high lt).elim

theorem Tracked.declare {p m} (ok : Tracked g first later)
    (call : graph.Graph.declare g p = .ok (m,h)) : Tracked h first later := by
  unfold graph.Graph.declare at call
  obtain ⟨u,_,call⟩ := returned call
  obtain ⟨⟨b,_⟩,atId,call⟩ := returned call
  obtain ⟨v,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have old : Tracked {g with members := u} first later := ok
  exact old.edit atId {b with properties := v} rfl rfl

theorem Tracked.ordinary {targets : List Nat} (ok : Tracked g first (targets ++ later))
    (call : graph.Graph.edit g i = .ok (a,back)) (v : graph.Algorithm)
    (here : i.val ∈ targets) (kind : v.kind = .Written) :
    Tracked (back v) first later := by
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  intro j b low get family arm hit
  by_cases same : j = i
  · subst j
    cases Option.some.inj ((put_self read v).symm.trans get)
    cases kind.symm.trans family
  rw [put_other _ same] at get
  obtain ⟨away,w,atArm,branch⟩ := ok j b low get family arm hit
  have diff : arm.body ≠ i := by
    intro eq
    exact away (List.mem_append_left _ (eq.symm ▸ here))
  exact ⟨fun mem => away (List.mem_append_right _ mem),w,
    (put_other _ diff v).trans atArm,branch⟩

end RustM4.SourceAdmission.SourceBranches
