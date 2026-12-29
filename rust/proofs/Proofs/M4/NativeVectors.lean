import Proofs.M4.NativeStorage

/-! A native signature allocates one body and one pattern vector.
Publishing a declaration costs one member, even when two spellings
share a single callable. -/

namespace RustM4.SourceImage.Allocation

open Aeneas.Std katlang_kernel Lowering RustM2

variable {base g : graph.Graph} {n : Nat} {owner : graph.Instance}

theorem Ready.publish (s : Ready base g (1+n)) (which : Owner base g owner)
    (key : graph.Name) (body : graph.Instance) :
    ∃ m h, prelude.member g owner key body = .ok (m,h) ∧ Ready base h n ∧
      g.bodies.val.length ≤ h.bodies.val.length := by
  let p : graph.Property := ⟨owner,key,none,body,true,none⟩
  have pos : p.owner.val < g.bodies.val.length := which.valid
  obtain ⟨m,h,run,added⟩ := s.room.published p pos
  have read := List.getElem?_eq_getElem pos
  have space : g.members.val.length < Usize.max := by have := s.room.space.members;omega
  obtain ⟨j,u,call,record⟩ := declare (p := p) read space
    ((s.room.counted _ _ read).trans_lt space)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans call))
  refine ⟨_,_,run,s.grow added.after added.grows (by rw [record.frame]) ?_,added.grows.length⟩
  intro i x old
  have lt := (List.getElem?_eq_some_iff.mp old).choose
  obtain ⟨id,rfl⟩ := address (lt.trans_le base.bodies.property)
  have ne : id ≠ p.owner := by
    intro eq
    have same : id = owner := eq
    exact (Nat.not_lt_of_le which.fresh) (same ▸ lt)
  rw [record.other _ ne]
  exact s.holds.2.2.1 _ _ old

theorem Ready.sign (s : Ready base g (1+(1+n))) (contract : graph.Contract)
    (v : Vec graph.Pattern) :
    ∃ body h, (do
      let (i,a) ← graph.Graph.slot g (.Native contract)
      let (ps,b) ← graph.Graph.signature a v
      let (entry,change) ← graph.Graph.edit b i
      Result.ok (i,change {entry with parameters := ps})) = .ok (body,h) ∧
      Ready base h n ∧ g.bodies.val.length ≤ h.bodies.val.length := by
  obtain ⟨i,a,run,added,pos,first⟩ := s.room.newBody (.Native contract) 0#usize
  obtain ⟨ps,b,call,more,_,_⟩ := added.after.pattern v 0#usize
  obtain ⟨items,slotRun,e⟩ := slot g (.Native contract)
    (by have := s.room.space.bodies;omega)
  have arena := (Prod.mk.inj (Result.ok_injective (slotRun.symm.trans run))).2
  obtain ⟨j,_,u,raw,_,_,frame,_⟩ := Heads.formal a v
    (by have := added.after.space.patterns;omega)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (call.symm.trans raw))
  have same : b.bodies = a.bodies := by rw [frame]
  have atSlot : b.bodies.val[i.val]? = some (unused g.next_identity (.Native contract)) :=
    by rw [same];exact first
  let body := {unused g.next_identity (.Native contract) with parameters := ps}
  have filled := (added.trans more).filled pos.ge body rfl
  have earlier : Keeps g.bodies.val a.bodies.val := by
    rw [← arena]
    exact Keeps.append _ e
  refine ⟨i,put b i body,by simp only [run,bind_tc_ok,call,edit atSlot,body],
    s.grow filled.after filled.grows ?_ ?_,filled.grows.length⟩
  · change b.levels = g.levels
    rw [frame,← arena]
    rfl
  · intro j x old
    have oldG := s.holds.2.2.1 j x old
    have lt := (List.getElem?_eq_some_iff.mp oldG).choose
    obtain ⟨id,rfl⟩ := address (lt.trans_le g.bodies.property)
    have ne : id ≠ i := by intro eq;subst id;omega
    rw [put_other _ ne,same]
    exact earlier _ _ oldG

end RustM4.SourceImage.Allocation
