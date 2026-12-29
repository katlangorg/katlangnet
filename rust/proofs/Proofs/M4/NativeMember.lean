import Proofs.M4.NativeLists

/-! A member changes just the owning namespace's property list.
The registered callable is always distinct from that namespace. -/

namespace RustM4.SourceImage.Allocation

open Aeneas.Std katlang_kernel Lowering

structure AddedTo (g h : graph.Graph) (owner : graph.Instance) (ms : List graph.Member) : Prop where
  words : Words.Embeds g.names h.names
  members : Keeps g.members.val h.members.val
  length : g.bodies.val.length ≤ h.bodies.val.length
  own : ∀ props, Native g owner .Namespace [] props →
    Native h owner .Namespace [] (props ++ ms)
  other : ∀ i kind args props, i ≠ owner → Native g i kind args props →
    Native h i kind args props

variable {g h t : graph.Graph} {k : Nat} {i owner : graph.Instance} {ms ns : List graph.Member}

theorem AddedTo.initial (s : Ready g h k) (owner : graph.Instance) :
    AddedTo g h owner [] :=
  ⟨s.holds.2.2.2.2.2.2.1,s.holds.2.1,s.length,
    fun _ a => by simpa using a.later s.holds,fun _ _ _ _ _ b => b.later s.holds⟩

theorem AddedTo.trans (a : AddedTo g h owner ms) (b : AddedTo h t owner ns) :
    AddedTo g t owner (ms ++ ns) :=
  ⟨a.words.trans b.words,a.members.trans b.members,a.length.trans b.length,
    fun props x => by rw [←List.append_assoc]; exact b.own _ (a.own props x),
    fun _ _ _ _ ne x => b.other _ _ _ _ ne (a.other _ _ _ _ ne x)⟩

theorem AddedTo.keeps (s : AddedTo g h owner ms) {w m body}
    (d : SourceImage.Declares g i w m body) : SourceImage.Declares h i w m body := by
  obtain ⟨key,read,atM⟩ := d
  exact ⟨key,s.words _ _ read,s.members _ _ atM⟩

theorem AddedTo.still (s : AddedTo g h owner ms) {x ids}
    (fact : Offers g i x ids) (ne : ids.2 ≠ owner) : Offers h i x ids :=
  ⟨s.keeps fact.1,s.other _ _ _ _ ne fact.2⟩

private theorem update {a m} {p : graph.Property} (read : g.bodies.val[owner.val]? = some a)
    (owns : p.owner = owner) (step : Lowering.Declares g h p m a) :
    AddedTo g h owner [m] := by
  subst owner
  obtain ⟨v,seen,eq⟩ := step.owner
  have words : h.names = g.names := by rw [step.frame]
  have patterns : h.patterns = g.patterns := by rw [step.frame]
  refine ⟨by rw [words];exact Words.Embeds.refl _,Keeps.append _ step.members,step.length.ge,
    ?_,?_⟩
  · rintro props ⟨b,ps,atBody,rest⟩
    cases Option.some.inj (read.symm.trans atBody)
    obtain ⟨k,par,unit,assignment,pending,properties,opens,out,arms,params,xs,raw,placed⟩ := rest
    refine ⟨_,ps,seen,k,par,unit,assignment,pending,eq.trans (by rw [properties]),
      opens,out,arms,by rw [patterns];exact params,xs,?_,placed⟩
    have same : Formal h = Formal g := by unfold Formal;rw [words]
    rwa [same]
  · rintro j kind args props ne ⟨b,ps,atBody,k,par,unit,assignment,pending,properties,opens,
      out,arms,params,xs,raw,placed⟩
    refine ⟨b,ps,(step.other _ ne).trans atBody,k,par,unit,assignment,pending,properties,
      opens,out,arms,by rw [patterns];exact params,xs,?_,placed⟩
    have same : Formal h = Formal g := by unfold Formal;rw [words]
    rwa [same]

theorem Ready.published {base : graph.Graph} {key : graph.Name} {w}
    (s : Ready base g (1+k)) (top : Owner base g owner)
    (label : Words.Spells g.names key (.text w)) (body : graph.Instance) :
    ∃ m h, prelude.member g owner key body = .ok (m,h) ∧ Ready base h k ∧
      AddedTo g h owner [m] ∧ SourceImage.Declares h owner w m body := by
  obtain ⟨m,h,call,done,_⟩ := s.publish top key body
  let p : graph.Property := ⟨owner,key,none,body,true,none⟩
  have pos : p.owner.val < g.bodies.val.length := top.valid
  have atOwner := List.getElem?_eq_getElem pos
  have space : g.members.val.length < Usize.max := by have := s.room.space.members;omega
  obtain ⟨j,u,run,added⟩ := declare (p := p) atOwner space
    ((s.room.counted _ _ atOwner).trans_lt space)
  have actual : graph.Graph.declare g p = .ok (m,h) := call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (actual.symm.trans run))
  have delta := update atOwner rfl added
  exact ⟨_,_,call,done,delta,key,delta.words _ _ label,(one_property added).1⟩

end RustM4.SourceImage.Allocation
