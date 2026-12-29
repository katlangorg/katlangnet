import Proofs.M4.NativeMember

/-! Public members form an ordered prefix of their namespace. A later
entry may reuse an argument spelling but never the previous body's ID. -/

namespace RustM4.SourceImage.Allocation

open Aeneas.Std katlang_kernel

abbrev Choice := graph.Member × graph.Instance

structure Fresh (g h : graph.Graph) (ids : List graph.Instance) : Prop where
  unique : ids.Nodup
  inside : ∀ i ∈ ids, g.bodies.val.length ≤ i.val ∧ i.val < h.bodies.val.length

structure Series (g h : graph.Graph) (owner : graph.Instance) (es : List Entry)
    (ids : List Choice) : Prop where
  delta : AddedTo g h owner (ids.map Prod.fst)
  present : List.Forall₂ (Offers h owner) es ids
  distinct : Fresh g h (ids.map Prod.snd)

variable {g h t : graph.Graph} {i owner : graph.Instance} {m : graph.Member}
  {es : List Entry} {ids : List Choice}

theorem visible {a} (pub : Offers h owner a (m,i)) : i.val < h.bodies.val.length := by
  obtain ⟨_,_,read,_⟩ := pub.2
  exact (List.getElem?_eq_some_iff.mp read).choose

theorem Fresh.cons {xs : List graph.Instance} (tail : Fresh h t xs) (pos : i.val = g.bodies.val.length)
    (lt : i.val < h.bodies.val.length) (more : h.bodies.val.length ≤ t.bodies.val.length) :
    Fresh g t (i::xs) := by
  refine ⟨List.nodup_cons.mpr ⟨fun hit => ?_,tail.unique⟩,?_⟩
  · exact (Nat.not_lt_of_le (tail.inside i hit).1) lt
  · intro j hit
    rcases List.mem_cons.mp hit with rfl | past
    · exact ⟨pos.ge,lt.trans_le more⟩
    obtain ⟨low,high⟩ := tail.inside _ past
    exact ⟨by omega,high⟩

theorem Series.empty {n : Nat} (g : graph.Graph) (owner : graph.Instance)
    (ready : Lowering.Prepared g n) : Series g g owner [] [] :=
  ⟨AddedTo.initial (Ready.initial ready) owner,.nil,⟨by simp,by simp⟩⟩

theorem Series.cons {a} (pos : i.val = g.bodies.val.length)
    (top : owner.val < g.bodies.val.length)
    (step : AddedTo g h owner [m]) (offered : Offers h owner a (m,i))
    (rest : Series h t owner es ids) :
    Series g t owner (a::es) ((m,i)::ids) := by
  have ne : i ≠ owner := by intro eq;subst i;omega
  exact ⟨step.trans rest.delta,.cons (rest.delta.still offered ne) rest.present,
    rest.distinct.cons pos (visible offered) rest.delta.length⟩

end RustM4.SourceImage.Allocation
