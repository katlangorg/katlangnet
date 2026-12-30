import Proofs.M4.HostChasePublish

/-! The temporary index belongs to this chase. An address in that
index is identified by the body and its coded lexical path, exactly
the two fields of a place. -/

namespace RustM4.HostRules.Allowance

open Aeneas.Std katlang_kernel RustM2 Ownership

abbrev TrailVec := alloc.vec.Vec Location

structure Index (c : Chains) (path : TrailVec) (tab : scope.Index Unit) (seen : List Place) : Prop where
  good : Aligned tab
  size : tab.entries.val.length = path.val.length
  listed : ∀ i k, Entry tab i k () ↔ ∃ l ∈ path.val, l.id = i ∧ l.context = k
  pairs : Pairs c.slots.val path.val seen

variable {c d : Chains} {path : TrailVec} {tab : scope.Index Unit} {seen : List Place}
    {i : graph.Instance} {k : Usize} {p : Path}

theorem Index.contains (index : Index c path tab seen) (ok : Contexts c)
    (code : Coded c.slots.val k p) :
    (∃ x, Entry tab i k x) ↔ (⟨i,p⟩ : Place) ∈ seen := by
  constructor
  · rintro ⟨_,hit⟩
    obtain ⟨l,inl,rfl,rfl⟩ := (index.listed _ _).mp hit
    obtain ⟨⟨j,q⟩,iny,same,read⟩ := index.pairs.back inl
    change l.id = j at same
    change Coded c.slots.val l.context q at read
    subst j
    cases read.same code
    exact iny
  intro mem
  obtain ⟨l,inl,same,read⟩ := index.pairs.forth mem
  exact ⟨(),(index.listed _ _).mpr ⟨l,inl,same,ok.number read code⟩⟩

theorem Index.push (index : Index c path tab seen)
    (code : Coded c.slots.val k p) (capacity : path.val.length < Usize.max)
    {tab' : scope.Index Unit} {path' : TrailVec}
    (put : scope.Index.insert tab i k () = .ok (true,tab'))
    (push : alloc.vec.Vec.push path ⟨k,i⟩ = .ok path') (more : Grows c d) :
    Index d path' tab' (⟨i,p⟩::seen) := by
  obtain ⟨_,_,call,ok,_,change⟩ := insert index.good i k () (by rw [index.size];exact capacity)
  cases Result.ok_injective (put.symm.trans call)
  simp only [↓reduceIte] at change
  have eq := RustM4.pushed capacity push
  refine ⟨ok,by simp [change.1,index.size,eq],?_,?_⟩
  · intro j a
    rw [change.2,index.listed,eq]
    simp only [List.mem_append,List.mem_singleton]
    constructor
    · rintro (⟨l,inl,rfl,rfl⟩|⟨rfl,rfl,_⟩)
      · exact ⟨l,.inl inl,rfl,rfl⟩
      · exact ⟨_,.inr rfl,rfl,rfl⟩
    · rintro ⟨l,inl|rfl,rfl,rfl⟩
      · exact .inl ⟨l,inl,rfl,rfl⟩
      · exact .inr ⟨rfl,rfl,trivial⟩
  obtain ⟨rest,written⟩ := more.slots
  unfold Pairs
  rw [eq,List.reverse_cons,written]
  exact List.rel_append index.pairs.grow
    (.cons ⟨rfl,code.grow ⟨rest,rfl⟩⟩ .nil)

theorem unseen {o : Option Unit} (ok : Contexts c) (aligned : Aligned c.known)
    (code : Coded c.slots.val k p)
    (get : scope.Index.get c.known i k = .ok o) (absent : o = none) :
    ¬Marked c ⟨i,p⟩ := by
  rintro ⟨n,read,hit⟩
  cases ok.number read code
  obtain ⟨_,call,holds⟩ := indexed aligned i k
  cases Result.ok_injective (get.symm.trans call)
  cases absent.symm.trans ((holds ()).mpr hit)

end RustM4.HostRules.Allowance
