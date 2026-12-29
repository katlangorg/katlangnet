import Proofs.M4.BlockFresh

/-! Entering a delimiter puts the fresh body on its closing callback.
For a parenthesis, the output rows also remain reserved as a possible
source of a forwarded block. -/

namespace RustM4.ParserRoom.Blocks

open Aeneas.Std katlang_kernel RustM3 parser

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {i j : Nat}
  {n : raw.Node} {out : raw.Bundle}

variable {id : raw.Body} {braced : Bool}

theorem body (call : raw.Tree.body a out braced = .ok (id,b)) :
    Extension a b ∧ id.val = a.bodies.val.length ∧ b.bodies.val.length = id.val + 1 ∧
    ∃ v, b.bodies.val[id.val]? = some v ∧ v.output = out ∧ v.opens.val = a.bundles.val.length ∧
      b.bodies.val = a.bodies.val ++ [v] := by
  rw [raw.Tree.body] at call
  obtain ⟨⟨k,c⟩,make,call⟩ := returned call
  rw [raw.Tree.bundle] at make
  obtain ⟨v,push,make⟩ := returned make
  cases Result.ok_injective make
  obtain ⟨u,put,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨⟨⟨?_,?_,fun _ _ h => h,?_,?_⟩,?_,?_⟩,rfl,?_,⟨_,?_,rfl,rfl,Host.pushedAny put⟩⟩
  · simp [Host.pushedAny put]
  · simp [Host.pushedAny push]
  · intro j t read
    have low := (List.getElem?_eq_some_iff.mp read).choose
    exact ⟨t,by simp [Host.pushedAny put,List.getElem?_append_left low,read],rfl⟩
  · intro s m
    simp only [Host.pushedAny put,List.mem_append,List.mem_singleton] at m
    rcases m with old | rfl
    · exact .inl ⟨_,old,rfl⟩
    exact .inr ⟨le_rfl,by simp [Host.pushedAny push]⟩
  · simp [claimed,Registry.allArms,properties,props,Host.pushedAny put,alloc.vec.Vec.new]
  · intro j low
    simp [Host.pushedAny push,List.getElem?_append_left low]
  · simp [Host.pushedAny put]
  simp [Host.pushedAny put]

theorem fresh (ok : Sound a xs) (call : raw.Tree.body a out braced = .ok (id,b)) :
    Sound b xs ∧ Free b xs id.val := by
  obtain ⟨step,pos,size,_⟩ := body call
  refine ⟨(step.stable _).sound ok,by omega,?_⟩
  rw [step.old ok,pos]
  exact ok.fresh le_rfl

theorem Sound.reserve (ok : Sound a xs) (own : future x = [i]) (free : Free a xs i)
    (quiet : (reserved a x).flatMap (rows a) = [])
    (safe : (slots a (x :: xs)).Nodup) (valid : ∀ k ∈ reserved a x, Bound a k)
    (notOpen : ∀ v ∈ a.bodies.val, v.opens.val ∉ reserved a x) :
    Sound a (x :: xs) := by
  have eq : pool a (x :: xs) = i :: pool a xs := by simp [pool_cons,waiting,own,quiet]
  refine ⟨?_,?_,safe,?_,?_⟩
  · rw [eq];exact List.nodup_cons.mpr ⟨free.2,ok.unique⟩
  · rw [eq];exact List.forall_mem_cons.mpr ⟨free.1,ok.inside⟩
  · intro k h
    exact (List.mem_append.mp h).elim (valid k) (ok.stored k)
  intro v m
  exact ⟨(ok.opens v m).1,fun h => (List.mem_append.mp h).elim (notOpen v m) (ok.opens v m).2⟩

theorem enter (ok : Sound a xs) (blank : Empty a out.val) (free : out.val ∉ slots a xs)
    (call : raw.Tree.body a out braced = .ok (id,b)) (kind start) :
    Sound b (.Expr (.Body kind id start) :: xs) := by
  obtain ⟨grow,_,_,v,get,dest,newHead,added⟩ := body call
  obtain ⟨valid,available⟩ := fresh ok call
  obtain ⟨_,old,_⟩ := blank.blank
  have low := (List.getElem?_eq_some_iff.mp old).choose
  obtain ⟨bound,same⟩ := grow.toGrowth.frozen blank.bound (grow.previous _ low)
  apply valid.reserve (i := id.val) rfl available
  · cases kind <;> simp [reserved,get,dest,same,blank.rows_eq]
  · rw [slots_cons,grow.toGrowth.slots_eq ok]
    cases kind <;> simp [reserved,get,dest,free,ok.disjoint]
  · cases kind <;> simp [reserved,get,dest,bound]
  intro s mem
  rw [added] at mem
  have ne : s.opens.val ≠ out.val := by
    rcases List.mem_append.mp mem with prior | last
    · exact blank.notOpen s prior
    cases List.mem_singleton.mp last
    omega
  cases kind <;> simp [reserved,get,dest,ne]

end RustM4.ParserRoom.Blocks
