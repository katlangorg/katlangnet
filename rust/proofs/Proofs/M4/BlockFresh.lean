import Proofs.M4.BlockStable

/-! A new delimiter destination is allocated after all the previously
saved rows. The internal open bundle is separate from the output. -/

namespace RustM4.ParserRoom.Blocks

open Aeneas.Std katlang_kernel RustM3 parser

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {i j : Nat}
  {n : raw.Node} {out : raw.Bundle}

structure Extension (a b : raw.Tree) : Prop extends Growth a b where
  fixed : claimed b = claimed a
  previous : ∀ (k : Nat), k < a.bundles.val.length → b.bundles.val[k]? = a.bundles.val[k]?

theorem Extension.stable (grow : Extension a b) : Stable a b := fun _ =>
  grow.toGrowth.preserved (by rw [grow.fixed]) fun ok k m => grow.previous k (ok.indices m)

theorem Extension.old (grow : Extension a b) (ok : Sound a xs) : pool b xs = pool a xs := by
  have same := fun i m => (grow.toGrowth.frozen (ok.stored i m) (grow.previous i (ok.indices m))).2
  rw [pool,pool,grow.toGrowth.waiting_eq ok same,grow.fixed]

theorem Extension.fixed_tables (body : b.bodies = a.bodies) (groups : b.groups = a.groups)
    (bundles : b.bundles = a.bundles)
    (nodes : ∀ (k : Nat) e, a.nodes.val[k]? = some e → b.nodes.val[k]? = some e) :
    Extension a b := by
  refine ⟨Growth.same body (by rw [bundles]) nodes,?_,?_⟩
  · rw [claimed,claimed,Registry.allArms,Registry.allArms,properties,properties,body,groups]
  rw [bundles]
  intros
  rfl

structure Empty (a : raw.Tree) (k : Nat) : Prop where
  blank : ∃ v, a.bundles.val[k]? = some v ∧ v.val = []
  notOpen : ∀ s ∈ a.bodies.val, s.opens.val ≠ k

theorem Empty.rows_eq (h : Empty a i) : rows a i = [] := by
  obtain ⟨v,read,empty⟩ := h.blank
  simp [rows,read,empty]

theorem Empty.bound (h : Empty a i) : Bound a i := by
  obtain ⟨v,read,empty⟩ := h.blank
  exact ⟨v,read,by simp [empty]⟩

theorem Empty.schedule (blank : Empty a i) (free : i ∉ slots a xs) (ok : Sound a xs)
    (x : Action) (target : reserved a x = [i]) (none : future x = []) : Sound a (x :: xs) := by
  have same : pool a (x :: xs) = pool a xs := by simp [pool_cons,waiting,target,none,blank.rows_eq]
  have next : slots a (x :: xs) = i :: slots a xs := by simp [slots_cons,target]
  refine ⟨by rw [same];exact ok.unique,by rw [same];exact ok.inside,?_,?_,?_⟩
  · rw [next];exact List.nodup_cons.mpr ⟨free,ok.disjoint⟩
  · rw [next];exact List.forall_mem_cons.mpr ⟨blank.bound,ok.stored⟩
  rw [next]
  intro s mem
  exact ⟨(ok.opens s mem).1,fun h => (List.mem_cons.mp h).elim
    (blank.notOpen s mem) (ok.opens s mem).2⟩

theorem bundle (call : raw.Tree.bundle a = .ok (out,b)) :
    Extension a b ∧ out.val = a.bundles.val.length ∧ b.bundles.val.length = out.val + 1 ∧
    ∃ v, b.bundles.val[out.val]? = some v ∧ v.val = [] := by
  rw [raw.Tree.bundle] at call
  obtain ⟨u,put,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨⟨?_,rfl,?_⟩,rfl,?_,?_⟩
  · apply Growth.same
    · rfl
    · simp [Host.pushedAny put]
    exact fun _ _ h => h
  · intro k lt
    simp [Host.pushedAny put,List.getElem?_append_left lt]
  · simp [Host.pushedAny put]
  simp [Host.pushedAny put,alloc.vec.Vec.new]

theorem new_rows (call : raw.Tree.bundle a = .ok (out,b)) (ok : Sound a xs) :
    Sound b xs ∧ Empty b out.val ∧ out.val ∉ slots b xs := by
  obtain ⟨step,pos,_,blank⟩ := bundle call
  refine ⟨(step.stable _).sound ok,⟨blank,?_⟩,?_⟩
  · rw [raw.Tree.bundle] at call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact fun s m => Nat.ne_of_lt (ok.opens s m).1
  rw [step.toGrowth.slots_eq ok,pos]
  exact fun m => Nat.lt_irrefl _ (ok.indices m)

end RustM4.ParserRoom.Blocks
