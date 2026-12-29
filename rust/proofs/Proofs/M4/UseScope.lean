import Proofs.M4.UseExtension

/-! A freshly allocated scope uses a new open list. Its output
bundle need not be fresh. For example, a clause without braces
stores its already parsed rows there. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser Blocks

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action}
  {i j : Nat} {n : raw.Node} {out : raw.Bundle} {u v : List Nat}
  {z y w : Space}

variable {id : raw.Body} {braced : Bool}

private theorem created_fields (call : raw.Tree.body a out braced = .ok (id,b)) :
    b.nodes = a.nodes ∧ b.links = a.links ∧
      ∃ v, b.bundles.val[a.bundles.val.length]? = some v ∧ v.val = [] := by
  rw [raw.Tree.body] at call
  obtain ⟨⟨k,c⟩,make,call⟩ := returned call
  obtain ⟨_,pos,_,v,hit,blank⟩ := Blocks.bundle make
  rw [pos] at hit
  rw [raw.Tree.bundle] at make
  obtain ⟨_,_,make⟩ := returned make
  cases Result.ok_injective make
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨rfl,rfl,_,hit,blank⟩

theorem Safe.scope (ok : Safe ⟨a,xs,u⟩)
    (call : raw.Tree.body a out braced = .ok (id,b))
    (keep : v ⊆ id.val :: u) : Progress ⟨a,xs,u⟩ ⟨b,xs,v⟩ := by
  obtain ⟨grow,pos,_,s,read,_,opens,addition⟩ := Blocks.body call
  obtain ⟨nodes,links,blank,hit,empty⟩ := created_fields call
  have after := (fresh ok.sound call).1
  have mv : Move ⟨a,xs,u⟩ ⟨b,xs,v⟩ := by
    apply moved grow.toGrowth
    · intro i h
      refine ⟨(grow.stable xs).free ok.sound i h.1,fun mem => ?_⟩
      rcases List.mem_cons.mp (keep mem) with eq | old
      · exact Nat.ne_of_lt h.1.1 (eq.trans pos)
      exact h.2 old
    · intro k h
      change k.val ∉ slots b xs
      rw [grow.toGrowth.slots_eq ok.sound]
      exact h.1
    exact fun _ h => grow.previous _ (Space.low h)
  apply ok.update mv after
  · intro _ h;exact .inl (by rwa [nodes] at h)
  · intro l h _ m;exact .inl ⟨l,by rwa [links] at h,m⟩
  · intro t h
    have idle := (after.opens _ h).2
    rw [addition] at h
    rcases List.mem_append.mp h with old | new
    · exact .inl ⟨_,old,rfl⟩
    cases List.mem_singleton.mp new
    exact .inr ⟨idle,blank,by rw [opens];exact hit,by simp [empty]⟩
  · intro i h;exact .inl (by rwa [grow.fixed] at h)
  exact fun _ h => .inl h

theorem scope_output (call : raw.Tree.body a out braced = .ok (id,b))
    (used : Space.bundle ⟨b,xs,u⟩ out) : Space.body ⟨b,xs,u⟩ id.val := by
  obtain ⟨_,_,_,s,hit,eq,_⟩ := Blocks.body call
  exact ⟨s,hit,eq.symm ▸ used⟩

end RustM4.ParserRoom.Uses
