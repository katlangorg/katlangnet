import Proofs.M4.UseTransfer

/-! Appending rows and expressions preserves every ordinary read of
previously allocated storage. The new result can retain an address
that was already protected by the input register. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser Blocks

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action}
  {i j : Nat} {n : raw.Node} {out : raw.Bundle} {u v : List Nat}
  {z y w : Space}

theorem Space.low (ok : z.bundle out) : out.val < z.tree.bundles.val.length := by
  obtain ⟨_,_,read,_⟩ := ok
  exact (List.getElem?_eq_some_iff.mp read).choose

theorem extended (step : Extension a b) (ok : Sound a xs) (held : v ⊆ u) :
    Move ⟨a,xs,u⟩ ⟨b,xs,v⟩ := by
  apply moved step.toGrowth
  · intro j h
    exact ⟨(step.stable _).free ok j h.1,fun m => h.2 (held m)⟩
  · intro o h
    change o.val ∉ slots b xs
    rw [step.toGrowth.slots_eq ok];exact h.1
  exact fun _ h => step.previous _ (Space.low h)

theorem Safe.simple (ok : Safe ⟨a,xs,u⟩) (step : Extension a b)
    (nodes : b.nodes = a.nodes) (links : b.links = a.links)
    (bodies : b.bodies = a.bodies) : Progress ⟨a,xs,u⟩ ⟨b,xs,u⟩ := by
  have mv := extended (u := u) (v := u) step ok.sound (fun _ m => m)
  apply ok.update mv ((step.stable xs).sound ok.sound)
  · intro e m;exact .inl (by rwa [nodes] at m)
  · intro l h _ m;exact .inl ⟨l,by rwa [links] at h,m⟩
  · intro s m;exact .inl ⟨s,by rwa [bodies] at m,rfl⟩
  · intro i m;exact .inl (by rwa [step.fixed] at m)
  exact fun _ m => .inl m

theorem Safe.bundle (ok : Safe ⟨a,xs,u⟩) (make : raw.Tree.bundle a = .ok (out,b)) :
    Progress ⟨a,xs,u⟩ ⟨b,xs,u⟩ ∧ Space.bundle ⟨b,xs,u⟩ out := by
  obtain ⟨_,blank,idle⟩ := new_rows make ok.sound
  obtain ⟨_,get,empty⟩ := blank.blank
  refine ⟨ok.simple (Blocks.bundle make).1 ?_ ?_ ?_,idle,_,get,by simp [empty]⟩
  all_goals
    rw [raw.Tree.bundle] at make
    obtain ⟨_,_,make⟩ := returned make
    cases Result.ok_injective make
    rfl

theorem Safe.push_expr (ok : Safe ⟨a,xs,u⟩) {e}
    (call : raw.Tree.push_expr a e = .ok (n,b)) (use : Space.children ⟨a,xs,u⟩ e.form)
    (keep : v ⊆ u) : Progress ⟨a,xs,u⟩ ⟨b,xs,v⟩ := by
  have step := (Blocks.push call).1
  have mv := extended step ok.sound keep
  have added : b.nodes.val = a.nodes.val ++ [e] ∧ b.links = a.links ∧ b.bodies = a.bodies := by
    rw [raw.Tree.push_expr] at call
    obtain ⟨_,put,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨Host.pushedAny put,rfl,rfl⟩
  apply ok.update mv ((step.stable xs).sound ok.sound)
  · intro f m
    rw [added.1] at m
    rcases List.mem_append.mp m with old | new
    · exact .inl old
    cases List.mem_singleton.mp new
    exact .inr (mv.children use)
  · intro l h _ m;exact .inl ⟨l,by rwa [added.2.1] at h,m⟩
  · intro s m;exact .inl ⟨s,by rwa [added.2.2] at m,rfl⟩
  · intro i m;exact .inl (by rwa [step.fixed] at m)
  exact fun _ m => .inl m

end RustM4.ParserRoom.Uses
