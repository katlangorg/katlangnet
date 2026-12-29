import Proofs.M4.UseExtension

/-! A write to an ordinary bundle appends an ordinary node. A write
to a reserved bundle moves a possible block from the register into
the callback. No ordinary row can then read that destination. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser Blocks

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action}
  {i j : Nat} {n : raw.Node} {out : raw.Bundle} {u v : List Nat}
  {z y w : Space}

open RustM2

private theorem links_eq (call : raw.Tree.put a out n = .ok b) : b.links = a.links := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec raw.Node)) a.bundles.slice out =
      .ok (a.bundles.val[out.val]?,a.bundles.slice.set_opt out) := RustM3.update _ _
  simp only [raw.Tree.put,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at call
  cases hit : a.bundles.val[out.val]? with
  | none => simp [hit] at call
  | some v =>
    rw [hit] at call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl

private theorem recorded (ok : Safe ⟨a,xs,u⟩) (call : raw.Tree.put a out n = .ok b)
    (after : Sound b xs) (mv : Move ⟨a,xs,u⟩ ⟨b,xs,v⟩) :
    Progress ⟨a,xs,u⟩ ⟨b,xs,v⟩ := by
  have p := put call
  apply ok.update mv after
  · intro _ h;exact .inl (by rwa [p.nodes_eq] at h)
  · intro l h _ m;exact .inl ⟨l,by rwa [links_eq call] at h,m⟩
  · intro s h;exact .inl ⟨s,by rwa [p.unaltered] at h,rfl⟩
  · intro _ h;exact .inl (by rwa [p.claims] at h)
  exact fun _ h => .inl h

theorem Safe.add (ok : Safe ⟨a,xs,u⟩) (call : raw.Tree.put a out n = .ok b)
    (idle : out.val ∉ slots a xs) (value : Space.node ⟨a,xs,u⟩ n) :
    Progress ⟨a,xs,u⟩ ⟨b,xs,u⟩ := by
  have step := put call
  have keep := step.quiet idle
  have nodes : ∀ {k}, Space.node ⟨a,xs,u⟩ k → Space.node ⟨b,xs,u⟩ k :=
    fun h => move_node (z := ⟨a,xs,u⟩) step.toGrowth
       (fun i f => ⟨keep.free ok.sound i f.1,f.2⟩) h
  have bundles : ∀ {k}, Space.bundle ⟨a,xs,u⟩ k → Space.bundle ⟨b,xs,u⟩ k := by
    intro k h
    obtain ⟨notHeld,v,read,valid⟩ := h
    refine ⟨?_,?_⟩
    · change k.val ∉ slots b xs
      rw [step.toGrowth.slots_eq ok.sound]
      exact notHeld
    by_cases same : out.val = k.val
    · obtain ⟨s,t,old,get,append⟩ := step.position
      rw [same] at old get
      cases Option.some.inj (read.symm.trans old)
      refine ⟨_,get,?_⟩
      rw [append]
      intro j m
      rcases List.mem_append.mp m with existing | last
      · exact nodes (valid _ existing)
      cases List.mem_singleton.mp last
      exact nodes value
    exact ⟨v,(step.other k.val same).trans read,fun _ m => nodes (valid _ m)⟩
  exact recorded ok call (keep.sound ok.sound) ⟨nodes,bundles,move_body step.toGrowth bundles⟩

theorem Safe.drop (ok : Safe ⟨a,xs,u⟩) : Progress ⟨a,xs,u⟩ ⟨a,xs,[]⟩ := by
  apply ok.stack _ ok.sound (fun _ m => .inl m)
  apply stationary
  · rfl
  · exact fun _ h => ⟨h.1,by simp⟩
  exact fun _ h => h.1

theorem Safe.consume (ok : Safe ⟨a,xs,direct a n⟩) (call : raw.Tree.put a out n = .ok b)
    (value : Available a xs n) : Progress ⟨a,xs,direct a n⟩ ⟨b,xs,[]⟩ := by
  by_cases active : out.val ∈ slots a xs
  case neg => exact ok.drop.trans (ok.drop.safe.add call active (released value))
  have step := put call
  apply recorded ok call (step.consume ok.sound value)
  apply moved step.toGrowth
  · intro i h
    refine ⟨⟨h.1.1.trans_le step.size,fun m => ?_⟩,by simp⟩
    exact (List.mem_append.mp ((step.insert ok.sound active).mem_iff.mp m)).elim h.2 h.1.2
  · intro k h
    change k.val ∉ slots b xs
    rw [step.toGrowth.slots_eq ok.sound]
    exact h.1
  exact fun k h => step.other k.val fun eq => h.1 (eq ▸ active)

end RustM4.ParserRoom.Uses
