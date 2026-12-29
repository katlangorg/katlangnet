import Proofs.M4.UsePreserve

/-! Popping a frame can release its block or keep it as the next
result. A released row may become an ordinary edge. If it is copied
instead, the returned block must remain excluded. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser Blocks

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action}
  {i j : Nat} {n : raw.Node} {out : raw.Bundle} {u v : List Nat}
  {z y w : Space}

theorem Safe.transfer (ok : Safe ⟨a,x :: xs,u⟩) (keep : v ⊆ waiting a x ++ u) :
    Progress ⟨a,x :: xs,u⟩ ⟨a,xs,v⟩ := by
  apply ok.stack _ ok.sound.tail (fun _ m => .inl (.tail _ m))
  apply stationary
  · rfl
  · intro j h
    obtain ⟨⟨within,outside⟩,free⟩ := h
    change j ∉ pool a (x :: xs) at outside
    rw [pool_cons] at outside
    exact ⟨⟨within,fun m => outside (List.mem_append_right _ m)⟩,fun m =>
      (List.mem_append.mp (keep m)).elim (fun hit => outside (List.mem_append_left _ hit)) free⟩
  exact fun _ h m => h.1 (List.mem_append_right _ m)

theorem Safe.pop (ok : Safe ⟨a,x :: xs,u⟩) : Progress ⟨a,x :: xs,u⟩ ⟨a,xs,[]⟩ :=
  ok.transfer (List.nil_subset _)

theorem Safe.held (ok : Safe ⟨a,x :: xs,u⟩) : Space.frame ⟨a,x :: xs,u⟩ x :=
  ok.frames x (.head _)

theorem Safe.push (ok : Safe ⟨a,xs,u⟩) (idle : future x = []) (blank : reserved a x = [])
    (ready : Space.frame ⟨a,xs,u⟩ x) : Progress ⟨a,xs,u⟩ ⟨a,x :: xs,u⟩ := by
  have mv : Move ⟨a,xs,u⟩ ⟨a,x :: xs,u⟩ := by
    apply stationary
    · rfl
    · intro i h
      have eq : pool a (x :: xs) = pool a xs := by simp [pool_cons,waiting,idle,blank]
      change Free a (x :: xs) i ∧ i ∉ u
      rw [Free,eq];exact h
    intro o h
    change o.val ∉ slots a (x :: xs)
    rw [slots_cons,blank,List.nil_append]
    exact h.1
  apply ok.stack mv (ok.sound.passive idle blank)
  intro k m
  rcases List.mem_cons.mp m with rfl | old
  · exact .inr (mv.frame ready)
  exact .inl old

theorem Safe.release (ok : Safe ⟨a,x :: xs,u⟩) (dest : out.val ∈ reserved a x) :
    Space.bundle ⟨a,xs,[]⟩ out := by
  have disjoint := ok.sound.disjoint
  change (slots a (x :: xs)).Nodup at disjoint
  rw [slots_cons] at disjoint
  obtain ⟨list,hit,valid⟩ := ok.sound.stored _ (List.mem_append_left _ dest)
  refine ⟨fun h => (List.nodup_append.mp disjoint).2.2 _ dest _ h rfl,list,hit,?_⟩
  intro n mem
  refine ⟨valid n mem,fun i h => ⟨ok.sound.release ?_,by simp⟩⟩
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,dest,?_⟩)
  exact List.mem_flatMap.mpr ⟨list,by simp [hit],List.mem_flatMap.mpr ⟨n,mem,h⟩⟩

theorem released (value : Available a xs n) : Space.node ⟨a,xs,[]⟩ n :=
  ⟨value.bound,fun _ h => ⟨value.direct_free h,by simp⟩⟩

end RustM4.ParserRoom.Uses
