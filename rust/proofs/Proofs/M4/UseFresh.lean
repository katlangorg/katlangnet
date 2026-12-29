import Proofs.M4.UseSchedule

/-! A callback can reserve a new output bundle immediately. Every
ordinary address and every ordinary row from before the allocation
stays outside that reservation. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser
open Blocks (Growth Extension reserved future waiting slots pool pool_cons slots_cons
  Sound consumes new_rows)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action}
  {i j : Nat} {n : raw.Node} {out : raw.Bundle} {u v : List Nat}
  {z y w : Space}

theorem new_limits (step : Extension a b) (ok : Sound a xs)
    (fresh : ∀ i ∈ waiting b x, a.bodies.val.length ≤ i)
    (blank : ∀ i ∈ reserved b x, a.bundles.val.length ≤ i) :
    Move ⟨a,xs,[]⟩ ⟨b,x :: xs,[]⟩ := by
  apply moved step.toGrowth
  · intro j h
    refine ⟨⟨h.1.1.trans_le step.size,fun m => ?_⟩,by simp⟩
    change j ∈ pool b (x :: xs) at m
    rw [pool_cons,step.old ok] at m
    exact (List.mem_append.mp m).elim (fun k => Nat.not_lt_of_ge (fresh _ k) h.1.1) h.1.2
  · intro o h mem
    change o.val ∈ slots b (x :: xs) at mem
    rw [slots_cons,step.toGrowth.slots_eq ok] at mem
    exact (List.mem_append.mp mem).elim (fun m => Nat.not_lt_of_ge (blank _ m) (Space.low h)) h.1
  exact fun _ h => step.previous _ (Space.low h)

theorem bundle_tables (make : raw.Tree.bundle a = .ok (out,b)) :
    b.nodes = a.nodes ∧ b.links = a.links ∧ b.bodies = a.bodies := by
  rw [raw.Tree.bundle] at make
  obtain ⟨_,_,make⟩ := returned make
  cases Result.ok_injective make
  exact ⟨rfl,rfl,rfl⟩

theorem Safe.fresh (ok : Safe ⟨a,xs,[]⟩) (make : raw.Tree.bundle a = .ok (out,b))
    (target : reserved b x = [out.val]) (noBody : future x = [])
    (valid : Space.frame ⟨b,x :: xs,[]⟩ x) : Progress ⟨a,xs,[]⟩ ⟨b,x :: xs,[]⟩ := by
  obtain ⟨mid,empty,free⟩ := new_rows make ok.sound
  obtain ⟨step,index,_⟩ := Blocks.bundle make
  have mv := new_limits (x := x) step ok.sound
    (by simp [waiting,noBody,target,empty.rows_eq]) (by simp [target,index])
  obtain ⟨nodes,links,bodies⟩ := bundle_tables make
  apply ok.update mv (empty.schedule free mid _ target noBody)
  · intro _ h;exact .inl (by rwa [nodes] at h)
  · intro l h _ m;exact .inl ⟨l,by rwa [links] at h,m⟩
  · intro s m;exact .inl ⟨s,by rwa [bodies] at m,rfl⟩
  · intro i m;exact .inl (by rwa [step.fixed] at m)
  intro k m
  rcases List.mem_cons.mp m with rfl | old
  · exact .inr valid
  exact .inl old

theorem Tail.fresh {p q : Parser} {step out}
    (make : raw.Tree.bundle a = .ok (out,p.tree))
    (call : Parser.body p step = .ok q)
    (h : Tail a p.stack false) (before : consumes (.Body step) = false)
    (reservedRow : reserved p.tree (.Body step) = [out.val]) :
    Tail q.tree q.stack false := by
  obtain ⟨xs,prior,ok,t⟩ := h
  rw [Parser.body] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  have valid : Space.frame ⟨p.tree,.Body step :: xs,[]⟩ (.Body step) := by
    cases step <;> first | exact True.intro | cases reservedRow
  exact ⟨_,Targets.pushed prior push,(ok.fresh make reservedRow rfl valid).safe,
    t.prepend before rfl⟩

end RustM4.ParserRoom.Uses
