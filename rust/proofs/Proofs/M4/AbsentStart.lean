import Proofs.M4.AbsentEvents

/-! Initialize both visit tables from the physical graph.
No assumption on the structure or acyclicity of a traversal is
needed. The unseen counts pay for the entire stack. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 modules

variable {g : graph.Graph} {s u : Walk} {xs ys : List Visit} {x : Visit}
  {i : Usize} {n : graph.Node} {b : graph.Instance} {o : Option graph.Node}

open SourceImage

theorem flags {α : Type} (run : Iter α → Vec Bool → Result (Vec Bool))
    (stop : ∀ it acc, Rest it [] → run it acc = .ok acc)
    (step : ∀ it acc x j b,
      core.slice.iter.IteratorSliceIter.next it = .ok (some x,j) →
      alloc.vec.Vec.push acc false = .ok b → run it acc = run j b)
    (v : Vec α) : ∃ w, run ⟨alloc.vec.Vec.deref v,0⟩ (alloc.vec.Vec.new _) = .ok w ∧
      w.val.length = v.val.length ∧ unseen w = v.val.length := by
  have build {xs : List α} {it : Iter α} {acc : Vec Bool} (rest : Rest it xs)
      (room : acc.val.length + xs.length ≤ Usize.max) : ∃ w, run it acc = .ok w ∧
        w.val.length = acc.val.length + xs.length ∧ unseen w = unseen acc + xs.length := by
    induction xs generalizing it acc with
    | nil => exact ⟨acc,stop it acc rest,rfl,rfl⟩
    | cons x xs ih =>
      obtain ⟨j,get,remaining⟩ := RustM2.more rest
      obtain ⟨a,put,len⟩ := RustM2.push acc false (by simp at room;omega)
      have cap : a.val.length + xs.length ≤ Usize.max := by
        simp [len] at room ⊢
        omega
      obtain ⟨w,call,size,marks⟩ := ih remaining cap
      refine ⟨w,(step it acc x j a get put).trans call,?_,?_⟩
      · simp [len] at size ⊢
        omega
      simp [unseen,len] at marks ⊢
      omega
  obtain ⟨w,call,size,marks⟩ := build (it := ⟨alloc.vec.Vec.deref v,0⟩)
    (acc := alloc.vec.Vec.new Bool) (rest_start _) (by simp)
  exact ⟨w,call,by simpa using size,by simpa [unseen] using marks⟩

def Fits (g : graph.Graph) :=
  3 * g.bodies.val.length + g.nodes.val.length + 1 ≤ Usize.max

theorem start (root : Option graph.Instance) (limit : Fits g) :
    ∃ s xs, Walk.new g root = .ok s ∧ Ready g s xs := by
  obtain ⟨w,fresh,blank⟩ := Stack.fresh Visit
  obtain ⟨b,body,bs,bm⟩ := flags Walk.new_loop0
    (fun it acc tail => by rw [Walk.new_loop0,exhausted tail];simp)
    (fun it acc x j t get push => by rw [Walk.new_loop0,get];simp [push]) g.bodies
  obtain ⟨n,node,ns,nm⟩ := flags Walk.new_loop1
    (fun it acc tail => by rw [Walk.new_loop1,exhausted tail];simp)
    (fun it acc x j t get push => by rw [Walk.new_loop1,get];simp [push]) g.nodes
  cases root with
  | none =>
    exact ⟨⟨w,b,n⟩,[],by simp [Walk.new,fresh,core.slice.Slice.iter,body,node],
      blank,bs,ns,by simp,trivial⟩
  | some id =>
    obtain ⟨a,push,stack⟩ := blank.push (.Body id) (by have := RustM3.Driver.platform; simp only [List.length_nil]; omega)
    refine ⟨⟨a,b,n⟩,_,?_,stack,bs,ns,?_,?_⟩
    · simp [Walk.new,fresh,push,core.slice.Slice.iter,body,node]
    · simp [Valid]
    simpa [bound,cost,spare,bm,nm,Fits] using limit

theorem unavailable {ops : Slice prelude.Operation} {p : prelude.Prelude}
    (cat : Catalogue g p ops) (root : Option graph.Instance) (r : reports.Reports)
    (safe : Readable g) (limit : Fits g) :
    ∃ out, modules.unavailable g root p r = .ok out ∧ notified r false out := by
  obtain ⟨a,read⟩ := Configured.directive cat
  obtain ⟨s,xs,make,ready⟩ := start root limit
  obtain ⟨out,run,history⟩ := loop a.name safe s xs ready r false
  exact ⟨out,by simp [modules.unavailable,read,make,run],history⟩

end RustM4.Configured.Absent
