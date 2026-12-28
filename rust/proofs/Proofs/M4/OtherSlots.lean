import Proofs.M4.SlotPlan

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM2

variable {it : Cursor graph.Algorithm} {algs : List graph.Algorithm} {f : Flow}

theorem next_slots (tail : Rest it.iter algs) (bound : it.count.val + algs.length ≤ Usize.max)
    (room : f.sets.val.length + 3 * algs.length ≤ Usize.max)
    (free : f.places.val.length + algs.length ≤ Usize.max) :
    ∃ v w, exposure.Flow.new_loop1 it f = .ok {f with sets := v, places := w} ∧
      ∃ ps ws, v.val = f.sets.val ++ ps ∧ w.val = f.places.val ++ ws ∧
        OtherSlots ps ws it.count.val f.sets.val.length algs.length := by
  induction algs generalizing it f with
  | nil =>
    exact ⟨f.sets,f.places,by rw [exposure.Flow.new_loop1,last tail];simp,
      [],[],by simp,by simp,rfl,rfl,by simp⟩
  | cons a xs ih =>
    obtain ⟨j,get,rest,count⟩ := advance tail bound
    simp only [List.length_cons] at room bound free
    obtain ⟨c,s,one,cl,ss⟩ := slot f (.At it.count) (by omega)
    obtain ⟨x,t,two,xl,st⟩ := slot {f with sets := s} (.At it.count) (by simp [ss];omega)
    obtain ⟨o,u,three,ol,su⟩ := slot {f with sets := t} .Trail (by simp [st,ss];omega)
    let w : Places := ⟨c,x,o⟩
    obtain ⟨us,add,sz⟩ := RustM2.push f.places w (by omega)
    have len : u.val.length = f.sets.val.length + 3 := by simp [su,st,ss]
    obtain ⟨v,z,run,ps,ws,values,places,size,width,cells⟩ :=
      ih (f := {f with sets := u, places := us}) rest (by omega)
        (by simp only [len];omega) (by simp [sz];omega)
    refine ⟨v,z,?_,blank (.At it.count)::blank (.At it.count)::blank .Trail::ps,
      w::ws,by simp [values,su,st,ss],by simp [places,sz],by simp [size];omega,
      by simp [width],?_⟩
    · unfold w at add
      rw [exposure.Flow.new_loop1,get,bind_ok]
      simp [one,two,three,add]
      exact run
    intro k hk
    cases k with
    | zero =>
      exact ⟨it.count,w,_,_,_,by simp,rfl,by simp [w,cl],by simp [w,xl,ss],
        by simp [w,ol,st,ss],rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩
    | succ k =>
      obtain ⟨i,p,b,y,q,loc,atCell,l₁,l₂,l₃,first,second,third,filters⟩ :=
        cells k (by simpa using hk)
      simp only at l₁ l₂ l₃
      rw [Nat.succ_mul]
      exact ⟨i,p,b,y,q,by omega,atCell,by omega,by omega,by omega,
        first,second,third,filters⟩

end RustM4.Access
