import Proofs.M4.ChargeStep
import Proofs.M4.UniqueDemand

namespace RustM4.Access

open Aeneas.Std katlang_kernel Ownership RustM2

variable {d : Network} {i j : Slot} {n : Need} {q p : Port}
variable {f g : Flow} {xs : List Job} {k : Usize}

private theorem halted (stop : Interrupted d f) (addr : d.ports[i.val]? = some p)
    (n : Need) (k : Usize) :
    ∃ g, exposure.settle.Flow.propagate_loop f i n k = .ok g ∧ Interrupted d g := by
  obtain ⟨entry,read,_⟩ := stop.retains i p addr
  rw [exposure.settle.Flow.propagate_loop,at_slot read,bind_ok]
  simp only [fetch,bind_ok,deref_val]
  cases hit : entry.readers.val[k.val]? with
  | none => exact ⟨f,rfl,stop⟩
  | some _ =>
    obtain ⟨b,t,spent⟩ := tick f.clock
    obtain ⟨rfl,same⟩ := ceases stop.failed spent
    exact ⟨{f with clock := t},by simp [spent],
      ⟨by change t.failure ≠ none; rw [same]; exact stop.failed,stop.stack,stop.retains⟩⟩

def Propagates (d : Network) (f : Flow) (xs : List Job) (n : Need) (js : List Slot) (g : Flow) : Prop :=
  Interrupted d g ∨ ∃ ys, Current d g ys ∧ g.clock.failure = none ∧ Adds f xs g ys ∧
    ∀ j ∈ js, Permitted d j n → Holds g.sets.val j n

theorem propagate (valid : Routed d) (cur : Current d f xs) (clean : f.clock.failure = none)
    (source : Reaches d i n) (addr : d.ports[i.val]? = some p)
    {js : List Slot} (rest : p.readers.val.drop k.val = js) :
    ∃ g, exposure.settle.Flow.propagate_loop f i n k = .ok g ∧ Propagates d f xs n js g := by
  induction js generalizing xs f k with
  | nil =>
    obtain ⟨q,read,_,eq⟩ := cur.address i p addr
    have empty : p.readers.val[k.val]? = none := by
      simpa [List.getElem?_drop] using congrArg (fun l => l[(0:Nat)]?) rest
    refine ⟨f,?_,.inr ⟨xs,cur,clean,.refl f xs,by simp⟩⟩
    rw [exposure.settle.Flow.propagate_loop,at_slot read,bind_ok]
    simp [fetch,eq,empty]
  | cons j js ih =>
    obtain ⟨q,read,_,eq⟩ := cur.address i p addr
    obtain ⟨here,after⟩ := Lifting.advance p.readers rest
    rw [exposure.settle.Flow.propagate_loop,at_slot read,bind_ok]
    simp only [eq,fetch,bind_ok,deref_val,here]
    obtain ⟨b,t,spent⟩ := tick f.clock
    rw [spent,bind_ok]
    cases b
    · exact ⟨_,rfl,.inl ⟨stopped spent,⟨xs,cur.stack⟩,cur.address⟩⟩
    have edge : Reads d i j := ⟨p,addr,List.mem_of_getElem? here⟩
    obtain ⟨next,grow⟩ := cur.step spent
    obtain ⟨h,admitOne,post⟩ := include_one valid next (step spent).1 source edge
    simp [admitOne,lift]
    rcases post with failed | ⟨ys,current,ok,more,held⟩
    · obtain ⟨g,run,final⟩ := halted failed addr n (core.num.Usize.saturating_add k 1#usize)
      exact ⟨g,run,.inl final⟩
    obtain ⟨g,run,result⟩ := ih current ok after
    refine ⟨g,run,?_⟩
    rcases result with failed | ⟨zs,finish,still,increase,holdsAll⟩
    · exact .inl failed
    refine .inr ⟨zs,finish,still,(grow.trans more).trans increase,?_⟩
    intro x member permitted
    rcases List.mem_cons.mp member with rfl | later
    · exact increase.holds _ _ (held permitted)
    exact holdsAll x later permitted

end RustM4.Access
