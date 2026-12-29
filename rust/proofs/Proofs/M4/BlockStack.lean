import Proofs.M4.BlockCalls
import Proofs.M4.BlockMembers
import Proofs.M4.BlockGroups

/-! A continuation is indexed by whether the suspended work expects
a value. Exit preserves the index. All other frames have a fixed
input and output protocol. -/

namespace RustM4.ParserRoom.Blocks

open Aeneas.Std katlang_kernel RustM3 parser

variable {p q : Parser} {a b : raw.Tree} {s u : Stack} {xs : List Action}
  {x : Action} {r : Option raw.Node} {c d : Bool}

def Tail (a : raw.Tree) (s : Stack) (ready : Bool) :=
  ∃ xs, Machine.Pending s xs ∧ Sound a xs ∧ Typed xs ready

def Carry (a : raw.Tree) (s : Stack) (value : Option raw.Node) :=
  ∃ xs, Machine.Pending s xs ∧ Sound a xs ∧ Typed xs true ∧ Register a xs value

def Start (p : Parser) (x : Action) :=
  ∃ xs, Machine.Pending p.stack xs ∧ Sound p.tree (x :: xs) ∧ Typed xs (produces x) ∧
    (consumes x = true → Register p.tree (x :: xs) p.result)

theorem Tail.active (h : Tail p.tree p.stack false) : Active p := by
  obtain ⟨xs,stack,ok,t⟩ := h
  exact ⟨xs,false,stack,ok,fun _ => ⟨t,by simp⟩⟩

theorem Tail.stopped (h : Tail p.tree p.stack c) (stop : p.input.stopped = true) :
    Active p := by
  obtain ⟨xs,stack,ok,_⟩ := h
  exact ⟨xs,c,stack,ok,by simp [stop]⟩

theorem Carry.active (h : Carry p.tree p.stack p.result) : Active p := by
  obtain ⟨xs,stack,ok,t,v⟩ := h
  exact ⟨xs,true,stack,ok,fun _ => ⟨t,fun _ => v⟩⟩

theorem Carry.tail (h : Carry a s r) : Tail a s true := by
  obtain ⟨xs,stack,ok,t,_⟩ := h
  exact ⟨xs,stack,ok,t⟩

theorem Tail.move (h : Tail a s c) (step : Stable a b) : Tail b s c := by
  obtain ⟨xs,stack,ok,t⟩ := h
  exact ⟨xs,stack,(step xs).sound ok,t⟩

theorem Carry.move (h : Carry a s r) (step : Stable a b) : Carry b s r := by
  obtain ⟨xs,stack,ok,t,v⟩ := h
  exact ⟨xs,stack,(step xs).sound ok,t,(step xs).last ok v⟩

theorem Done.active (ans : Done s xs q) (stack : Machine.Pending s xs)
    (t : Typed xs true) : Active q := by
  rw [←ans.stack] at stack
  exact ⟨xs,true,stack,ans.sound,fun h => ⟨t,fun _ => ans.value h⟩⟩

theorem Typed.prepend (t : Typed xs d) (before : consumes x = c)
    (after : produces x = d) : Typed (x :: xs) c := by
  subst c d
  cases x <;> simp only [Typed] <;> first | exact t | exact ⟨id,t⟩

theorem Tail.push (h : Tail a s d) (push : Stack.push s x = .ok u)
    (before : consumes x = c) (after : produces x = d)
    (empty : future x = []) (idle : reserved a x = []) : Tail a u c := by
  obtain ⟨xs,stack,ok,t⟩ := h
  exact ⟨_,Targets.pushed stack push,ok.passive empty idle,t.prepend before after⟩

theorem Tail.exit (h : Tail a s c) (push : Stack.push s .Exit = .ok u) :
    Tail a u c := by
  obtain ⟨xs,stack,ok,t⟩ := h
  exact ⟨_,Targets.pushed stack push,ok.passive rfl rfl,by rw [Typed];exact t⟩

theorem Available.passive {n : raw.Node} (v : Available a xs n)
    (empty : future x = []) (idle : reserved a x = []) : Available a (x :: xs) n := by
  apply v.move (fun _ _ h => h)
  simp [Free,pool_cons,waiting,empty,idle]

theorem Carry.push (h : Carry a s r) (push : Stack.push s x = .ok u)
    (before : consumes x = true) (after : produces x = true)
    (empty : future x = []) (idle : reserved a x = []) : Carry a u r := by
  obtain ⟨xs,stack,ok,t,val⟩ := h
  exact ⟨_,Targets.pushed stack push,ok.passive empty idle,t.prepend before after,
    fun _ e => (val _ e).passive empty idle⟩

theorem Start.tail (h : Start p x) : Tail p.tree p.stack (produces x) := by
  obtain ⟨xs,stack,ok,t,_⟩ := h
  exact ⟨xs,stack,ok.tail,t⟩

theorem Start.carry (h : Start p x) (need : consumes x = true)
    (next : produces x = true) : Carry p.tree p.stack p.result := by
  obtain ⟨xs,stack,ok,t,v⟩ := h
  rw [next] at t
  refine ⟨xs,stack,ok.tail,t,?_⟩
  intro n eq
  apply (v need n eq).move (fun _ _ hit => hit)
  intro j f
  refine ⟨f.1,fun mem => f.2 ?_⟩
  rw [pool_cons]
  exact List.mem_append_right _ mem

end RustM4.ParserRoom.Blocks
