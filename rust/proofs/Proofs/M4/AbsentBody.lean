import Proofs.M4.AbsentNode

/-! A body loads the opens before either its clause children
or its properties and output. A pending body is marked, with no
further visits. Each first visit covers its own stack growth. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 modules

variable {g : graph.Graph} {s u : Walk} {xs ys : List Visit} {x : Visit}
  {i : Usize} {n : graph.Node} {b : graph.Instance} {o : Option graph.Node}

def result (a : graph.Algorithm) : Visit :=
  match a.kind with
  | .Alias target _ _ => .Expression target
  | _ => .Bundle a.output 0#usize

theorem body_step {a : graph.Algorithm} {v : Slice Bool} {j k l : walk.Pending Visit}
    (set : modules.first s.bodies.slice b = .ok (true,v))
    (read : g.bodies.val[b.val]? = some a)
    (live : a.pending = false) (plain : a.kind ≠ .Family)
    (write : walk.Pending.push s.work (result a) = .ok j)
    (more : walk.Pending.push j (.Properties b 0#usize) = .ok k)
    (last : walk.Pending.push k (.Bundle a.opens 0#usize) = .ok l) :
    Walk.step s g (.Body b) = .ok (none,{s with work := l,bodies := ⟨v⟩}) := by
  have item : graph.Graph.body g b = .ok a := by simp [graph.Graph.body,fetch,read]
  simp only [Walk.step,Walk.body,lift,alloc.vec.Vec.deref_mut,set,item,live,bind_ok,
    uncurry_apply_pair,ite_true,Bool.false_eq_true,ite_false]
  unfold result at write
  cases h : a.kind
  case Family => contradiction
  all_goals
    simp only [h] at write
    simp [write,more,last]

theorem Next.body (safe : Readable g) (ok : Next g s (.Body b) xs) :
    Returns g s (.Body b) xs := by
  obtain ⟨flag,v,test,h⟩ := marked s.bodies b
  cases flag with
  | false =>
    refine ⟨none,s,xs,?_,by simp,ok.rest⟩
    simp [Walk.step,Walk.body,lift,alloc.vec.Vec.deref_mut,test,h.same]
  | true =>
    obtain ⟨inside,len,one⟩ := h.exact
    rw [ok.bodies] at inside
    obtain ⟨a,read⟩ := element inside
    have item : graph.Graph.body g b = .ok a := by simp [graph.Graph.body,fetch,read]
    have cap := ok.room
    have reserve : 3 ≤ cost s := by unfold cost; omega
    have diff (k : walk.Pending Visit) :
        cost {s with work := k,bodies := ⟨v⟩} + 3 = cost s := by
      change 3 * unseen ⟨v⟩ + unseen s.nodes + 3 = 3 * unseen s.bodies + unseen s.nodes
      omega
    have levels := len.trans ok.bodies
    cases pending : a.pending with
    | true =>
      have change := diff s.work
      refine ⟨none,{s with bodies := ⟨v⟩},xs,?_,by simp,⟨ok.stack,levels,ok.nodes,ok.tail,?_⟩,
        .inl ?_⟩
      · simp [Walk.step,Walk.body,lift,alloc.vec.Vec.deref_mut,test,item,pending]
      · cases xs with
        | nil => trivial
        | cons z zs =>
          simp only [bound,List.length_cons] at cap ⊢
          have := spare_small z
          omega
      omega
    | false =>
      have opens := safe.opens a (List.mem_of_getElem? read)
      by_cases family : a.kind = .Family
      · obtain ⟨k,first,stk⟩ := ok.stack.push (.Arms b 0#usize) (by omega)
        obtain ⟨l,last,out⟩ := stk.push (.Bundle a.opens 0#usize) (by simp;omega)
        have change := diff l
        refine ⟨none,{s with work := l,bodies := ⟨v⟩},_,?_,by simp,
          ⟨out,levels,ok.nodes,?_,?_⟩,.inl (by omega)⟩
        · simp [Walk.step,Walk.body,lift,alloc.vec.Vec.deref_mut,test,item,pending,
            family,first,last]
        · intro e hit
          simp only [List.mem_cons] at hit
          rcases hit with rfl|rfl|mem
          · exact opens
          · exact inside
          exact ok.tail _ mem
        simp only [bound,spare,List.length_cons]
        omega
      have valid : Valid g (result a) := by
        unfold result
        split
        · trivial
        exact safe.outputs a (List.mem_of_getElem? read)
      obtain ⟨j,write,stk⟩ := ok.stack.push (result a) (by omega)
      obtain ⟨k,more,mid⟩ := stk.push (.Properties b 0#usize) (by simp;omega)
      obtain ⟨l,last,out⟩ := mid.push (.Bundle a.opens 0#usize) (by simp;omega)
      have change := diff l
      refine ⟨none,_,_,body_step test read pending family write more last,by simp,
        ⟨out,levels,ok.nodes,?_,?_⟩,.inl (by omega)⟩
      · intro e hit
        simp only [List.mem_cons] at hit
        rcases hit with rfl|rfl|rfl|mem
        · exact opens
        · exact inside
        · exact valid
        exact ok.tail _ mem
      simp only [bound,spare,List.length_cons]
      omega

theorem step (safe : Readable g) (ok : Next g s x xs) : Returns g s x xs := by
  cases x with
  | Body => exact ok.body safe
  | Expression => exact ok.expression
  | Children => exact ok.children safe
  | Bundle => exact ok.bundle
  | Properties => exact ok.properties safe
  | Arms => exact ok.arms

end RustM4.Configured.Absent
