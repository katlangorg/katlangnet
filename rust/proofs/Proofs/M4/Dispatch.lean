import Proofs.M4.Propagate

namespace RustM4.Access

open Aeneas.Std katlang_kernel

variable {d : Network} {i : Slot} {n : Need} {q p : Port}
variable {f g : Flow} {xs ys : List Job} {w : walk.Pending Job}

def removed (f : Flow) (w : walk.Pending Job) := {f with work := w}

theorem Frontier.pop (h : Frontier d f ((i,n)::xs)) (stack : Stack w xs) :
    Current d (removed f w) xs := by
  refine ⟨⟨h.links,h.rows,h.distinct,h.keys,h.index,h.address,h.counts,h.stored,h.sound,
    h.fit,h.storage⟩,stack,?_,fun a b mem => h.tasks a b (List.mem_cons_of_mem _ mem)⟩
  have := h.length
  simp only [List.length_cons] at this
  change 2 * xs.length ≤ f.clock.storage.val
  omega

theorem Frontier.next (h : Frontier d f ((i,n)::xs)) (cur : Current d g ys)
    (adds : Adds f xs g ys) (satisfied : ClosedAt d g i n) : Frontier d g ys := by
  refine ⟨cur,fun j a seed => adds.holds _ _ (h.initial j a seed),?_⟩
  intro j a hold
  rcases adds.more j a hold with old | new
  · rcases h.pending j a old with still | closed
    · rcases List.mem_cons.mp still with eq|oldJob
      · cases eq
        exact .inr satisfied
      exact .inl (adds.waiting _ _ oldJob)
    exact .inr (fun b route allow => adds.holds _ _ (closed b route allow))
  exact .inl new

def remaining (f : Flow) := f.clock.max_work.val - f.clock.work.val

theorem dispatch (valid : Routed d) (h : Frontier d f ((i,n)::xs)) (stack : Stack w xs)
    {t : budget.Meter} (spent : budget.Meter.spend f.clock 1#usize = .ok (true,t)) :
    ∃ g, exposure.settle.Flow.propagate {f with clock := t,work := w} i n = .ok g ∧
      (Interrupted d g ∨ ∃ ys, Frontier d g ys ∧ g.clock.failure = none ∧ remaining g < remaining f) := by
  have present := h.tasks i n (by simp)
  have source := h.sound i n present
  have inside := source.bound valid
  have read := List.getElem?_eq_getElem inside
  obtain ⟨start,adds⟩ := (h.pop stack).step spent
  obtain ⟨g,run,result⟩ := propagate valid start (step spent).1 source read
    (k := 0#usize) (js := d.ports[i.val].readers.val) (by simp)
  refine ⟨g,run,?_⟩
  rcases result with abort | ⟨ys,final,ok,growth,after⟩
  · exact .inl abort
  have more : Adds f xs g ys := by
    obtain ⟨holds,waiting,plus,l,r⟩ := adds.trans growth
    exact ⟨holds,waiting,plus,l,r⟩
  refine .inr ⟨ys,h.next final more ?_,ok,?_⟩
  · rintro j ⟨p,atI,member⟩ applied
    cases Option.some.inj (atI.symm.trans read)
    exact after j member applied
  · obtain ⟨lt,limit,_⟩ := (step spent).2.2.2
    have le : t.work.val ≤ g.clock.work.val := growth.time
    unfold remaining
    rw [←more.bound]
    omega

end RustM4.Access
