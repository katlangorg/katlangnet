import Proofs.M4.Finish

namespace RustM4.Structural

open Aeneas.Std katlang_kernel Ownership RustM2

variable {g : graph.Graph} {w : preflight.Walk} {depth : Usize}

def run (w : preflight.Walk) (g : graph.Graph) :=
  preflight.check_loop w.work g w.slots w.heights w.height w.limit w.profile

def resume (w : preflight.Walk) (g : graph.Graph) :=
  match w.failure with
  | none => run w g
  | some problem => .ok (.Err problem)

theorem first (g : graph.Graph) (p : Part) (depth : Usize) (q : Profile) :
    ∃ w, preflight.check g p depth q = resume w g ∧
      w.profile = q ∧ w.limit = depth ∧ w.failure = none ∧ Consistent w ∧
      Aligned w.slots ∧ w.heights.val = [] ∧
      Stack w.work [.Visit p ⟨0#usize,none⟩] ∧ (∀ r i, ¬At w r i) := by
  obtain ⟨work,make,stack⟩ := Stack.fresh preflight.Step
  obtain ⟨table,new,ok,len,exactAt⟩ := Ownership.empty Usize
  obtain ⟨x,call,pushed⟩ := stack.push (.Visit p ⟨0#usize,none⟩) (by have := room; simp; omega)
  have no (i j k : Usize) : ¬Entry table i j k := fun hit => nomatch (exactAt _ _ _).mpr hit
  exact ⟨⟨x,table,alloc.vec.Vec.new _,0#usize,depth,q,none⟩,
    by simp [preflight.check,make,new,call,resume,run],rfl,rfl,rfl,
    ⟨by simp [len],fun _ _ _ hit => (no _ _ _ hit).elim,fun _ _ _ _ _ hit => (no _ _ _ hit).elim⟩,
    ok,rfl,pushed,fun _ _ => no _ _ _⟩

theorem finish_run (g : graph.Graph) (stack : Stack w.work []) :
    run w g = .ok (.Ok w.height) := by
  rw [run,preflight.check_loop,Stack.nil stack,bind_ok]
  rfl

theorem visit {xs p path} (stack : Stack w.work (.Visit p path::xs))
    (clean : w.failure = none) (g : graph.Graph) :
    ∃ work, Stack work xs ∧
      ∀ t, preflight.Walk.enter { w with work } g p path = .ok t →
        run w g = resume t g := by
  obtain ⟨work,pop,ok⟩ := Stack.pop stack
  refine ⟨work,ok,?_⟩
  intro t entered
  rw [run,preflight.check_loop,pop,bind_ok]
  cases w
  simp only at clean
  simp only [clean] at entered
  simp [entered,resume,run]
  cases t.failure <;> rfl

theorem next {xs frame} (stack : Stack w.work (.More frame::xs))
    (clean : w.failure = none) (g : graph.Graph) :
    ∃ work, Stack work xs ∧
      ∀ t, preflight.Walk.next { w with work } g frame = .ok t →
        run w g = resume t g := by
  obtain ⟨work,pop,ok⟩ := Stack.pop stack
  refine ⟨work,ok,?_⟩
  intro t entered
  rw [run,preflight.check_loop,pop,bind_ok]
  cases w
  simp only at clean
  simp only [clean] at entered
  simp [entered,resume,run]
  cases t.failure <;> rfl

theorem limit {q p n s} (part : Charge g q none p n s)
    (bound : depth.val < Usize.max) (small : depth.val < n) :
    preflight.check g p depth q = .ok (.Err (.Depth depth s)) := by
  obtain ⟨w,check,mode,cap,clean,_,ok,_,stack,new⟩ := first g p depth q
  rw [check,resume,clean]
  obtain ⟨work,_,step⟩ := visit stack clean g
  let a := { w with work }
  have over : a.limit.val < (0#usize).val + n := by simpa [a,cap] using small
  have entered := excessive (w := a) (p := p) (path := ⟨0#usize,none⟩) (n := n) (s := s)
    (by simpa [a,cap] using bound) ok (fun ⟨i,hit⟩ => new p i hit) (by simpa [a,mode] using part) over
  rw [step _ entered]
  simp [resume,a,cap]

end RustM4.Structural
