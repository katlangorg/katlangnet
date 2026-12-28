import Proofs.M4.Traversal

/-! Initial inspection, including allocation and the first structural
check. Nothing about an implementation result or memo state is required.
The corollaries cover sharing-free leaves at any arena address. -/

namespace RustM4.Structural

open Aeneas.Std katlang_kernel Ownership RustM2

variable {g : graph.Graph} {depth : Usize} {p : Part} {q : Profile}
  {n : Nat} {s : Option graph.Site}

theorem root (part : Charge g q none p n s) (fits : n ≤ depth.val) :
    ∃ w f, preflight.check g p depth q = run w g ∧
      w.limit = depth ∧ w.profile = q ∧ w.failure = none ∧ Consistent w ∧
      Aligned w.slots ∧ Stack w.work [.More f] ∧
      f.part = p ∧ f.path.nearest = s ∧ f.weight.val = n ∧ f.path.prior.val = n ∧
      f.next = 0#usize ∧ f.longest = 0#usize ∧
      At w p f.slot ∧ w.heights.val[f.slot.val]? = some none := by
  obtain ⟨w,check,mode,cap,clean,ok,index,blank,stack,new⟩ := first g p depth q
  rw [check,resume,clean]
  obtain ⟨work,empty,step⟩ := visit stack clean g
  let a := { w with work }
  have enough := room
  have space : a.heights.val.length < Usize.max := by simp [a,blank]; omega
  obtain ⟨t,prior,m,enter,value,amount,stack,failed,profile,limit,keys,len,valid,marked,_⟩ :=
    discovered (g := g) (p := p) (path := ⟨0#usize,none⟩) (w := a) (n := n) (s := s)
      index ⟨ok.length,ok.bounds,ok.distinct⟩ empty space (by simp; omega) (fun ⟨i,hit⟩ => new p i hit)
      (by simpa [mode,a] using part) (by simpa [cap,a] using fits)
  obtain ⟨j,atJ,get⟩ := marked
  have done : t.failure = none := failed.trans clean
  rw [step _ enter,resume,done]
  refine ⟨t,start p s a prior m,rfl,limit.trans cap,profile.trans mode,done,valid,keys,stack,rfl,
    rfl,amount,by simpa [start] using value,rfl,rfl,?_⟩
  have same : j = alloc.vec.Vec.len a.heights := by
    have length : t.heights.val.length = 1 := by
      rw [len]
      simp [a,blank]
    have bound := valid.bounds _ _ _ atJ
    apply UScalar.eq_of_val_eq
    simp [a,blank]
    omega
  subst j
  exact ⟨atJ,get⟩

theorem leaf (part : Charge g q none p n s) (fits : n ≤ depth.val)
    (terminal : ∀ f : preflight.Frame, f.part = p → f.next = 0#usize → Outgoing g q f none) :
    ∃ h, preflight.check g p depth q = .ok (.Ok h) ∧ h.val = n := by
  obtain ⟨w,f,check,_,mode,clean,ok,_,stack,same,_,value,_,atZero,nil,slot,read⟩ :=
    root part fits
  obtain ⟨work,empty,step⟩ := next stack clean g
  have endAt : Outgoing g w.profile f none := mode.symm ▸ terminal f same atZero
  have run := finish (w := {w with work}) endAt read
  have h := step _ run
  have bottom : Stack (completed {w with work} f).work [] := empty
  rw [check,h,resume]
  have clean : (completed {w with work} f).failure = none := clean
  rw [clean,finish_run _ bottom]
  refine ⟨_,rfl,?_⟩
  simp [completed,nil,value,saturated]
  have upper : depth.val ≤ Usize.max := by
    simp only [Usize.max,Usize.numBits]
    exact Nat.le_sub_one_of_lt depth.hBounds
  omega

theorem literal {i : graph.Node} {e x} (get : g.nodes.val[i.val]? = some e)
    (term : e.term = .Number x) (q : Profile) (fits : 0 < depth.val) :
    preflight.check g (.Expr i) depth q = .ok (.Ok 1#usize) := by
  have cost : frames q e.term = 1 := by simp [term,frames]
  obtain ⟨h,run,size⟩ := leaf (g := g) (q := q) (.expr get) (depth := depth)
    (by omega) (by
      intro f part first
      simp [Outgoing,part,first,preflight.edges.child,preflight.edges.expression,
        (Admit.expr_iff _ _ _).mpr get,term,walk.child])
  have eq : h = 1#usize := by apply UScalar.eq_of_val_eq; simpa using size.trans cost
  rwa [eq] at run

end RustM4.Structural
