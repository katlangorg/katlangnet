import Proofs.M4.SourceSheetSignatureCostAnalysis

/-! The declaration walk sees the root first and its optional child second.
The stack includes no inline visits on either level. -/

namespace RustM4.Sheet.SourceSheetSignatureCost

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution

open Ownership SourceSheetAnswers
open Configured.SourceAnswering (level_iff)

variable {o : Opening} {s u : scope.Scopes} {p : prelude.Prelude} {g : graph.Graph}
  {i : graph.Instance}

private def Children (p : prelude.Prelude) (s : scope.Scopes) : Prop :=
  ∀ (i : graph.Instance) l, i ≠ p.owner → s.levels.val[i.val]? = some l →
    l.children.val = if i = 0#usize then s.order.val.drop 1 else []

private theorem childLists {base math x k c row}
    (outer : Outer g p base math) (start : Initial s g p base math)
    (root : SourceSheetPrograms.Route g k x row c)
    (blank : ∃ v, g.patterns.val[0]? = some v ∧ v.val = [])
    {ts} (path : Ownership.Prefix g p s (firstTask p 0#usize x) u ts) : Children p u := by
  induction path with
  | refl =>
    obtain ⟨l,_,_,_,_,_,_,empty,shape⟩ := start.levels
    intro i a _ get
    simp only [start.order,List.drop_nil,ite_self]
    have mem := List.mem_of_getElem? get
    rw [shape] at mem
    rcases List.mem_or_eq_of_mem_set mem with mem|rfl
    · rcases List.mem_or_eq_of_mem_set mem with mem|rfl
      · cases List.eq_of_mem_replicate mem; exact empty
      exact empty
    exact empty
  | @next v t y todo rest prior ev ih =>
    have phase : Phase g p s x k c v (y :: todo) := by
      clear ih ev
      generalize h : firstTask p 0#usize x = initial at prior
      generalize y :: todo = tasks at prior ⊢
      induction prior with
      | refl => rw [←h]; exact .start
      | next _ step before => exact phase_step outer start root blank before step
    cases ev with
    | shared | present | last | child => exact ih
    | @occurrence n e l r _ _ _ _ here _ record =>
      obtain ⟨w,_,write⟩ := record.levels
      intro i a far get
      rw [record.order]
      rw [write] at get
      by_cases same : r.owner.val = i.val
      · cases UScalar.eq_of_val_eq same
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1] at get
        cases Option.some.inj get
        exact ih _ l far here
      rw [List.getElem?_set_ne same] at get
      exact ih _ _ far get
    | @openLevel e a l top _ _ slot _ reg =>
      obtain ⟨w,b,cs,_,longer,write,_⟩ := reg.placed
      intro i z far get
      rw [write] at get
      rw [reg.order]
      have detail : (container v e = p.owner ∧ v.order.val = []) ∨
          (container v e = 0#usize ∧ v.order.val = [0#usize]) := by
        generalize h : scope.Task.Enter e :: todo = tasks at phase
        cases phase with
        | start => cases h; exact .inl ⟨rfl,start.order⟩
        | wait _ order => cases h; exact .inr ⟨rfl,order⟩
        | done _ _ _ _ quiet => rw [←h] at quiet; cases quiet _ List.mem_cons_self
      by_cases parent : (container v e).val = i.val
      · have anc := slot.ancestor
        rw [parent] at anc
        rw [parent,List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.mp anc).1)] at get
        cases Option.some.inj get
        have eq := UScalar.eq_of_val_eq parent
        rcases detail with ⟨atTop,_⟩|⟨atRoot,order⟩
        · exact (far (eq.symm.trans atTop)).elim
        have same := eq.symm.trans atRoot
        change cs.val = _
        rw [longer,ih i top far anc,order,same]
        rfl
      rw [List.getElem?_set_ne parent] at get
      have keep : z.children.val = if i = 0#usize then v.order.val.drop 1 else [] := by
        by_cases same : e.body.val = i.val
        · cases UScalar.eq_of_val_eq same
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp slot.level).1] at get
          cases Option.some.inj get
          exact ih _ l far slot.level
        rw [List.getElem?_set_ne same] at get
        exact ih _ _ far get
      rw [keep]
      rcases detail with ⟨_,order⟩|⟨eq,_⟩
      · rw [order]; rfl
      have ne : i ≠ 0#usize := fun h => parent (by rw [h,eq])
      simp [ne]

private theorem far {a n base} (outer : Bare g p.owner base)
    (get : g.bodies.val[i.val]? = some a) (out : Bundle g a.output [n]) : i ≠ p.owner := by
  rintro rfl
  obtain ⟨hit,⟨v,x,y⟩,_⟩ := outer
  cases Option.some.inj (get.symm.trans hit)
  obtain ⟨_,read,one⟩ := out
  cases Option.some.inj (x.symm.trans read)
  cases y.symm.trans one

private theorem lists (a : Settled o) : Children o.l.prelude a.u := by
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  obtain ⟨_,_,_,_,outer,start,_,_,_,path,_,_,_,_,_,order,_,levels⟩ := o.start.look.owners
  rw [load.root] at path
  obtain ⟨_,read,path⟩ := path
  cases Option.some.inj (read.symm.trans (way o).body)
  intro i l ne get
  obtain ⟨v,seen,same⟩ := previous a get
  obtain ⟨z,hit,eq⟩ := paired levels.flip seen
  have move := congrArg scope.Level.children same
  change v.children = l.children at move
  rw [←move,eq,(Ownership.Settlement.tracks a.settle).order,order]
  exact childLists outer start (way o) load.blank path i z ne hit

theorem levelAt (a : Settled o) {l} (get : o.s.scopes.levels.val[i.val]? = some l) :
    ∃ v, scope.Scopes.level a.u i = .ok v ∧
      Ownership.Settlement.position v = Ownership.Settlement.position l := by
  have eq := congrArg (fun ls : List scope.Level => ls[i.val]?)
    (Ownership.Settlement.tracks a.settle).levels
  simp only [List.getElem?_map,get,Option.map_some] at eq
  obtain ⟨v,hit,same⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨v,level_iff.mpr hit,same⟩

open signature.equations Configured.Idle

private abbrev loop (s : scope.Scopes) (st : walk.Pending Step) :=
  ordering_loop st s.levels s.order s.earlier s.start s.regions s.unused s.sites s.properties
    s.captures s.inferred s.excluded s.indexed s.module_reads

private def PlainChildren (s : scope.Scopes) (i : graph.Instance) (xs : List graph.Instance) :=
  ∃ l, scope.Scopes.level s i = .ok l ∧ l.children.val = xs ∧
  ∀ j ∈ xs, ∃ d k, scope.Scopes.level s j = .ok d ∧ d.ingress = some (.Member k)

private theorem scheduled {xs st ys} (h : PlainChildren s i xs) (short : xs.length ≤ 1)
    (b : Bool) (nil : Stack st ys) (space : ys.length ≤ 1) :
    ∃ r, schedule st s i b = .ok r ∧ Stack r (if b then ys else xs.map Step.Visit ++ ys) := by
  obtain ⟨l,get,eq,each⟩ := h
  simp only [signature.equations.schedule,get,bind_ok]
  match xs with
  | [] =>
    have zero : alloc.vec.Vec.len l.children = 0#usize :=
      UScalar.eq_of_val_eq (by simp [eq])
    rw [zero,schedule_loop]
    exact ⟨st,by simp,by simpa using nil⟩
  | [j] =>
    have len : alloc.vec.Vec.len l.children = 1#usize :=
      UScalar.eq_of_val_eq (by simp [eq])
    have dec : core.num.Usize.saturating_sub 1#usize 1#usize = 0#usize :=
      UScalar.eq_of_val_eq (by simp [RustM3.sub_val])
    obtain ⟨d,k,read,how⟩ := each j (by simp)
    rw [len,schedule_loop]
    cases b
    · obtain ⟨r,push,ok⟩ := Stack.push nil (.Visit j) (by have := RustM2.room; omega)
      refine ⟨r,?_,by simpa using ok⟩
      simp [lift,dec,fetch,eq,read,how,push]
      rw [schedule_loop]
      simp
    refine ⟨st,?_,nil⟩
    simp [lift,dec,fetch,eq,read,how]
    rw [schedule_loop]
    simp
  | _::_::_ => simp at short

private theorem visit {xs st} (h : PlainChildren s i xs) (short : xs.length ≤ 1)
    (stack : Stack st [.Visit i]) {v : alloc.vec.Vec graph.Instance} (len : v.val.length ≤ 1) :
    ∃ r w, loop s st v = loop s r w ∧ Stack r (xs.map Step.Visit) ∧ w.val = v.val ++ [i] := by
  obtain ⟨a,pop,nil⟩ := Stack.pop stack
  obtain ⟨b,put,entered⟩ := Stack.push nil (.Enter i) (by have := RustM2.room; simp; omega)
  obtain ⟨d,inline,onTop⟩ := scheduled h short true entered (by simp)
  obtain ⟨c,take,empty⟩ := Stack.pop (show Stack d [.Enter i] from onTop)
  obtain ⟨w,add,more⟩ := RustM2.push v i (by have := RustM2.room; omega)
  obtain ⟨r,children,done⟩ := scheduled h short false empty (by simp)
  refine ⟨r,w,?_,by simpa using done,more⟩
  unfold loop
  rw [ordering_loop,pop,bind_ok]
  simp only [uncurry_apply_pair,put,bind_ok,inline]
  rw [ordering_loop,take,bind_ok]
  simp only [uncurry_apply_pair,add,bind_ok,children]

private theorem stop {st} (stack : Stack (α := Step) st []) (s : scope.Scopes) (v) :
    loop s st v = .ok v := by
  rw [loop,ordering_loop,Stack.nil stack]
  simp

theorem ordering (a : Settled o) {v} (run : signature.equations.ordering a.u = .ok v) :
    v.val = a.u.order.val := by
  obtain ⟨_,_,_,_,outer,_,_⟩ := o.start.look.owners
  obtain ⟨l,atRoot,_⟩ := o.order.1.root
  obtain ⟨r,get,_⟩ := levelAt a atRoot
  have root : PlainChildren a.u 0#usize (o.c.map fun d => d.prop.body).toList := by
    refine ⟨r,get,?_,?_⟩
    · rw [lists a _ r (far outer.bindings (way o).body (way o).output) (level_iff.mp get),a.order.1]
      simp
    intro j hit
    cases h : o.c with
    | none => simp [h] at hit
    | some d =>
      simp [h] at hit
      subst j
      obtain ⟨w,seen,_,how⟩ := o.order.1.inner d h
      obtain ⟨z,read,same⟩ := levelAt a seen
      exact ⟨_,_,read,(congrArg scope.Level.ingress same).trans how⟩
  obtain ⟨st,new,blank⟩ := Stack.fresh Step
  obtain ⟨b,put,stack⟩ := Stack.push blank (.Visit 0#usize) (by have := RustM2.room; simp; omega)
  obtain ⟨c,w,step,next,eq⟩ := visit root (by cases o.c <;> simp) stack
    (v := alloc.vec.Vec.new _) (by simp)
  simp [signature.equations.ordering,new,fetch,a.order.1,put] at run
  change loop a.u b (alloc.vec.Vec.new _) = .ok v at run
  rw [step] at run
  rw [a.order.1]
  cases h : o.c with
  | none =>
    simp [h] at next
    rw [stop next] at run
    cases Result.ok_injective run
    exact eq
  | some d =>
    obtain ⟨w₁,seen,_⟩ := o.order.1.inner d h
    obtain ⟨z,read,_⟩ := levelAt a seen
    obtain ⟨_,body,proc,_,ne,_⟩ := (way o).inner d h
    have leaf : PlainChildren a.u d.prop.body [] := by
      refine ⟨z,read,?_,by simp⟩
      rw [lists a _ z (far outer.bindings body proc.output) (level_iff.mp read),ite_eq_right ne]
    simp [h] at next
    obtain ⟨t,u,go,done,last⟩ := visit leaf (by simp) next (v := w) (by simp [eq])
    rw [go,stop done] at run
    cases Result.ok_injective run
    simp [last,eq]

end RustM4.Sheet.SourceSheetSignatureCost
