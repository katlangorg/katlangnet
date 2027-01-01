import Proofs.M4.SourceRootingChanges

/-! A list with its changed parameters. Every list inside it is visited once, and a copy is made only after its length
is paid for. A copy may open other groups than its source, but both have the same length and so do the walks through
them. -/

namespace RustM4.Configured.SourceRooting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing SourceReplaying

variable {g a b : graph.Graph} {ns : List Nat} {m : budget.Meter} {n j M N H P L T z : Nat} {c d l : graph.Patterns}
  {t : scope.Index graph.Pattern} {k : scope.Index graph.Patterns} {ps qs xs : List graph.Pattern}
  {p q r : graph.Pattern}

/-- The list `c` is a copy of the list `d`: both have one length, and so do the walks through them. -/
def Copied (a : graph.Graph) (d c : graph.Patterns) : Prop :=
  ∃ (v w : alloc.vec.Vec graph.Pattern) (xs ys : List graph.Pattern), a.patterns.val[d.val]? = some v ∧
    a.patterns.val[c.val]? = some w ∧ v.val.length = w.val.length ∧ Patterns.Expansion a v.val xs ∧
      Patterns.Expansion a w.val ys ∧ xs.length = ys.length

private theorem Copied.adds (e : Copied a d c) (more : Adds a b) : Copied b d c := by
  obtain ⟨v,w,xs,ys,one,two,size,left,right,same⟩ := e
  exact ⟨v,w,xs,ys,more.kept one,more.kept two,size,more.expansion left,more.expansion right,same⟩

private theorem Copied.refl (shelf : Shelf a M N) (low : l.val < a.patterns.val.length) : Copied a l l := by
  have read := List.getElem?_eq_getElem low
  obtain ⟨xs,walk,_⟩ := shelf.finite _ (List.mem_of_getElem? read)
  exact ⟨_,_,xs,xs,read,read,rfl,walk,walk,rfl⟩

/-- A copy of a bounded list is bounded. -/
theorem Copied.joint (e : Copied a l c) (j : Joint a N H l) : Joint a N H c := by
  obtain ⟨v,w,xs,ys,one,two,size,left,right,same⟩ := e
  refine ⟨(List.getElem?_eq_some_iff.mp two).1,fun u zs read walk => ?_⟩
  cases Option.some.inj (two.symm.trans read)
  have := j.walk v xs one left
  rw [walk.unique right,← same,← size]
  exact this

/-- An item of a copy: the same group or none, or the copy of the group. -/
private def Item (a : graph.Graph) (p q : graph.Pattern) : Prop :=
  Patterns.child p = Patterns.child q ∨ ∃ d c, Patterns.child p = some d ∧ Patterns.child q = some c ∧ Copied a d c

private theorem Item.twin (e : Item a p q) (same : Twin q r) : Item a p r := by
  rcases e with e | ⟨d,c,one,two,e⟩
  · exact .inl (e.trans same.1)
  · exact .inr ⟨d,c,one,same.1.symm.trans two,e⟩

/-- Items that match give walks of one length. -/
private theorem matched (e : Patterns.Expansion a ps xs) : ∀ {qs}, List.Forall₂ (Item a) ps qs →
    ∃ ys, Patterns.Expansion a qs ys ∧ xs.length = ys.length := by
  induction e with
  | empty => intro qs same; cases same; exact ⟨[],.empty,rfl⟩
  | @node p ps children below rest here one _ _ two =>
    intro qs same
    cases same with
    | @cons _ q _ qs item items =>
      obtain ⟨ys,after,size⟩ := two items
      rcases item with eq | ⟨d,c,opens,leads,copy⟩
      · refine ⟨q::(below ++ ys),.node (by rw [← eq]; exact here) one after,?_⟩
        simp only [List.length_cons,List.length_append,size]
      · obtain ⟨v,w,us,vs,read,stored,_,left,right,same⟩ := copy
        rw [opens] at here
        obtain ⟨v',read',rfl⟩ := here
        cases Option.some.inj (read.symm.trans read')
        refine ⟨q::(vs ++ ys),.node (by rw [leads]; exact ⟨w,stored,rfl⟩) right after,?_⟩
        rw [one.unique left]
        simp only [List.length_cons,List.length_append,size,same]

private theorem one_of_all {ps : List graph.Pattern} (all : Listed ns ps) (mem : p ∈ ps) : Listed ns [p] := by
  intro q hit
  rw [List.mem_singleton] at hit
  exact hit ▸ all p mem

private theorem all_of_one (all : Listed ns ps) (one : Listed ns [p]) : Listed ns (ps ++ [p]) := all.append one

private theorem item_runs (good : Listed ns [p]) (change : Changed ns n t) (copies : Tabled k (Copied a) j) :
    signature.origins.nested.item t k p ⦃ o => ∀ q, o = some q → Item a p q ∧ Listed ns [q] ⦄ := by
  have group : ∀ d, Patterns.child p = some d → (do
      let o1 ← signature.shapes.child p
      match o1 with
      | none => ok none
      | some old =>
        let o2 ← scope.Index.get k old 0#usize
        match o2 with
        | none => ok none
        | some id =>
          let p1 ← signature.origins.nested.regroup p id
          ok (some p1)) ⦃ o => ∀ q, o = some q → Item a p q ∧ Listed ns [q] ⦄ := by
    intro d down
    rw [child_run,bind_ok,down]
    refine WP.spec_bind (copies.found d) ?_
    intro o2 known
    cases o2 with
    | none => exact returns rfl fun q no => (nomatch no)
    | some id =>
      have copy := known id rfl
      refine WP.spec_bind (Pₘ := fun q => Patterns.child q = some id ∧ q.written = p.written) ?_ ?_
      · unfold signature.origins.nested.regroup
        cases kind : p.kind <;> first
          | (simp [Patterns.child,kind] at down; done)
          | exact returns rfl ⟨by simp [Patterns.child],rfl⟩
      rintro q ⟨child,place⟩
      refine returns rfl fun r eq => ?_
      cases eq
      refine ⟨.inr ⟨d,id,down,child,copy⟩,fun r mem => ?_⟩
      rw [List.mem_singleton] at mem
      subst mem
      exact ⟨fun x eq => by (rw [child_spells child] at eq; cases eq),place ▸ (good p List.mem_cons_self).2⟩
  have leaf : Patterns.child p = none → (do
      let o1 ← signature.shapes.child p
      match o1 with
      | none => ok none
      | some old =>
        let o2 ← scope.Index.get k old 0#usize
        match o2 with
        | none => ok none
        | some id =>
          let p1 ← signature.origins.nested.regroup p id
          ok (some p1)) ⦃ o => ∀ q, o = some q → Item a p q ∧ Listed ns [q] ⦄ := by
    intro none'
    rw [child_run,bind_ok,none']
    exact returns rfl fun q no => (nomatch no)
  unfold signature.origins.nested.item
  cases kind : p.kind
  case Bind b0 =>
    simp only
    refine WP.spec_bind (change.found b0.name) ?_
    intro o known
    cases o with
    | none => exact leaf (by simp [Patterns.child,kind])
    | some q =>
      refine returns rfl fun r eq => ?_
      cases eq
      obtain ⟨⟨b1,kind1⟩,good1⟩ := known q rfl
      exact ⟨.inl (by simp [Patterns.child,kind,kind1]),good1⟩
  case Sequence d => exact group d (by simp [Patterns.child,kind])
  case List d => exact group d (by simp [Patterns.child,kind])
  case Unpack d => exact group d (by simp [Patterns.child,kind])
  all_goals exact leaf (by simp [Patterns.child,kind])

private theorem finish_loop (change : Changed ns n t) (copies : Tabled k (Copied a) j) :
    ∀ (ps done : List graph.Pattern) (it : core.slice.iter.Iter graph.Pattern) (b : Bool) (items : alloc.vec.Vec graph.Pattern),
      Rest it ps → List.Forall₂ (Item a) done items.val → Listed ns items.val → done.length + ps.length ≤ Usize.max →
      Listed ns ps → signature.origins.nested.finish_loop it t k b items
        ⦃ _b r => List.Forall₂ (Item a) (done ++ ps) r.val ∧ Listed ns r.val ⦄ := by
  intro ps
  induction ps with
  | nil =>
    intro done it b items rest same good _ _
    rw [signature.origins.nested.finish_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨by simpa using same,good⟩
  | cons p ps ih =>
    intro done it b items rest same good room all
    simp only [List.length_cons] at room
    obtain ⟨i,next,rest'⟩ := more rest
    have size := same.length_eq
    have later : Listed ns ps := fun q mem => all q (List.mem_cons_of_mem _ mem)
    have here := one_of_all all List.mem_cons_self
    have add : ∀ (b : Bool) (q : graph.Pattern), Item a p q → Listed ns [q] → (do
        let items1 ← alloc.vec.Vec.push items q
        signature.origins.nested.finish_loop i t k b items1)
          ⦃ _b r => List.Forall₂ (Item a) (done ++ p::ps) r.val ∧ Listed ns r.val ⦄ := by
      intro b q item fine
      obtain ⟨w,push,eq⟩ := RustM2.push items q (by omega)
      rw [push,bind_ok]
      have := ih (done ++ [p]) i b w rest' (by rw [eq]; exact List.rel_append same (.cons item .nil))
        (by rw [eq]; exact all_of_one good fine) (by simp only [List.length_append,List.length_singleton]; omega) later
      simpa using this
    rw [signature.origins.nested.finish_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    refine WP.spec_bind (item_runs here change copies) ?_
    intro o made
    cases o with
    | none => exact add b p (.inl rfl) here
    | some q => exact add true q (made q rfl).1 (made q rfl).2

/-- The program and the copies while the lists inside one list are copied. `z` more lists are free. -/
private structure Copying (g : graph.Graph) (M N P L z : Nat) (ns : List Nat) (a : graph.Graph) (k : scope.Index graph.Patterns)
    (m : budget.Meter) (n : Nat) : Prop where
  adds : Adds g a
  home : Worded a M N ns
  lists : a.patterns.val.length ≤ L
  clean : m.failure = none → a.patterns.val.length + (m.max_storage.val - m.storage.val) + z ≤ P
  copies : Tabled k (Copied a) n

private theorem Copying.later {u : budget.Meter} (e : Copying g M N P L z ns a k m n) (more : Later m u) (wide : n ≤ j) :
    Copying g M N P L z ns a k u j := by
  refine ⟨e.adds,e.home,e.lists,fun clear => ?_,e.copies.mono (fun _ _ q => q) wide⟩
  have := e.clean (more.clean clear)
  have := more.storage
  rw [more.max_storage]
  omega

private theorem finish_runs (e : Copying g M N P L z ns a k m j) (change : Changed ns n t) (high : P ≤ L)
    (wide : L < Usize.max) (far : M < Usize.max) (room : j < Usize.max) (low : d.val < a.patterns.val.length) :
    signature.origins.nested.finish a t k d m ⦃ b k' u => Copying g M N P L z ns b k' u (j+1) ∧ Later m u ∧ Adds a b ⦄ := by
  unfold signature.origins.nested.finish
  step with items_low low as ⟨s,v,read,eq⟩
  have mem := List.mem_of_getElem? read
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  refine WP.spec_bind (finish_loop change e.copies v.val [] _ false _ (by rw [← eq]; exact rest_start s) (by simp) (by simp [Listed])
    (by simp) (e.home.names v mem)) ?_
  rintro ⟨b1,items⟩ ⟨same,good⟩
  simp only [List.nil_append,uncurry_apply_pair] at same good ⊢
  have stay := e.later (.refl m) (Nat.le_succ j)
  split
  swap
  · exact returns rfl ⟨stay,.refl m,.refl a⟩
  obtain ⟨xs,walk,short⟩ := e.home.shelf.finite v mem
  have size := same.length_eq
  have long := SourceScheduledRewriting.expansion_long walk
  have one : (1#usize).val = 1 := rfl
  have len : (alloc.vec.Vec.len items).val = items.val.length := by simp
  have cost : (core.num.Usize.saturating_add (alloc.vec.Vec.len items) 1#usize).val = items.val.length + 1 := by
    rw [RustM3.add_val _ _ (by rw [len,one]; omega),len,one]
  simp only [lift,bind_ok]
  refine WP.spec_bind (SourceChoosing.allocate_runs m _) ?_
  rintro ⟨paid,m1⟩ ⟨later,yes,_⟩
  simp only [uncurry_apply_pair] at later yes ⊢
  split
  swap
  · exact returns rfl ⟨e.later later (Nat.le_succ j),later,.refl a⟩
  rename_i on
  obtain ⟨clear,grown,most⟩ := yes on
  rw [cost] at grown most
  have most := most (by omega)
  have cap := e.clean (later.clean clear)
  have few := e.lists
  refine WP.spec_bind (signature_runs a items (by omega)) ?_
  rintro ⟨id,b⟩ laid
  simp only [uncurry_apply_pair] at laid ⊢
  obtain ⟨w,stored,twins⟩ := laid.added
  have match' : List.Forall₂ (Item a) v.val w.val := by
    have : ∀ {ps qs rs : List graph.Pattern}, List.Forall₂ (Item a) ps qs → List.Forall₂ Twin qs rs → List.Forall₂ (Item a) ps rs := by
      intro ps qs rs one
      induction one generalizing rs with
      | nil => intro two; cases two; exact .nil
      | cons item _ ih => intro two; cases two with | cons twin rest => exact .cons (item.twin twin) (ih rest)
    exact this same twins
  obtain ⟨ys,walk1,equal⟩ := matched walk match'
  have adds : Adds a b := ⟨laid.program,by rw [stored]; exact List.prefix_append ..⟩
  obtain ⟨_,home⟩ := e.home.more laid.program stored (adds.expansion walk1) (by omega) (good.twin twins)
  have here : b.patterns.val[id.val]? = some w := by rw [stored,laid.place]; simp
  have copy : Copied b d id := ⟨v,w,xs,ys,adds.kept read,here,match'.length_eq,adds.expansion walk,adds.expansion walk1,equal⟩
  refine WP.spec_bind ((e.copies.mono (fun _ _ q => q.adds adds) le_rfl).noted d copy room) ?_
  rintro ⟨_,k1⟩ tabled
  simp only [uncurry_apply_pair] at tabled ⊢
  have count : b.patterns.val.length = a.patterns.val.length + 1 := by rw [stored]; simp
  refine returns rfl ⟨⟨e.adds.trans adds,home,by rw [count]; omega,fun _ => ?_,tabled⟩,later,adds⟩
  rw [count,later.max_storage,grown]
  omega

/-- The rounds that the work on the stack still needs. A visit opens a list, and each list inside it is visited
after it. -/
private inductive Todo (a : graph.Graph) : List signature.origins.nested.Step → Nat → Prop where
  | nil : Todo a [] 0
  | visit {d : graph.Patterns} {fs : List signature.origins.nested.Step} {k n : Nat} : Patterns.Size a d k → Todo a fs n →
      Todo a (.Visit d::fs) (2 * k + 2 + n)
  | finish {d : graph.Patterns} {fs : List signature.origins.nested.Step} {n : Nat} : d.val < a.patterns.val.length →
      Todo a fs n → Todo a (.Finish d::fs) (1 + n)

private theorem Todo.adds {fs : List signature.origins.nested.Step} (e : Todo a fs n) (more : Adds a b) : Todo b fs n := by
  induction e with
  | nil => exact .nil
  | visit size _ ih =>
    obtain ⟨v,ps,read,walk,same⟩ := size
    exact .visit ⟨v,ps,more.kept read,more.expansion walk,same⟩ ih
  | finish low _ ih => exact .finish (lt_of_lt_of_le low more.count) ih

private theorem Todo.size {fs : List signature.origins.nested.Step} (e : Todo a fs n) : fs.length ≤ n := by
  induction e with
  | nil => simp
  | visit _ _ ih => simp only [List.length_cons]; omega
  | finish _ _ ih => simp only [List.length_cons]; omega

private theorem inside_loop (top : T < Usize.max) (e : Patterns.Expansion a ps xs) :
    ∀ (it : core.slice.iter.Iter graph.Pattern) (work : walk.Pending signature.origins.nested.Step)
      (fs : List signature.origins.nested.Step) (n : Nat), Rest it ps → RustM4.Stack work fs → Todo a fs n →
      n + 2 * xs.length ≤ T → signature.origins.nested.replaced_loop0_loop0 it work
        ⦃ w => ∃ fs' n', RustM4.Stack w fs' ∧ Todo a fs' n' ∧ n' ≤ n + 2 * xs.length ⦄ := by
  induction e with
  | empty =>
    intro it work fs n rest stack todo _
    rw [signature.origins.nested.replaced_loop0_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨fs,n,stack,todo,by simp⟩
  | @node p ps children below after here one _ _ ih =>
    intro it work fs n rest stack todo room
    simp only [List.length_cons,List.length_append] at room ⊢
    obtain ⟨i,next,rest'⟩ := more rest
    have few := todo.size
    rw [signature.origins.nested.replaced_loop0_loop0.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    rw [child_run,bind_ok]
    cases down : Patterns.child p with
    | none =>
      refine WP.spec_mono (ih i work fs n rest' stack todo (by omega)) ?_
      rintro w ⟨fs',n',s,t,less⟩
      exact ⟨fs',n',s,t,by omega⟩
    | some d =>
      rw [down] at here
      obtain ⟨v,read,rfl⟩ := here
      obtain ⟨w,push,stack1⟩ := stack.push (.Visit d) (by omega)
      simp only
      rw [push,bind_ok]
      refine WP.spec_mono (ih i w _ _ rest' stack1 (.visit ⟨v,below,read,one,rfl⟩ todo) (by omega)) ?_
      rintro w ⟨fs',n',s,t,less⟩
      exact ⟨fs',n',s,t,by omega⟩

private theorem replaced_loop (change : Changed ns n t) (high : P ≤ L) (wide : L < Usize.max) (far : M < Usize.max)
    (top : T < Usize.max) :
    ∀ (i : Nat) (fs : List signature.origins.nested.Step) (work : walk.Pending signature.origins.nested.Step)
      (a : graph.Graph) (m : budget.Meter) (k : scope.Index graph.Patterns) (v : scope.Index Unit) (c : Nat),
      RustM4.Stack work fs → Todo a fs i → Copying g M N P L z ns a k m c → Aligned v → v.entries.val.length ≤ c →
      c + i ≤ T → signature.origins.nested.replaced_loop0 work a t m k v
        ⦃ b u k' => Copying g M N P L z ns b k' u T ∧ Later m u ⦄ := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro fs work a m k v c stack todo e table few room
    rw [signature.origins.nested.replaced_loop0.eq_def]
    cases todo with
    | nil =>
      rw [RustM4.Stack.nil stack,bind_ok]
      exact returns rfl ⟨e.later (.refl m) (by omega),.refl m⟩
    | @finish d fs n low rest =>
      obtain ⟨work1,pop,stack1⟩ := RustM4.Stack.pop stack
      rw [pop,bind_ok]
      simp only [uncurry_apply_pair]
      refine WP.spec_bind (finish_runs e change high wide far (by omega) low) ?_
      rintro ⟨b,k1,m1⟩ ⟨e1,later,adds⟩
      simp only [uncurry_apply_pair] at e1 later adds ⊢
      refine WP.spec_mono (ih n (by omega) fs work1 b m1 k1 v (c+1) stack1 (rest.adds adds) e1 table (by omega) (by omega)) ?_
      rintro ⟨b',u,k'⟩ ⟨x,y⟩
      exact ⟨x,later.trans y⟩
    | @visit d fs s n size rest =>
      obtain ⟨work1,pop,stack1⟩ := RustM4.Stack.pop stack
      rw [pop,bind_ok]
      simp only [uncurry_apply_pair]
      refine WP.spec_bind (noted table d 0#usize () (by omega)) ?_
      rintro ⟨fresh,v1⟩ ⟨table1,few1⟩
      simp only [uncurry_apply_pair] at table1 few1 ⊢
      have skip : ∀ m1, Later m m1 → signature.origins.nested.replaced_loop0 work1 a t m1 k v1
          ⦃ b u k' => Copying g M N P L z ns b k' u T ∧ Later m u ⦄ := by
        intro m1 later
        refine WP.spec_mono (ih n (by omega) fs work1 a m1 k v1 (c+1) stack1 rest (e.later later (Nat.le_succ c)) table1
          (by omega) (by omega)) ?_
        rintro ⟨b',u,k'⟩ ⟨x,y⟩
        exact ⟨x,later.trans y⟩
      split
      swap
      · exact skip m (.refl m)
      obtain ⟨w,xs,read,walk,rfl⟩ := size
      have low := (List.getElem?_eq_some_iff.mp read).1
      step with items_low low as ⟨items,w',read',eq⟩
      cases Option.some.inj (read.symm.trans read')
      refine WP.spec_bind (SourceChoosing.read_runs m (Slice.len items)) ?_
      rintro ⟨b1,m1⟩ ⟨later,_⟩
      simp only [uncurry_apply_pair] at later ⊢
      split
      swap
      · exact skip m1 later
      have size := rest.size
      obtain ⟨work2,push,stack2⟩ := RustM4.Stack.push stack1 (.Finish d) (by omega)
      rw [push,bind_ok]
      simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
      refine WP.spec_bind (inside_loop top walk _ work2 _ _ (by rw [← eq]; exact rest_start items) stack2 (.finish low rest)
        (by omega)) ?_
      rintro work3 ⟨fs',n',stack3,todo3,less⟩
      refine WP.spec_mono (ih n' (by omega) fs' work3 a m1 k v1 (c+1) stack3 todo3 (e.later later (Nat.le_succ c)) table1
        (by omega) (by omega)) ?_
      rintro ⟨b',u,k'⟩ ⟨x,y⟩
      exact ⟨x,later.trans y⟩

/-- What replacing the parameters of the list `l` leaves. -/
structure Replaced (g : graph.Graph) (M N P L z : Nat) (ns : List Nat) (m : budget.Meter) (l c : graph.Patterns)
    (h : graph.Graph) (u : budget.Meter) : Prop where
  adds : Adds g h
  home : Worded h M N ns
  lists : h.patterns.val.length ≤ L
  clean : u.failure = none → h.patterns.val.length + (u.max_storage.val - u.storage.val) + z ≤ P
  later : Later m u
  copied : Copied h l c

/-- **The copy of a list with changed parameters.** A list is visited once, and a copy is made only when its length plus
one is paid for. So a clean meter bounds the lists. The result has the length of its source, and so has the walk
through it. -/
theorem source_lists_replaced (home : Worded g M N ns) (wide : 2 * M + 2 < Usize.max) (high : P ≤ L) (far : L < Usize.max)
    (lists : g.patterns.val.length ≤ L)
    (clean : m.failure = none → g.patterns.val.length + (m.max_storage.val - m.storage.val) + z ≤ P)
    (change : Changed ns n t) (low : l.val < g.patterns.val.length) :
    signature.origins.nested.replaced g l t m ⦃ c h u => Replaced g M N P L z ns m l c h u ⦄ := by
  have read := List.getElem?_eq_getElem low
  obtain ⟨xs,walk,short⟩ := home.shelf.finite _ (List.mem_of_getElem? read)
  obtain ⟨copies,run1,table1,empty1,none1⟩ := Ownership.empty graph.Patterns
  obtain ⟨visited,run2,table2,empty2,_⟩ := Ownership.empty Unit
  obtain ⟨work,run3,stack⟩ := RustM4.Stack.fresh signature.origins.nested.Step
  obtain ⟨work1,run4,stack1⟩ := RustM4.Stack.push stack (.Visit l) (by simp; omega)
  unfold signature.origins.nested.replaced
  rw [run1,bind_ok,run2,bind_ok,run3,bind_ok,run4,bind_ok]
  refine WP.spec_bind (replaced_loop (T := 2 * M + 2) change high far (by omega) wide (2 * xs.length + 2 + 0) _ work1 g m copies visited 0
    stack1 (.visit ⟨_,xs,read,walk,rfl⟩ .nil) ⟨.refl g,home,lists,clean,⟨table1,by simp [empty1],fun a x hit =>
      (nomatch (none1 a _ x).mpr hit)⟩⟩ table2 (by simp [empty2]) (by omega)) ?_
  rintro ⟨h,u,copies1⟩ ⟨e,later⟩
  simp only [uncurry_apply_pair] at e later ⊢
  refine WP.spec_bind (e.copies.found l) ?_
  intro o known
  cases o with
  | none => exact returns rfl ⟨e.adds,e.home,e.lists,e.clean,later,.refl e.home.shelf (lt_of_lt_of_le low e.adds.count)⟩
  | some c => exact returns rfl ⟨e.adds,e.home,e.lists,e.clean,later,known c rfl⟩

end RustM4.Configured.SourceRooting
