import Proofs.M4.SourceSealingWalks

/-! Which selected lists can require arguments. Every demanded position adds at most two readers,
and a key waits at most once. -/

namespace RustM4.Configured.SourceSealing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceChoosing SourceScheduledSettlement

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {R : graph.Node → Prop} {W : graph.Instance → Nat} {c : signature.Selection}

/-- One stored value is replaced. -/
private theorem replaced {α : Type} {l : List α} {i : Nat} {x : α} (read : l[i]? = some x) (y : α) :
    ∃ a b, l = a ++ x::b ∧ l.set i y = a ++ y::b := by
  obtain ⟨low,rfl⟩ := List.getElem?_eq_some_iff.mp read
  refine ⟨l.take i,l.drop (i+1),?_,?_⟩
  · rw [List.getElem_cons_drop,List.take_append_drop]
  · rw [List.set_eq_take_append_cons_drop,ite_eq_left low]

/-- The entries of `k` equations. At most `b` keys wait or can still become possible, and the
entries have at most `n` readers. -/
private structure Mapped (k b n : Nat) (p : signature.roles.potential.Potential) : Prop where
  size : p.entries.val.length = k
  work : ∃ ks, RustM4.Stack p.work ks ∧ ks.length + p.entries.val.countP (fun e => !e.possible) ≤ b
  readers : (p.entries.val.map fun e => e.readers.val.length).sum ≤ n

private theorem slot {p : signature.roles.potential.Potential} (k : signature.Key) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice signature.roles.potential.Entry)
      p.entries.slice k = .ok (p.entries.val[k.val]?,p.entries.slice.set_opt k) := RustM3.update _ _

private theorem still (p : signature.roles.potential.Potential) (k : signature.Key) :
    (⟨p.entries.slice.set_opt k none⟩ : alloc.vec.Vec _) = p.entries :=
  RustM3.Slots.untouched _ _

/-- A key becomes possible once, and then it waits. The readers stay. -/
private theorem record_runs {p : signature.roles.potential.Potential} {k b n : Nat} (h : Mapped k b n p)
    (wide : b ≤ Usize.max) (key : signature.Key) :
    signature.roles.potential.Potential.record p key ⦃ q => Mapped k b n q ∧
      q.entries.val.map (fun e => e.readers) = p.entries.val.map (fun e => e.readers) ⦄ := by
  obtain ⟨size,⟨ks,stack,few⟩,readers⟩ := h
  unfold signature.roles.potential.Potential.record
  simp only [lift,bind_ok,alloc.vec.Vec.deref_mut,slot,uncurry_apply_pair]
  cases read : p.entries.val[key.val]? with
  | none =>
    dsimp only
    rw [still]
    exact returns rfl ⟨⟨size,⟨ks,stack,few⟩,readers⟩,rfl⟩
  | some e =>
    dsimp only
    split
    · have same : (⟨p.entries.slice.set_opt key (some e)⟩ : alloc.vec.Vec _) = p.entries := by
        apply alloc.vec.Vec.ext
        change (RustM3.write p.entries key e).val = p.entries.val
        rw [RustM3.write_val]
        obtain ⟨a,d,split,set⟩ := replaced read e
        rw [set,split]
      rw [same]
      exact returns rfl ⟨⟨size,⟨ks,stack,few⟩,readers⟩,rfl⟩
    · rename_i no
      obtain ⟨a,d,split,set⟩ := replaced read {e with possible := true}
      have count : p.entries.val.countP (fun e => !e.possible) =
          a.countP (fun e => !e.possible) + (d.countP (fun e => !e.possible) + 1) := by
        rw [split,List.countP_append,List.countP_cons_of_pos (by simpa using no)]
      step with stacked stack (by omega) as ⟨w,pile⟩
      have value : (RustM3.write p.entries key {e with possible := true}).val =
          a ++ {e with possible := true}::d := by rw [RustM3.write_val,set]
      change Mapped k b n ⟨RustM3.write p.entries key {e with possible := true},w⟩ ∧
        (RustM3.write p.entries key {e with possible := true}).val.map _ = _
      refine ⟨⟨?_,⟨_,pile,?_⟩,?_⟩,?_⟩
      · rw [←size]; simp [RustM3.write_val]
      · dsimp only
        rw [value,List.countP_append,List.countP_cons_of_neg (by simp)]
        simp only [List.length_cons]
        omega
      · dsimp only
        rw [value]
        rw [split] at readers
        simpa using readers
      · rw [value,split]
        simp

/-- One more reader. -/
private theorem trace_runs {p : signature.roles.potential.Potential} {k b n : Nat} (h : Mapped k b n p)
    (room : n < Usize.max) (reader source : signature.Key) :
    signature.roles.potential.Potential.trace p reader source ⦃ q => Mapped k b (n+1) q ⦄ := by
  obtain ⟨size,⟨ks,stack,few⟩,readers⟩ := h
  unfold signature.roles.potential.Potential.trace
  simp only [lift,bind_ok,alloc.vec.Vec.deref_mut,slot,uncurry_apply_pair]
  cases read : p.entries.val[source.val]? with
  | none =>
    dsimp only
    rw [still]
    exact returns rfl ⟨size,⟨ks,stack,few⟩,Nat.le_succ_of_le readers⟩
  | some e =>
    dsimp only
    obtain ⟨a,d,split,_⟩ := replaced read e
    have one : e.readers.val.length ≤ n := by
      rw [split] at readers
      simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at readers
      omega
    obtain ⟨v,push,grown⟩ := RustM2.push e.readers reader (by omega)
    rw [push,bind_ok]
    obtain ⟨a,d,split,set⟩ := replaced read {e with readers := v}
    have value : (RustM3.write p.entries source {e with readers := v}).val =
        a ++ {e with readers := v}::d := by rw [RustM3.write_val,set]
    refine returns (x := ⟨RustM3.write p.entries source {e with readers := v},p.work⟩) rfl ⟨?_,⟨ks,stack,?_⟩,?_⟩
    · rw [←size]; simp [RustM3.write_val]
    · dsimp only
      rw [value]
      rw [split] at few
      simpa only [List.countP_append,List.countP_cons] using few
    · dsimp only
      rw [value]
      rw [split] at readers
      simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,grown,List.length_append,
        List.length_singleton] at readers ⊢
      omega

private theorem Mapped.weaken {k b n n' : Nat} {p : signature.roles.potential.Potential} (h : Mapped k b n p)
    (le : n ≤ n') : Mapped k b n' p := ⟨h.size,h.work,h.readers.trans le⟩

/-- A callee that can require arguments makes the key possible, and a list that is selected
later waits for it. -/
private theorem consider_runs (good : Good g c) {p : signature.roles.potential.Potential} {k b n : Nat}
    (h : Mapped k b n p) (wide : b ≤ Usize.max) (room : n < Usize.max) (key : signature.Key) {i : graph.Instance}
    (low : i.val < g.bodies.val.length) (runtime : Bool) :
    signature.roles.potential.Potential.consider p g c key i runtime ⦃ q => Mapped k b (n+1) q ⦄ := by
  have noted : signature.roles.potential.Potential.record p key ⦃ q => Mapped k b (n+1) q ⦄ :=
    WP.spec_mono (record_runs h wide key) fun _ ok => ok.1.weaken (by omega)
  have same := h.weaken (by omega : n ≤ n+1)
  unfold signature.roles.potential.Potential.consider
  step with peer_runs good low as ⟨o,peer⟩
  split
  · step with contract_good good low as ⟨o,list⟩
    split
    · exact returns rfl same
    · step with requires_low (list _ rfl) as ⟨yes⟩
      split
      · exact noted
      · exact returns rfl same
  · split
    · exact noted
    · step with equation_fit good.system (peer _ rfl) as ⟨e,_,_,own,_⟩
      step with requires_low own as ⟨yes⟩
      split
      · exact noted
      · exact trace_runs h room _ _

private theorem reference_runs (w : World g s f t R) (good : Good g c) {p : signature.roles.potential.Potential}
    {k b n : Nat} (h : Mapped k b n p) (wide : b ≤ Usize.max) (room : n + 1 < Usize.max) (key : signature.Key)
    {m : graph.Node} (kept : Kept g t R m) :
    signature.roles.potential.Potential.reference p g c ⟨s,f,t⟩ key m ⦃ q => Mapped k b (n+2) q ⦄ := by
  unfold signature.roles.potential.Potential.reference
  step with reading_runs (r := ⟨s,f,t⟩) w kept false as ⟨o,low⟩
  refine via (Mapped k b (n+1)) ?_ ?_
  · split
    · exact returns rfl (h.weaken (by omega))
    · rename_i x
      obtain ⟨i,runtime⟩ := x
      exact consider_runs good h wide (by omega) key (low _ rfl) runtime
  intro q h'
  step with reading_runs (r := ⟨s,f,t⟩) w kept true as ⟨o',low'⟩
  split
  · exact returns rfl (h'.weaken (by omega))
  · rename_i x
    obtain ⟨i,runtime⟩ := x
    exact consider_runs good h' wide (by omega) key (low' _ rfl) runtime

private theorem propagate_loop_runs {k b n : Nat} (wide : b ≤ Usize.max) (key : signature.Key)
    {e : List (alloc.vec.Vec signature.Key)} : ∀ (d : Nat) (p : signature.roles.potential.Potential) (i : Usize),
      Mapped k b n p → p.entries.val.map (fun e => e.readers) = e →
      (∀ v, e[key.val]? = some v → v.val.length - i.val = d) →
      signature.roles.potential.Potential.propagate_loop p key i ⦃ v q => Mapped k b n ⟨v,q⟩ ⦄ := by
  intro d
  induction d with
  | zero =>
    intro p i h same rest
    rw [signature.roles.potential.Potential.propagate_loop.eq_def]
    simp only [deref_val,fetch,bind_ok]
    cases read : p.entries.val[key.val]? with
    | none => exact returns rfl h
    | some x =>
      have := rest x.readers (by rw [←same]; simp [read])
      have out : x.readers.val[i.val]? = none := by rw [List.getElem?_eq_none_iff]; omega
      simp only [out]
      exact returns rfl h
  | succ d ih =>
    intro p i h same rest
    rw [signature.roles.potential.Potential.propagate_loop.eq_def]
    simp only [deref_val,fetch,bind_ok]
    cases read : p.entries.val[key.val]? with
    | none => exact returns rfl h
    | some x =>
      have size := rest x.readers (by rw [←same]; simp [read])
      obtain ⟨y,at_i⟩ : ∃ y, x.readers.val[i.val]? = some y := ⟨_,List.getElem?_eq_getElem (by omega)⟩
      have next := follows i (by omega : i.val < x.readers.val.length) x.readers.property
      simp only [at_i]
      step with record_runs h wide y as ⟨q,h',kept⟩
      simp only [lift,bind_ok]
      refine ih q _ h' (kept.trans same) ?_
      intro v hit
      rw [←same] at hit
      simp only [List.getElem?_map,read,Option.map_some,Option.some.injEq] at hit
      subst hit
      rw [next]
      omega

private theorem propagate_runs {p : signature.roles.potential.Potential} {k b n : Nat} (h : Mapped k b n p)
    (wide : b ≤ Usize.max) (key : signature.Key) :
    signature.roles.potential.Potential.propagate p key ⦃ q => Mapped k b n q ⦄ := by
  unfold signature.roles.potential.Potential.propagate
  refine via _ (propagate_loop_runs wide key (match p.entries.val[key.val]? with
    | some x => x.readers.val.length | none => 0) p 0#usize h rfl ?_) ?_
  · intro v hit
    simp only [List.getElem?_map,Option.map_eq_some_iff] at hit
    obtain ⟨x,read,rfl⟩ := hit
    simp [read]
  · rintro ⟨v,q⟩ ok
    exact returns rfl ok

private theorem close_runs {k n : Nat} : ∀ (b : Nat) (p : signature.roles.potential.Potential),
    Mapped k b n p → b ≤ Usize.max →
    signature.roles.potential.Potential.new_loop2 p ⦃ _v _q => True ⦄ := by
  intro b
  induction b with
  | zero =>
    intro p h wide
    obtain ⟨_,⟨ks,stack,few⟩,_⟩ := h
    have none : ks = [] := List.length_eq_zero_iff.mp (by omega)
    subst none
    rw [signature.roles.potential.Potential.new_loop2.eq_def,RustM4.Stack.nil stack,bind_ok]
    exact returns rfl trivial
  | succ b ih =>
    intro p h wide
    obtain ⟨size,⟨ks,stack,few⟩,readers⟩ := h
    rw [signature.roles.potential.Potential.new_loop2.eq_def]
    cases ks with
    | nil =>
      rw [RustM4.Stack.nil stack,bind_ok]
      exact returns rfl trivial
    | cons x ks =>
      obtain ⟨w,pop,stack'⟩ := RustM4.Stack.pop stack
      rw [pop,bind_ok]
      simp only [uncurry_apply_pair]
      have next : Mapped k b n {p with work := w} :=
        ⟨size,⟨ks,stack',by simp only [List.length_cons] at few; dsimp only; omega⟩,readers⟩
      step with propagate_runs next (by omega) x as ⟨q,ok⟩
      exact ih q ok (by omega)

private theorem blank_runs : ∀ (xs : List signature.Equation) (it : Iter signature.Equation)
    (v : alloc.vec.Vec signature.roles.potential.Entry), Rest it xs →
      (∀ e ∈ v.val, e.possible = false ∧ e.readers.val = []) → v.val.length + xs.length ≤ Usize.max →
      signature.roles.potential.Potential.new_loop0 it v ⦃ o => o.val.length = v.val.length + xs.length ∧
        ∀ e ∈ o.val, e.possible = false ∧ e.readers.val = [] ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it v rest blank room
    rw [signature.roles.potential.Potential.new_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨by simp,blank⟩
  | cons x xs ih =>
    intro it v rest blank room
    obtain ⟨it',next,rest'⟩ := more rest
    simp only [List.length_cons] at room ⊢
    rw [signature.roles.potential.Potential.new_loop0.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨o,push,grown⟩ := RustM2.push v ⟨alloc.vec.Vec.new signature.Key,false⟩ (by omega)
    rw [push,bind_ok]
    have size : o.val.length = v.val.length + 1 := by rw [grown]; simp
    step with ih it' o rest' (by
      intro e mem
      rw [grown,List.mem_append,List.mem_singleton] at mem
      rcases mem with old | rfl
      · exact blank e old
      · exact ⟨rfl,rfl⟩) (by omega) as ⟨z,long,ok⟩
    exact ⟨by omega,ok⟩

/-- All positions of one body. -/
private theorem body_runs (w : World g s f t R) (good : Good g c) {k b : Nat} (wide : b ≤ Usize.max)
    (key : Usize) : ∀ (xs : List graph.Node) (it : Iter graph.Node) (p : signature.roles.potential.Potential) (n : Nat),
      Rest it xs → (∀ m ∈ xs, Kept g t R m) → Mapped k b n p → n + 2 * xs.length < Usize.max →
      signature.roles.potential.Potential.new_loop1_loop0 it g c.finished c.system.units c.system.equations
        c.system.earlier c.system.uses c.system.signatures c.system.conflicts c.system.order c.system.rows c.plans
        c.forms c.bundles c.gates c.cycles c.answers c.refusals c.ranges c.rounds c.classifications c.interrupted
        s f t p key ⦃ q => Mapped k b (n + 2 * xs.length) q ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it p n rest _ h _
    rw [signature.roles.potential.Potential.new_loop1_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl (by simpa using h)
  | cons x xs ih =>
    intro it p n rest kept h room
    obtain ⟨it',next,rest'⟩ := more rest
    simp only [List.length_cons] at room ⊢
    rw [signature.roles.potential.Potential.new_loop1_loop0.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    step with reference_runs w good h wide (by omega) key (kept x (by simp)) as ⟨q,h'⟩
    refine WP.spec_mono (ih it' q (n+2) rest' (fun m hm => kept m (by simp [hm])) h' (by omega)) ?_
    intro z ok
    exact ok.weaken (by omega)

/-- The bodies of the equations in turn. -/
private theorem bodies_runs (w : World g s f t R) (p : Planted g s t R W) (good : Good g c) {k b : Nat}
    (wide : b ≤ Usize.max) : ∀ (xs : List signature.Equation) (i : Usize) (m : budget.Meter)
      (q : signature.roles.potential.Potential) (n : Nat), c.system.equations.val.drop i.val = xs → Mapped k b n q →
      n + 8 * (xs.map fun e => W e.owner).sum < Usize.max →
      signature.roles.potential.Potential.new_loop1 g c.finished c.system.units c.system.equations
        c.system.earlier c.system.uses c.system.signatures c.system.conflicts c.system.order c.system.rows c.plans
        c.forms c.bundles c.gates c.cycles c.answers c.refusals c.ranges c.rounds c.classifications c.interrupted
        s f t m q i ⦃ u z => Later m u ∧ Mapped k b (n + 8 * (xs.map fun e => W e.owner).sum) z ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro i m q n rest h room
    rw [signature.roles.potential.Potential.new_loop1.eq_def]
    have out : c.system.equations.val[i.val]? = none := by
      rw [List.getElem?_eq_none_iff]
      have := congrArg List.length rest
      simp only [List.length_drop,List.length_nil] at this
      omega
    simp only [deref_val,fetch,out,bind_ok]
    exact returns rfl ⟨.refl m,by simpa using h⟩
  | cons e xs ih =>
    intro i m q n rest h room
    rw [signature.roles.potential.Potential.new_loop1.eq_def]
    have at_i : c.system.equations.val[i.val]? = some e := by
      have := congrArg (fun l => l[0]?) rest
      simpa using this
    have less : i.val < c.system.equations.val.length := (List.getElem?_eq_some_iff.mp at_i).1
    have next := follows i less c.system.equations.property
    have rest' : c.system.equations.val.drop (core.num.Usize.saturating_add i 1#usize).val = xs := by
      rw [next,←List.tail_drop,rest]; rfl
    have owner := (good.system.owners e (List.mem_of_getElem? at_i)).1
    simp only [List.map_cons,List.sum_cons] at room ⊢
    simp only [deref_val,fetch,at_i,bind_ok]
    step with level_low w owner as ⟨v,_⟩
    step with refused_runs as ⟨no⟩
    split
    · simp only [lift,bind_ok]
      refine WP.spec_mono (ih _ m q n rest' h (by omega)) ?_
      rintro ⟨u,z⟩ ⟨later,ok⟩
      exact ⟨later,ok.weaken (by omega)⟩
    · step with demands_runs w p owner m as ⟨l,m1,later,found,few⟩
      simp only [core.slice.Slice.iter,bind_ok]
      step with body_runs w good wide i l.val ⟨alloc.vec.Vec.deref l,0⟩ q n
        (by simpa only [deref_val] using rest_start (alloc.vec.Vec.deref l))
        (fun x mem => by obtain ⟨_,tree⟩ := found x mem; exact tree.kept) h (by omega) as ⟨z,ok⟩
      simp only [lift,bind_ok]
      refine WP.spec_mono (ih _ m1 z _ rest' (ok.weaken (by omega : _ ≤ n + 8 * W e.owner)) (by omega)) ?_
      rintro ⟨u,z⟩ ⟨later',ok⟩
      exact ⟨later.trans later',ok.weaken (by omega)⟩

/-- The table of the possible lists. The bodies of the equations are distinct, so all of them together
have a bounded weight. -/
theorem potential_runs (w : World g s f t R) (p : Planted g s t R W) (good : Good g c)
    (alone : (c.system.equations.val.map fun e => e.owner).Nodup) (m : budget.Meter) :
    signature.roles.potential.Potential.new g c s f t m ⦃ _q u => Later m u ⦄ := by
  have top := c.system.equations.property
  have wide : 1073741824 < Usize.max := by scalar_tac
  have weight : ((c.system.equations.val.drop c.system.earlier.val).map fun e => W e.owner).sum ≤ 134217728 := by
    have := p.total ((c.system.equations.val.drop c.system.earlier.val).map fun e => e.owner)
      (alone.sublist ((List.drop_sublist _ _).map _))
    rwa [List.map_map] at this
  obtain ⟨x,start,empty⟩ := RustM4.Stack.fresh signature.Key
  unfold signature.roles.potential.Potential.new
  simp only [core.slice.Slice.iter,bind_ok]
  step with blank_runs c.system.equations.val ⟨alloc.vec.Vec.deref c.system.equations,0⟩ (alloc.vec.Vec.new _)
    (by simpa only [deref_val] using rest_start (alloc.vec.Vec.deref c.system.equations)) (by simp)
    (by simp) as ⟨v,long,blank⟩
  rw [start,bind_ok]
  have none : (v.val.map fun e => e.readers.val.length).sum = 0 := by
    rw [List.sum_eq_zero_iff]
    intro n mem
    obtain ⟨e,hit,rfl⟩ := List.mem_map.mp mem
    simp [(blank e hit).2]
  have first : Mapped v.val.length c.system.equations.val.length 0 ⟨v,x⟩ :=
    ⟨rfl,⟨[],empty,by
      have := List.countP_le_length (p := fun e : signature.roles.potential.Entry => !e.possible) (l := v.val)
      simp only [List.length_nil]
      simp only [new_val,List.length_nil] at long
      omega⟩,by rw [none]⟩
  step with bodies_runs w p good (by omega) _ c.system.earlier m ⟨v,x⟩ 0 rfl first (by omega)
    as ⟨u,q,later,ok⟩
  step with close_runs _ q ok (by omega) as ⟨a,b⟩
  exact later

end RustM4.Configured.SourceSealing
