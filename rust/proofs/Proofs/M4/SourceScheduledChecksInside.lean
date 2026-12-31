import Proofs.M4.SourceScheduledChecksNoted

/-! The bodies written inside one body. Every written block, declaration
and clause gives at most one of them, so the lists never outgrow their
sources. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}

/-- A list of stored bodies. -/
def Inner (p : graph.Graph) (xs : List scope.Inner) : Prop :=
  ∀ x ∈ xs, x.body.val < p.bodies.val.length

theorem Inner.append {xs ys} (one : Inner p xs) (two : Inner p ys) : Inner p (xs ++ ys) := by
  intro x hit
  rcases List.mem_append.mp hit with old | new
  · exact one x old
  · exact two x new

theorem Inner.single {x : scope.Inner} (low : x.body.val < p.bodies.val.length) : Inner p [x] := by
  intro y hit
  rw [List.mem_singleton.mp hit]
  exact low

private theorem blocks_loop (v : View p g s f) (i : graph.Instance) :
    ∀ (xs : List graph.Node) it (a : alloc.vec.Vec scope.Inner)
      (b : alloc.vec.Vec (graph.Instance × scope.Inner)) (c : alloc.vec.Vec scope.Inner),
      Rest it xs → (∀ n ∈ xs, Written p n) →
      a.val.length + b.val.length + c.val.length + xs.length ≤ Usize.max →
      Inner p a.val → Inner p (b.val.map (·.2)) → Inner p c.val →
      ∃ a' b' c', reports.validation.blocks_loop it g s i a b c = .ok (a',b',c') ∧
        a'.val.length + b'.val.length + c'.val.length ≤
          a.val.length + b.val.length + c.val.length + xs.length ∧
        Inner p a'.val ∧ Inner p (b'.val.map (·.2)) ∧ Inner p c'.val := by
  intro xs
  induction xs with
  | nil =>
    intro it a b c rest _ _ x y z
    rw [reports.validation.blocks_loop.eq_def,exhausted rest,bind_ok]
    exact ⟨a,b,c,rfl,by simp,x,y,z⟩
  | cons n xs ih =>
    intro it a b c rest all room x y z
    obtain ⟨jt,get,later⟩ := more rest
    have here := all n List.mem_cons_self
    have rest := fun x hit => all x (List.mem_cons_of_mem _ hit)
    simp only [List.length_cons] at room
    have skip : ∃ a' b' c', reports.validation.blocks_loop jt g s i a b c = .ok (a',b',c') ∧
        a'.val.length + b'.val.length + c'.val.length ≤
          a.val.length + b.val.length + c.val.length + (n :: xs).length ∧
        Inner p a'.val ∧ Inner p (b'.val.map (·.2)) ∧ Inner p c'.val := by
      obtain ⟨a',b',c',run,size,good⟩ := ih jt a b c later rest (by omega) x y z
      exact ⟨a',b',c',run,by simp only [List.length_cons]; omega,good⟩
    rw [reports.validation.blocks_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    obtain ⟨e,read,_,sound⟩ := finishes (v.expr here)
    rw [read,bind_ok]
    cases t : e.term <;> rw [t] at sound <;> try exact skip
    case Block j =>
      dsimp only
      obtain ⟨o,look,_⟩ := finishes (site_runs s n)
      rw [look,bind_ok]
      cases o with
      | none => exact skip
      | some edge =>
        have low : j.val < p.bodies.val.length := sound
        have one := Inner.single (x := {body := j, site := e.site}) low
        dsimp only
        split
        · obtain ⟨w,put,eq⟩ := RustM2.push a ({body := j, site := e.site} : scope.Inner) (by omega)
          rw [put,bind_ok]
          obtain ⟨a',b',c',run,size,good⟩ := ih jt w b c later rest
            (by rw [eq]; simp only [List.length_append,List.length_singleton]; omega)
            (eq ▸ x.append one) y z
          rw [eq,List.length_append,List.length_singleton] at size
          exact ⟨a',b',c',run,by simp only [List.length_cons]; omega,good⟩
        · split
          · obtain ⟨w,put,eq⟩ := RustM2.push b
              (edge.container,({body := j, site := e.site} : scope.Inner)) (by omega)
            rw [put,bind_ok]
            obtain ⟨a',b',c',run,size,good⟩ := ih jt a w c later rest
              (by rw [eq]; simp only [List.length_append,List.length_singleton]; omega)
              x (by rw [eq,List.map_append]; exact y.append one) z
            rw [eq,List.length_append,List.length_singleton] at size
            exact ⟨a',b',c',run,by simp only [List.length_cons]; omega,good⟩
          · obtain ⟨w,put,eq⟩ := RustM2.push c ({body := j, site := e.site} : scope.Inner) (by omega)
            rw [put,bind_ok]
            obtain ⟨a',b',c',run,size,good⟩ := ih jt a b w later rest
              (by rw [eq]; simp only [List.length_append,List.length_singleton]; omega)
              x y (eq ▸ z.append one)
            rw [eq,List.length_append,List.length_singleton] at size
            exact ⟨a',b',c',run,by simp only [List.length_cons]; omega,good⟩

/-- A run of hoisted blocks moves from its table into the list. -/
private theorem sources_loop (hs : Slice (graph.Instance × scope.Inner))
    (all : Inner p (hs.val.map (·.2))) (holder : graph.Instance) :
    ∀ k (next : Usize) (out : alloc.vec.Vec scope.Inner), hs.val.length - next.val = k →
      out.val.length + (hs.val.length - next.val) ≤ Usize.max → Inner p out.val →
      ∃ next' out', reports.validation.sources_loop next hs holder out = .ok (next',out') ∧
        out'.val.length + (hs.val.length - next'.val) ≤
          out.val.length + (hs.val.length - next.val) ∧ Inner p out'.val := by
  intro k
  induction k with
  | zero =>
    intro next out size _ low
    have none : hs.val[next.val]? = none := List.getElem?_eq_none (by omega)
    rw [reports.validation.sources_loop.eq_def,fetch,bind_ok,none]
    exact ⟨next,out,rfl,le_rfl,low⟩
  | succ k ih =>
    intro next out size room low
    have inside : next.val < hs.val.length := by omega
    have some := List.getElem?_eq_getElem inside
    rw [reports.validation.sources_loop.eq_def,fetch,bind_ok,some]
    rcases eq : hs.val[next.val] with ⟨place,inner⟩
    dsimp only
    rw [uncurry_apply_pair]
    split
    · exact ⟨next,out,rfl,le_rfl,low⟩
    · obtain ⟨w,put,same⟩ := RustM2.push out inner (by omega)
      have step : (core.num.Usize.saturating_add next 1#usize).val = next.val + 1 := by
        have cap := hs.property
        rw [RustM3.add_val _ _ (by have : (1#usize : Usize).val = 1 := rfl; omega)]
        rfl
      have hit : inner.body.val < p.bodies.val.length :=
        all inner (List.mem_map.mpr ⟨_,List.getElem_mem inside,by rw [eq]⟩)
      rw [put,bind_ok,lift,bind_ok]
      obtain ⟨next',out',run,small,good⟩ := ih (core.num.Usize.saturating_add next 1#usize) w
        (by omega) (by rw [same,List.length_append,List.length_singleton]; omega)
        (same ▸ low.append (.single hit))
      rw [same,List.length_append,List.length_singleton] at small
      exact ⟨next',out',run,by omega,good⟩

private theorem declared_loop (v : View p g s f) (hs : Slice (graph.Instance × scope.Inner))
    (all : Inner p (hs.val.map (·.2))) : ∀ (xs : List graph.Member) it
      (out : alloc.vec.Vec scope.Inner) (next : Usize), Rest it xs →
      (∀ m ∈ xs, m.val < p.members.val.length) →
      out.val.length + (hs.val.length - next.val) + xs.length ≤ Usize.max → Inner p out.val →
      ∃ out', reports.validation.declared_loop it g hs out next = .ok out' ∧
        out'.val.length ≤ out.val.length + (hs.val.length - next.val) + xs.length ∧
        Inner p out'.val := by
  intro xs
  induction xs with
  | nil =>
    intro it out next rest _ _ low
    rw [reports.validation.declared_loop.eq_def,exhausted rest,bind_ok]
    exact ⟨out,rfl,by simp only [List.length_nil]; omega,low⟩
  | cons m xs ih =>
    intro it out next rest members room low
    obtain ⟨jt,get,later⟩ := more rest
    have here := members m List.mem_cons_self
    have rest := fun x hit => members x (List.mem_cons_of_mem _ hit)
    simp only [List.length_cons] at room
    rw [reports.validation.declared_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    obtain ⟨q,read,inside,_⟩ := finishes (v.property here)
    rw [read,bind_ok]
    obtain ⟨a,look,_⟩ := finishes (v.body inside)
    rw [look,bind_ok]
    have hoisted : ∃ out', (do
          let (next1,out1) ← reports.validation.sources hs q.body next out
          reports.validation.declared_loop jt g hs out1 next1 :
          Result (alloc.vec.Vec scope.Inner)) = .ok out' ∧
        out'.val.length ≤ out.val.length + (hs.val.length - next.val) + (m :: xs).length ∧
        Inner p out'.val := by
      obtain ⟨next',out',run,size,good⟩ :=
        sources_loop hs all q.body _ next out rfl (by omega) low
      unfold reports.validation.sources
      rw [run,bind_ok,uncurry_apply_pair]
      obtain ⟨final,last,small,ok⟩ := ih jt out' next' later rest (by omega) good
      exact ⟨final,last,by simp only [List.length_cons]; omega,ok⟩
    have plain : ∃ out', (do
          let out1 ← alloc.vec.Vec.push out ({body := q.body, site := q.site} : scope.Inner)
          reports.validation.declared_loop jt g hs out1 next :
          Result (alloc.vec.Vec scope.Inner)) = .ok out' ∧
        out'.val.length ≤ out.val.length + (hs.val.length - next.val) + (m :: xs).length ∧
        Inner p out'.val := by
      obtain ⟨w,put,same⟩ := RustM2.push out ({body := q.body, site := q.site} : scope.Inner)
        (by omega)
      rw [put,bind_ok]
      obtain ⟨final,last,small,ok⟩ := ih jt w next later rest
        (by rw [same,List.length_append,List.length_singleton]; omega)
        (same ▸ low.append (.single inside))
      rw [same,List.length_append,List.length_singleton] at small
      exact ⟨final,last,by simp only [List.length_cons]; omega,ok⟩
    cases a.assignment with
    | none =>
      simp only [bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte]
      exact plain
    | some d =>
      cases d <;> simp only [bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] <;>
        first | exact hoisted | exact plain

private theorem clauses_loop : ∀ (xs : List graph.Arm) it (out : alloc.vec.Vec scope.Inner),
    Rest it xs → (∀ m ∈ xs, m.body.val < p.bodies.val.length) →
      out.val.length + xs.length ≤ Usize.max → Inner p out.val →
      ∃ out', reports.validation.clauses_loop it out = .ok out' ∧
        out'.val.length ≤ out.val.length + xs.length ∧ Inner p out'.val := by
  intro xs
  induction xs with
  | nil =>
    intro it out rest _ _ low
    rw [reports.validation.clauses_loop.eq_def,exhausted rest,bind_ok]
    exact ⟨out,rfl,by simp,low⟩
  | cons m xs ih =>
    intro it out rest arms room low
    obtain ⟨jt,get,later⟩ := more rest
    simp only [List.length_cons] at room
    rw [reports.validation.clauses_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    obtain ⟨w,put,same⟩ := RustM2.push out ({body := m.body, site := none} : scope.Inner)
      (by omega)
    rw [put,bind_ok]
    obtain ⟨final,last,small,ok⟩ := ih jt w later (fun x hit => arms x (List.mem_cons_of_mem _ hit))
      (by rw [same,List.length_append,List.length_singleton]; omega)
      (same ▸ low.append (.single (arms m List.mem_cons_self)))
    rw [same,List.length_append,List.length_singleton] at small
    exact ⟨final,last,by simp only [List.length_cons]; omega,ok⟩

private theorem inside_loop : ∀ (xs : List scope.Inner) it (out : alloc.vec.Vec scope.Inner),
    Rest it xs → Inner p xs → out.val.length + xs.length ≤ Usize.max → Inner p out.val →
      ∃ out', reports.validation.inside_loop it out = .ok out' ∧
        out'.val.length ≤ out.val.length + xs.length ∧ Inner p out'.val := by
  intro xs
  induction xs with
  | nil =>
    intro it out rest _ _ low
    rw [reports.validation.inside_loop.eq_def,exhausted rest,bind_ok]
    exact ⟨out,rfl,by simp,low⟩
  | cons m xs ih =>
    intro it out rest inner room low
    obtain ⟨jt,get,later⟩ := more rest
    simp only [List.length_cons] at room
    rw [reports.validation.inside_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    obtain ⟨w,put,same⟩ := RustM2.push out m (by omega)
    rw [put,bind_ok]
    obtain ⟨final,last,small,ok⟩ := ih jt w later (fun x hit => inner x (List.mem_cons_of_mem _ hit))
      (by rw [same,List.length_append,List.length_singleton]; omega)
      (same ▸ low.append (.single (inner m List.mem_cons_self)))
    rw [same,List.length_append,List.length_singleton] at small
    exact ⟨final,last,by simp only [List.length_cons]; omega,ok⟩

/-- The bodies that one body can hold. -/
def share (g : graph.Graph) (s : scope.Scopes) (i : Nat) : Nat :=
  ((s.levels.val[i]?).elim 0 occurrences) +
    ((g.bodies.val[i]?).elim 0 fun a => a.properties.val.length + a.arms.val.length)

theorem View.inside_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) (room : share g s i.val ≤ Usize.max) :
    ∃ out, reports.validation.inside g s i = .ok out ∧ out.val.length ≤ share g s i.val ∧
      Inner p out.val := by
  obtain ⟨l,level,stored,written⟩ := finishes (level_runs v.ground low)
  obtain ⟨a,body,read,_,_,_,_,_,arms⟩ := finishes (v.body low)
  simp only [share,stored,read,Option.elim_some,occurrences] at room ⊢
  obtain ⟨it,start,rest⟩ := finishes (iter_runs l.occurrences)
  obtain ⟨x,y,z,run,size,lowx,lowy,lowz⟩ := blocks_loop v i _ it (alloc.vec.Vec.new _)
    (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) rest written (by simp) (by simp [Inner])
    (by simp [Inner]) (by simp [Inner])
  replace size : x.val.length + y.val.length + z.val.length ≤ l.occurrences.val.length := by
    simpa using size
  obtain ⟨it1,start1,rest1⟩ := finishes (iter_runs a.properties)
  obtain ⟨out,run1,size1,low1⟩ := declared_loop v (alloc.vec.Vec.deref y) (by simpa using lowy)
    _ it1 x 0#usize rest1 (v.declared a (List.mem_of_getElem? read)) (by simp; omega) lowx
  simp only [deref_val] at size1
  obtain ⟨it2,start2,rest2⟩ := finishes (iter_runs a.arms)
  obtain ⟨out1,run2,size2,low2⟩ := clauses_loop (p := p) _ it2 out rest2
    (fun m hit => v.count ▸ (arms m hit).1) (by have : (0#usize : Usize).val = 0 := rfl; omega) low1
  obtain ⟨it3,start3,rest3⟩ := finishes (iter_runs z)
  obtain ⟨out2,run3,size3,low3⟩ := inside_loop (p := p) _ it3 out1 rest3 lowz
    (by have : (0#usize : Usize).val = 0 := rfl; omega) low2
  refine ⟨out2,?_,by have : (0#usize : Usize).val = 0 := rfl; omega,low3⟩
  simp only [reports.validation.inside,reports.validation.blocks,reports.validation.declared,
    reports.validation.clauses,level,body,start,start1,start2,start3,run,run1,run2,run3,bind_ok,
    uncurry_apply_pair]

end RustM4.Configured.SourceScheduledChecks
