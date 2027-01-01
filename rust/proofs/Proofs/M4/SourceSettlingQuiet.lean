import Proofs.M4.SourceSettlingFacts

/-! The two native levels have no rows. They are registered first, from bodies
without outputs, and the builder never registers a level twice. -/

namespace RustM4.Configured.SourceSettling

open Aeneas.Std katlang_kernel RustM2 Ownership Ownership.Enrollment Access.Root

variable {g : graph.Graph} {p : prelude.Prelude} {base math : graph.Algorithm}
  {s t u : scope.Scopes} {i j owner : graph.Instance} {x y : scope.Builder} {e : scope.Entry}

private def Quiet (s : scope.Scopes) (i : graph.Instance) : Prop :=
  ∃ l, s.levels.val[i.val]? = some l ∧ l.ingress ≠ none ∧ l.written.val = []

private theorem Quiet.same (h : Quiet s i) (eq : t.levels = s.levels) : Quiet t i := by
  unfold Quiet
  rw [eq]
  exact h

private theorem Quiet.edit (h : Quiet s i) {a back}
    (call : scope.Scopes.edit s j = .ok (a,back)) (b : scope.Level)
    (one : b.ingress = a.ingress) (two : b.written = a.written) : Quiet (back b) i := by
  cases atId : s.levels.val[j.val]? with
  | none =>
    have get : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice scope.Level) s.levels.slice j =
        .ok (s.levels.val[j.val]?,s.levels.slice.set_opt j) := RustM3.update _ _
    simp [scope.Scopes.edit,lift,alloc.vec.Vec.deref_mut,get,atId] at call
  | some c =>
    rw [Ownership.edit atId] at call
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    obtain ⟨l,read,seen,blank⟩ := h
    have low := (List.getElem?_eq_some_iff.mp atId).choose
    change ∃ l, (locate s j b).levels.val[i.val]? = some l ∧ _
    simp only [locate,RustM3.write_val]
    by_cases same : j.val = i.val
    · rw [← same,List.getElem?_set_self low]
      rw [← same,atId] at read
      cases Option.some.inj read
      exact ⟨b,rfl,one ▸ seen,two ▸ blank⟩
    rw [List.getElem?_set_ne same]
    exact ⟨l,read,seen,blank⟩

private theorem visit {n : graph.Node} {r : scope.Occurrence} (prior : Quiet x.scopes i)
    (run : scope.Builder.visit x g n r = .ok y) : Quiet y.scopes i := by
  unfold scope.Builder.visit at run
  obtain ⟨⟨_,back⟩,_,run⟩ := returned run
  obtain ⟨⟨o,put⟩,_,run⟩ := returned run
  cases o with
  | none => simp at run
  | some slot =>
    cases slot
    case some => cases Result.ok_injective run; exact prior.same rfl
    obtain ⟨⟨l,editBack⟩,editAt,run⟩ := returned run
    obtain ⟨v,_,run⟩ := returned run
    obtain ⟨a,_,run⟩ := returned run
    have old : Quiet {x.scopes with sites := back (put (some (some r)))} i := prior.same rfl
    have head := old.edit editAt {l with occurrences := v} rfl rfl
    generalize a.term = term at run
    cases term
    case Block =>
      cases op : r.in_open <;> rw [op] at run <;> rw [begins run] <;> exact head
    all_goals
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact head

private theorem placed (prior : Quiet s i) (call : scope.Scopes.enlist s owner = .ok u) :
    Quiet u i := by
  unfold scope.Scopes.enlist at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨serial,_,call⟩ := returned call
  obtain ⟨⟨a,back⟩,atId,call⟩ := returned call
  cases Result.ok_injective call
  have before : Quiet {s with order := v} i := prior.same rfl
  exact before.edit atId _ rfl rfl

private theorem region (prior : Quiet s i) {container : graph.Instance}
    (run : scope.deferred.Scopes.enter_region s g owner container = .ok t) : Quiet t i := by
  unfold scope.deferred.Scopes.enter_region at run
  obtain ⟨a,_,run⟩ := returned run
  obtain ⟨⟨u,k⟩,changeAt,run⟩ := returned run
  obtain ⟨b,_,run⟩ := returned run
  obtain ⟨⟨l,back⟩,atId,run⟩ := returned run
  cases Result.ok_injective run
  suffices kept : Quiet u i from kept.edit atId _ rfl rfl
  split at changeAt
  · obtain ⟨_,_,changeAt⟩ := returned changeAt
    obtain ⟨_,_,changeAt⟩ := returned changeAt
    cases Result.ok_injective changeAt
    exact prior.same rfl
  obtain ⟨_,_,changeAt⟩ := returned changeAt
  cases Result.ok_injective changeAt
  exact prior

private theorem entered (prior : Quiet x.scopes i)
    (run : scope.Builder.enter x g e = .ok y) : Quiet y.scopes i := by
  unfold scope.Builder.enter at run
  obtain ⟨l,atId,run⟩ := returned run
  have read : x.scopes.levels.val[e.body.val]? = some l := by
    cases eq : x.scopes.levels.val[e.body.val]? with
    | none => simp [scope.Scopes.level,fetch,eq] at atId
    | some b =>
      have get : scope.Scopes.level x.scopes e.body = .ok b := by simp [scope.Scopes.level,fetch,eq]
      rw [Result.ok_injective (get.symm.trans atId)]
  by_cases free : l.ingress = none
  case neg =>
    have yes : core.option.Option.is_some l.ingress = true := by
      cases eq : l.ingress
      · exact False.elim (free eq)
      · rfl
    simp only [yes,↓reduceIte] at run
    cases Result.ok_injective run
    exact prior
  have no : core.option.Option.is_some l.ingress = false := by simp [free]
  simp only [no,Bool.false_eq_true,↓reduceIte] at run
  obtain ⟨a,_,run⟩ := returned run
  obtain ⟨⟨p,outer⟩,_,run⟩ := returned run
  obtain ⟨s,register,run⟩ := returned run
  obtain ⟨t,put,run⟩ := returned run
  obtain ⟨container,_,run⟩ := returned run
  obtain ⟨u,seen,run⟩ := returned run
  obtain ⟨⟨level,back⟩,editAt,run⟩ := returned run
  obtain ⟨v,_,run⟩ := returned run
  obtain ⟨⟨z,b⟩,changed,run⟩ := returned run
  have apart : e.body ≠ i := by
    intro eq
    obtain ⟨k,here,taken,_⟩ := prior
    rw [eq,here] at read
    cases Option.some.inj read
    exact taken free
  have first : Quiet s i := by
    obtain ⟨k,here,rest⟩ := prior
    exact ⟨k,(other_level register apart).2.trans here,rest⟩
  have head := region (placed first put) seen
  have stored : z = back {level with children := v} := by
    split at changed <;> exact (Prod.mk.inj (Result.ok_injective changed)).1.symm
  have starts : Quiet z i := stored.symm ▸ head.edit editAt _ rfl rfl
  let next := {x with scopes := z,prelude := p}
  have eq : y.scopes = z := by
    cases b with
    | true => exact family next g e.body e.parent y run
    | false => exact ordinary next g e.body a.opens y run
  rwa [eq]

private theorem step {task : scope.Task} (prior : Quiet x.scopes i)
    (run : scope.Builder.step x g task = .ok y) : Quiet y.scopes i := by
  unfold scope.Builder.step at run
  cases task with
  | Enter e => exact entered prior run
  | Visit => exact visit prior run
  | Children =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    rcases o with _|⟨_,_⟩
    · cases Result.ok_injective run; exact prior
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact prior

private theorem later (g : graph.Graph) (i : graph.Instance) :
    ∀ x : scope.Builder, Quiet x.scopes i →
      Returns (fun p : scope.Scopes × prelude.Prelude => Quiet p.1 i)
        (scope.Builder.run_loop x g) := by
  apply scope.Builder.run_loop.fixpoint_induct g
    (motive := fun loop => ∀ x : scope.Builder, Quiet x.scopes i →
      Returns (fun p : scope.Scopes × prelude.Prelude => Quiet p.1 i) (loop x))
  · frame_admissible
  · intro loop ih x prior p run
    dsimp only at run
    obtain ⟨⟨o,w⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact prior
    | some task =>
      obtain ⟨y,action,run⟩ := returned run
      exact ih y (step (x := {x with work := w}) prior action) p run

/-- A body without outputs and without right sides writes no row. -/
private theorem silent {a : graph.Algorithm} (bare : Bare g i a) {rows}
    (w : Ownership.Written g i rows) : rows = [] := by
  obtain ⟨b,nodes,j,left,right,read,output,weave,rest,rfl⟩ := w
  obtain ⟨stored,blank,costs,each,zero⟩ := bare
  cases Option.some.inj (stored.symm.trans read)
  obtain ⟨v,at_,eq⟩ := output
  obtain ⟨z,again,nil⟩ := blank
  cases Option.some.inj (at_.symm.trans again)
  rw [nil] at eq
  subst eq
  have rest' : right = [] := by
    rw [List.drop_nil] at rest
    generalize none : ([] : List graph.Node) = xs at rest
    cases rest with
    | endAt => rfl
    | next => cases none
  rw [rest',List.append_nil]
  clear rest rest' read stored
  generalize empty : ([] : List graph.Node) = xs at weave
  generalize props : a.properties.val = ms at weave each
  clear props
  generalize (0 : Nat) = k at weave
  induction weave generalizing costs with
  | nil => rfl
  | skip _ _ _ _ ih =>
    cases each with
    | cons _ tail =>
      rw [List.sum_cons] at zero
      exact ih _ (Nat.eq_zero_of_add_eq_zero zero).2 tail
  | holder get body held rhs part _ ih =>
    cases each with
    | cons head tail =>
      rw [List.sum_cons] at zero
      have last := ih _ (Nat.eq_zero_of_add_eq_zero zero).2 tail
      obtain ⟨q,c,one,two,cost⟩ := head
      cases Option.some.inj (get.symm.trans one)
      cases Option.some.inj (body.symm.trans two)
      rw [held] at cost
      obtain ⟨ys,stored,len⟩ := cost
      obtain ⟨v,at_,rfl⟩ := rhs
      obtain ⟨v',at',rfl⟩ := stored
      cases Option.some.inj (at_.symm.trans at')
      have none : v.val = [] := List.length_eq_zero_iff.mp (by omega)
      subst empty
      rw [List.drop_nil,List.take_nil] at part
      cases part
      rw [none,last]
      rfl

/-- The native levels of a built table have no rows. -/
theorem quiet_levels {root} (data : Outer g p base math)
    (call : scope.build g p root = .ok s) (i : graph.Instance) (at_ : i = p.owner ∨ i = p.math) :
    ∃ l, s.levels.val[i.val]? = some l ∧ l.written.val = [] := by
  obtain ⟨seed,initial,freshSeed,start,valid,directory,blank⟩ := unbound g
  obtain ⟨owner,rows,costs,holders,zero⟩ := id data.bindings
  obtain ⟨moduleAt,output,counts,body,free⟩ := id data.module
  have offset := (List.getElem?_eq_some_iff.mp moduleAt).choose
  have bounds : (0#usize).val < g.patterns.val.length := by
    obtain ⟨_,head,_⟩ := data.heads
    exact (List.getElem?_eq_some_iff.mp head).choose
  obtain ⟨first,v,run,levels,wrote,_,flags,good,index,len,width,_⟩ :=
    register valid directory (blank.vacancy (List.getElem?_eq_some_iff.mp owner).choose) rfl
      owner rows holders (by simp [zero]) (by simp [blank.properties])
      data.heads (by simp [blank.binders]) (by simpa [blank.flags] using bounds) none .Prelude
  have distinct : p.owner.val ≠ p.math.val := fun eq => data.separate (UScalar.eq_of_val_eq eq)
  have unused : first.levels.val[p.math.val]? = some vacant := by
    simp [levels,distinct,blank.levels,offset]
  have capacity := data.space
  simp [blank.properties] at len
  obtain ⟨last,w,done,after,also,_⟩ :=
    register index good unused rfl moduleAt output body (by simp [free]) (by omega)
      data.heads (by simp) (by simpa [flags,blank.flags] using bounds) (some p.owner) .Math
  have low : p.owner.val < initial.levels.val.length := by
    simpa [blank.levels] using (List.getElem?_eq_some_iff.mp owner).choose
  have quiet : Quiet last i := by
    unfold Quiet
    rcases at_ with rfl | rfl
    · rw [after,List.getElem?_set_ne (Ne.symm distinct),levels,List.getElem?_set_self low]
      exact ⟨_,rfl,by simp [putLevel],silent data.bindings wrote⟩
    rw [after,List.getElem?_set_self (List.getElem?_eq_some_iff.mp unused).choose]
    exact ⟨_,rfl,by simp [putLevel],silent data.module also⟩
  obtain ⟨work,init,_⟩ := Stack.fresh scope.Task
  simp only [scope.build,freshSeed,start,init,run,done,bind_ok] at call
  have finish : ∀ x : scope.Builder, x.scopes = last →
      scope.Builder.run x g = .ok s →
      ∃ l, s.levels.val[i.val]? = some l ∧ l.written.val = [] := by
    intro x same call
    unfold scope.Builder.run at call
    obtain ⟨⟨t,q⟩,loop,call⟩ := returned call
    have mid := later g i x (by rw [same]; exact quiet) _ loop
    have kept := inspection_keeps_sites (s := t) (g := g) (p := q) call
    obtain ⟨l,read,seen,blank⟩ := mid
    obtain ⟨size,each⟩ := List.forall₂_iff_get.mp kept.flags
    have low := (List.getElem?_eq_some_iff.mp read).choose
    have low' : i.val < s.levels.val.length := size ▸ low
    have eq := each i.val low low'
    have here : t.levels.val.get ⟨i.val,low⟩ = l := (List.getElem?_eq_some_iff.mp read).choose_spec
    rw [here] at eq
    exact ⟨_,List.getElem?_eq_getElem low',by
      have := congrArg scope.Level.written eq
      exact this.symm ▸ blank⟩
  cases root with
  | none =>
    simp only [bind_ok] at call
    exact finish _ rfl call
  | some body =>
    obtain ⟨x,opened,call⟩ := returned call
    exact finish x (begins opened) call

end RustM4.Configured.SourceSettling
