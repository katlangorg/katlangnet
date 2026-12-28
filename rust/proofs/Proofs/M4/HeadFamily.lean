import Proofs.M4.HeadCheck

/-! The rules of a clause family, and the head rules of any algorithm. The
pass reads every head once and then compares the counts. The first rule
that some clause breaks decides, whichever clause that is. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel RustM2 HeadRules

variable {g : graph.Graph} {w : Nat} {h : Heads} {rows : Assoc.Rows Found}
  {i : graph.Instance} {n : Option graph.Name} {a : graph.Algorithm}
  {keep : graph.Instance → Bool} {p : Path} {cs : List Clause}

/-- The number that a family rule compares. -/
def number (output : Bool) (c : Clause) : Usize := if output then c.rows else c.arity

theorem target_alias {t : graph.Node} (h : target g i = some t) :
    ∃ a r b, body g i = some a ∧ a.kind = .Alias t r b := by
  unfold target at h
  obtain ⟨a,stored,shape⟩ := Option.bind_eq_some_iff.mp h
  cases kind : a.kind <;> simp only [kind,reduceCtorEq,Option.some.injEq] at shape
  subst shape
  exact ⟨a,_,_,stored,kind⟩

theorem target_none (stored : body g i = some a) (h : target g i = none) :
    ∀ t r b, a.kind ≠ .Alias t r b := by
  intro t r b kind
  simp [target,stored,kind] at h

theorem count_run {arm : graph.Arm} {c : Clause} (r : Read g arm c) (o : Bool) :
    admission.invariants.count g arm o = .ok (number o c) := by
  cases o with
  | false =>
    obtain ⟨xs,get,eq⟩ := r.items
    have same : Slice.len (alloc.vec.Vec.deref xs) = c.arity :=
      eqval.mpr (by rw [r.arity,←eq];simp)
    simp [admission.invariants.count,graph.Graph.items,fetch,get,number,same]
  | true =>
    cases r.rows with
    | «alias» has one =>
      obtain ⟨t,tar⟩ := Option.ne_none_iff_exists'.mp has
      obtain ⟨b,_,_,stored,kind⟩ := target_alias tar
      have same : c.rows = 1#usize := eqval.mpr (by simpa using one)
      simp [admission.invariants.count,(Admit.body_iff ..).mpr stored,kind,number,same]
    | @written b xs _ stored none get eq =>
      have no := target_none stored none
      have same : Slice.len (alloc.vec.Vec.deref xs) = c.rows := eqval.mpr (by rw [eq];simp)
      have bundle : graph.Graph.bundle_items g b.output = .ok (alloc.vec.Vec.deref xs) := by
        simp [graph.Graph.bundle_items,fetch,get]
      cases kind : b.kind <;>
        simp only [admission.invariants.count,(Admit.body_iff ..).mpr stored,kind,number,bind_ok,
          ↓reduceIte,Bool.false_eq_true,bundle,same]
      exact (no _ _ _ kind).elim

theorem arities_loop (stored : body g i = some a) (all : List.Forall₂ (Read g) a.arms.val cs)
    (o : Bool) {e j : Usize} (low : j.val ≤ cs.length) :
    admission.invariants.arities_loop g i o e e j =
      .ok (((cs.drop j.val).find? fun d => decide (number o d ≠ e)).elim e (number o)) := by
  have len := all.length_eq
  have read : graph.Graph.body g i = .ok a := (Admit.body_iff ..).mpr stored
  generalize gap : cs.length - j.val = m
  induction m generalizing j with
  | zero =>
    have done : cs.drop j.val = [] := List.drop_eq_nil_iff.mpr (by omega)
    have none' : a.arms.val[j.val]? = none := List.getElem?_eq_none (by omega)
    rw [admission.invariants.arities_loop]
    simp [read,fetch,none',done]
  | succ m ih =>
    have lt : j.val < cs.length := by omega
    have lt' : j.val < a.arms.val.length := by omega
    have get : a.arms.val[j.val]? = some a.arms.val[j.val] := List.getElem?_eq_getElem lt'
    have rel : Read g a.arms.val[j.val] cs[j.val] := all.get lt' lt
    have size := a.arms.property
    have next : (core.num.Usize.saturating_add j 1#usize).val = j.val + 1 := by
      simpa using RustM3.add_val j 1#usize (by simp;omega)
    rw [List.drop_eq_getElem_cons lt,List.find?_cons,admission.invariants.arities_loop]
    simp only [↓reduceIte,read,bind_ok,fetch,deref_val,get,count_run rel,lift]
    by_cases same : number o cs[j.val] = e
    · rw [same,ih (by omega) (by omega),next]
      simp
    · rw [admission.invariants.arities_loop]
      simp [same]

theorem arities (stored : body g i = some a) (all : List.Forall₂ (Read g) a.arms.val cs)
    (o : Bool) : admission.invariants.arities g i n o =
      .ok ((uneven (number o) cs).map fun x =>
        refuse (if o then .BranchOutput n x.1 x.2 else .BranchArity n x.1 x.2) none) := by
  have read : graph.Graph.body g i = .ok a := (Admit.body_iff ..).mpr stored
  rw [admission.invariants.arities]
  simp only [read,bind_ok,fetch,deref_val]
  cases cs with
  | nil =>
    have none' : a.arms.val = [] := List.forall₂_nil_right_iff.mp all
    simp [none',uneven]
  | cons c cs =>
    obtain ⟨arm,arms,rel,_,eq⟩ := List.forall₂_cons_right_iff.mp all
    have get : a.arms.val[(0#usize : Usize).val]? = some arm := by simp [eq]
    have go := arities_loop stored all o (e := number o c) (j := 1#usize) (by simp)
    simp only [get,count_run rel,bind_ok,go]
    have drop : (c::cs).drop (1#usize : Usize).val = cs := by simp
    rw [drop]
    simp only [uneven]
    cases hit : cs.find? fun d => decide (number o d ≠ number o c) with
    | none => simp
    | some d =>
      have ne : number o d ≠ number o c := by simpa using List.find?_some hit
      cases o <;> simp [ne.symm,admission.invariants.refused,refuse]

section

variable {α β γ : Type} {R : α → β → Prop} {xs : List α} {ys : List β}

theorem any_pairs (all : List.Forall₂ R xs ys) {f : α → Bool} {f' : β → Bool}
    (same : ∀ x y, R x y → f x = f' y) : xs.any f = ys.any f' := by
  induction all with
  | nil => rfl
  | cons one _ ih => simp [same _ _ one,ih]

theorem some_pairs (all : List.Forall₂ R xs ys) {f : α → Option γ} {f' : β → Option γ}
    (same : ∀ x y, R x y → f x = f' y) : xs.findSome? f = ys.findSome? f' := by
  induction all with
  | nil => rfl
  | cons one _ ih => simp [List.findSome?_cons,same _ _ one,ih]

theorem any_same {f f' : β → Bool} (same : ∀ y ∈ ys, f y = f' y) : ys.any f = ys.any f' := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp [same y List.mem_cons_self,ih fun z mem => same z (List.mem_cons_of_mem _ mem)]

end

/-- What the reports of all clauses say about the family. -/
theorem family_verdict {rs : List Found}
    (all : List.Forall₂ (fun r c => Report c.items c.forest r) rs cs) {out : Option admission.Verdict}
    (rest : out = ((uneven (·.arity) cs).map fun n' => refuse (.BranchArity n n'.1 n'.2) none).or
      ((uneven (·.rows) cs).map fun n' => refuse (.BranchOutput n n'.1 n'.2) none)) :
    (if rs.any (·.unpack) then some admission.Verdict.Malformed
      else if (rs.findSome? alone).isSome then rs.findSome? alone
      else if rs.any (isMultiple ·.rule) then some (refuse .MultipleCollecting none)
      else if rs.any (·.direct) then some (refuse .DirectCollector none)
      else if rs.any (isRepeated ·.rule) then some (refuse .RepeatedCollecting none)
      else if rs.any (·.«meta») then some (refuse .MetaClause none)
      else out) = grouped n cs := by
  have unpack := any_pairs all (f := (·.unpack))
    (f' := fun c => c.forest.any fun x => packed x.pattern) fun _ _ r => r.packed
  have direct := any_pairs all (f := (·.direct))
    (f' := fun c => c.forest.any fun x => x.outer && gathers x.pattern) fun _ _ r => r.direct
  have meta' := any_pairs all (f := (·.«meta»))
    (f' := fun c => c.forest.any fun x => (capture x.pattern).any fun b => refers b.mode)
    fun _ _ r => r.refers
  have first : rs.findSome? alone = (cs.findSome? fun c => c.forest.find? lone).map
      fun x => refuse .SingletonSequence x.pattern.written := by
    rw [some_pairs all (f := alone) (f' := fun c => (c.forest.find? lone).map
      fun x => refuse .SingletonSequence x.pattern.written)]
    · clear rest unpack direct meta' all
      induction cs with
      | nil => rfl
      | cons c cs ih =>
        simp only [List.findSome?_cons]
        cases c.forest.find? lone <;> simp [ih]
    · intro r c rep
      rcases ruled rep with ⟨one,rule⟩|⟨one,_,_,_,rule⟩|⟨one,_,_,_,rule⟩|⟨one,_,_,rule⟩
      · obtain ⟨x,hit⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr (List.any_eq_true.mp one))
        simp [alone,rule,rep.singleton,hit]
      all_goals
        have miss : c.forest.find? lone = none := by
          simpa [List.find?_eq_none,List.any_eq_false] using one
        simp [alone,rule,miss]
  have multiple := any_pairs all (f := (isMultiple ·.rule))
    (f' := fun c => isMultiple (violation c.items c.forest)) fun _ _ r => by rw [r.rule]
  have repeated := any_pairs all (f := (isRepeated ·.rule))
    (f' := fun c => isRepeated (violation c.items c.forest)) fun _ _ r => by rw [r.rule]
  rw [unpack,first,multiple,direct,repeated,meta',rest]
  unfold grouped
  split
  · rfl
  cases lead : cs.findSome? fun c => c.forest.find? lone with
  | some x => simp
  | none =>
    have calm : ∀ c ∈ cs, c.forest.any lone = false := by
      intro c mem
      have := List.findSome?_eq_none_iff.mp lead c mem
      simpa [List.find?_eq_none,List.any_eq_false] using this
    have rule (c : Clause) (mem : c ∈ cs) : violation c.items c.forest =
        (crowded c.items c.forest).or
          ((clash collects [] (captures c.forest)).map .Repeated) := by
      simp [violation,calm c mem]
    have shape (c : Clause) (v : signature.Violation) (get : crowded c.items c.forest = some v) :
        ∃ a b, v = .Multiple a b := by
      simp only [crowded,Option.map_eq_some_iff] at get
      obtain ⟨x,_,eq⟩ := get
      exact ⟨x.1,x.2,eq.symm⟩
    have one : (cs.any fun c => isMultiple (violation c.items c.forest)) =
        cs.any fun c => (crowded c.items c.forest).isSome := by
      refine any_same fun c mem => ?_
      rw [rule c mem]
      cases get : crowded c.items c.forest with
      | some v =>
        obtain ⟨_,_,rfl⟩ := shape c v get
        rfl
      | none => cases clash collects [] (captures c.forest) <;> rfl
    rw [one]
    simp only [Option.map_none,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
    split
    · rfl
    next wide =>
      have two : (cs.any fun c => isRepeated (violation c.items c.forest)) =
          cs.any fun c => (clash collects [] (captures c.forest)).isSome := by
        refine any_same fun c mem => ?_
        rw [rule c mem]
        have narrow : crowded c.items c.forest = none := by
          simp only [Bool.not_eq_true,List.any_eq_false] at wide
          simpa using wide c mem
        rw [narrow]
        cases clash collects [] (captures c.forest) <;> rfl
      rw [two]

/-- A family breaks the first of its rules. -/
theorem family (fits : Fits g w) (k : Kept g h rows) (stored : body g i = some a)
    (kind : a.kind = .Family) (heads : ∀ b ∈ a.arms.val, Headed g w b.patterns)
    (all : List.Forall₂ (Read g) a.arms.val cs) :
    ∃ v h' rows', admission.invariants.Heads.check h g i n = .ok (v,h') ∧ Kept g h' rows' ∧
      Breaks g keep i p n v := by
  have read : graph.Graph.body g i = .ok a := (Admit.body_iff ..).mpr stored
  have start := rest_start (alloc.vec.Vec.deref a.arms)
  rw [deref_val] at start
  obtain ⟨h',rows',rs,run,kept,told⟩ :=
    family_loop fits start heads k false false false false false none
  have pairs : List.Forall₂ (fun r c => Report c.items c.forest r) rs cs := by
    clear run kept heads stored start read
    generalize a.arms.val = arms at told all
    induction told generalizing cs with
    | nil => cases all;exact .nil
    | cons one _ ih =>
      cases all with
      | cons same rest =>
        refine .cons ?_ (ih rest)
        obtain ⟨v,xs,get,unfold,rep⟩ := one
        obtain ⟨v',get',eq⟩ := same.items
        rw [get] at get'
        cases get'
        have forest := same.forest
        rw [←eq] at forest ⊢
        rwa [unique unfold forest] at rep
  refine ⟨grouped n cs,h',rows',?_,kept,.family stored kind all⟩
  rw [←family_verdict pairs rfl,admission.invariants.Heads.check,read,bind_ok]
  simp only [kind,admission.invariants.Heads.family,read,bind_ok,core.slice.Slice.iter,run,
    uncurry_apply_pair,Bool.false_or,Option.none_or]
  have none' : ∀ x : Option admission.Verdict, core.option.Option.is_some x = x.isSome := by
    intro x
    cases x <;> rfl
  rw [none',arities stored all false,arities stored all true]
  cases rs.any (·.unpack) <;> cases (rs.findSome? alone).isSome <;>
    cases rs.any (isMultiple ·.rule) <;> cases rs.any (·.direct) <;>
    cases rs.any (isRepeated ·.rule) <;> cases rs.any (·.«meta») <;>
    simp [admission.invariants.refused,refuse]
  have arity : number false = Clause.arity := by funext c;rfl
  have out : number true = Clause.rows := by funext c;rfl
  rw [arity,out]
  cases uneven Clause.arity cs <;> simp

end RustM4.HostRules
