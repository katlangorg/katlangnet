import Proofs.M4.SourceFinalPlansKept

/-! The state in which the choice starts. Registration reads the level
of a body right after it adds the equation of that body, so a run that
returned has the level of every owner. No equation has a read yet, each
has one empty answer, and a fresh program has no plans. -/

namespace RustM4.Configured.SourceFinalPlans

open Aeneas.Std katlang_kernel SourceSealing.Runs RustM2
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root

variable {c c1 d : signature.Selection} {g h : graph.Graph} {s : scope.Scopes}
  {f : «structure».Facts} {y z : signature.System} {m u : budget.Meter} {i : graph.Instance}

/-- The entry taken from a table, and what a new one leaves there. -/
private theorem slot_known {T : Type} {v : alloc.vec.Vec T} {i : Usize} {s : Slice T}
    {back : Slice T → alloc.vec.Vec T} {o : Option T} {fill : Option T → Slice T}
    (one : lift (alloc.vec.Vec.deref_mut v) = .ok (s,back))
    (two : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice T) s i = .ok (o,fill)) :
    o = v.val[i.val]? ∧ ∀ a, back (fill (some a)) = RustM3.write v i a := by
  cases Result.ok_injective one
  cases Result.ok_injective ((RustM3.update v i).symm.trans two)
  exact ⟨rfl,fun _ => rfl⟩

/-- Only the conflicts of a family are recorded. -/
private theorem problem_ran (y : signature.System) : ∀ it,
    Returns (fun x => x.2.equations = y.equations ∧ x.2.earlier = y.earlier)
      (signature.equations.Ballot.problem_loop0 it y) := by
  apply signature.equations.Ballot.problem_loop0.fixpoint_induct y
    (motive := fun loop => ∀ it, Returns (fun x => x.2.equations = y.equations ∧ x.2.earlier = y.earlier) (loop it))
  · frame_admissible
  · intro loop ih it v run
    obtain ⟨⟨o,it1⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact ⟨rfl,rfl⟩
    | some p =>
      obtain ⟨b,_,run⟩ := returned run
      split at run
      · cases Result.ok_injective run; exact ⟨rfl,rfl⟩
      · dsimp only at run
        split at run
        · obtain ⟨_,_,run⟩ := returned run
          obtain ⟨_,_,run⟩ := returned run
          obtain ⟨_,_,run⟩ := returned run
          cases Result.ok_injective run
          exact ⟨rfl,rfl⟩
        · exact ih _ v run

private theorem family_ran {x : signature.Signature} (run : signature.equations.family g y i = .ok (x,h,z)) :
    z.equations = y.equations ∧ z.earlier = y.earlier := by
  unfold signature.equations.family signature.equations.Ballot.result at run
  obtain ⟨b,_,run⟩ := returned run
  split at run
  · obtain ⟨⟨o,z1⟩,one,run⟩ := returned run
    unfold signature.equations.Ballot.problem at one
    obtain ⟨_,_,one⟩ := returned one
    obtain ⟨_,_,one⟩ := returned one
    have kept := problem_ran _ _ _ one
    cases o with
    | none =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨x1,h1⟩,two,run⟩ := returned run
      cases Result.ok_injective run
      exact kept
    | some _ => cases Result.ok_injective run; exact kept
  · cases Result.ok_injective run; exact ⟨rfl,rfl⟩

/-- One body is registered. A new equation is found again through its owner. -/
private def Added (y : signature.System) (i : graph.Instance) (z : signature.System) : Prop :=
  z.earlier = y.earlier ∧ (z.equations = y.equations ∨
    ∃ e, z.equations.val = y.equations.val ++ [e] ∧ e.owner = i ∧ e.reads.val = [] ∧
      ∀ o, signature.System.key z i = .ok o → o ≠ none)

private theorem register_ran (run : signature.equations.System.register y g f i = .ok (z,h)) : Added y i z := by
  unfold signature.equations.System.register at run
  obtain ⟨a,_,run⟩ := returned run
  obtain ⟨⟨z1,h1,x⟩,one,run⟩ := returned run
  have first : z1.earlier = y.earlier ∧ (z1.equations = y.equations ∨
      ∃ e k, z1.equations.val = y.equations.val ++ [e] ∧ e.owner = i ∧ e.reads.val = [] ∧
        x = .Known (.Equation k)) := by
    clear run
    cases kind : a.kind with
    | Inferred =>
      rw [kind] at one
      obtain ⟨b,_,one⟩ := returned one
      obtain ⟨⟨z2,t⟩,two,one⟩ := returned one
      cases Result.ok_injective one
      split at two
      · cases Result.ok_injective two
        exact ⟨rfl,.inl rfl⟩
      · obtain ⟨link,_,two⟩ := returned two
        obtain ⟨v,push,two⟩ := returned two
        cases Result.ok_injective two
        exact ⟨rfl,.inr ⟨_,_,SourceSealing.push_ran push,rfl,rfl,rfl⟩⟩
    | Family =>
      rw [kind] at one
      obtain ⟨⟨x1,h2,z2⟩,two,one⟩ := returned one
      cases Result.ok_injective one
      obtain ⟨equations,earlier⟩ := family_ran two
      exact ⟨earlier,.inl equations⟩
    | _ =>
      rw [kind] at one
      cases Result.ok_injective one
      exact ⟨rfl,.inl rfl⟩
  obtain ⟨⟨t,back⟩,two,run⟩ := returned run
  obtain ⟨⟨o,fill⟩,three,run⟩ := returned run
  obtain ⟨entry,put⟩ := slot_known two three
  have size := slot_ran two three
  cases o with
  | none =>
    cases Result.ok_injective run
    refine ⟨first.1,first.2.imp id ?_⟩
    rintro ⟨e,k,more,owner,reads,_⟩
    refine ⟨e,more,owner,reads,fun o ask => ?_⟩
    have short : (back (fill none)).val[i.val]? = none := by
      rw [List.getElem?_eq_none_iff,size]
      exact List.getElem?_eq_none_iff.mp entry.symm
    simp [signature.System.key,signature.System.signature,fetch,short] at ask
  | some old =>
    cases Result.ok_injective run
    refine ⟨first.1,first.2.imp id ?_⟩
    rintro ⟨e,k,more,owner,reads,rfl⟩
    refine ⟨e,more,owner,reads,fun o ask => ?_⟩
    have low := (List.getElem?_eq_some_iff.mp entry.symm).1
    have found : (back (fill (some (signature.Signature.Known (.Equation k))))).val[i.val]? =
        some (.Known (.Equation k)) := by
      rw [put,RustM3.write_val,List.getElem?_set_self low]
    simp only [signature.System.key,signature.System.signature,fetch,deref_val,found,bind_ok] at ask
    cases Result.ok_injective ask
    exact nofun

/-- No equation has a read, and the level of every owner exists. -/
private def Seeded (s : scope.Scopes) (y : signature.System) : Prop :=
  y.earlier = 0#usize ∧ ∀ e ∈ y.equations.val, e.reads.val = [] ∧ ∃ l, s.levels.val[e.owner.val]? = some l

private theorem declare_loop_ran (s : scope.Scopes) (f : «structure».Facts) : ∀ it y g, Seeded s y →
    Returns (fun x => Seeded s x.1) (signature.equations.System.declare_loop1 it y g s.levels s.order s.earlier
      s.start s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads f) := by
  apply signature.equations.System.declare_loop1.fixpoint_induct s.levels s.order s.earlier
    s.start s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads f
    (motive := fun loop => ∀ it y g, Seeded s y → Returns (fun x => Seeded s x.1) (loop it y g))
  · frame_admissible
  · intro loop ih it y g old v run
    obtain ⟨⟨o,it1⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact old
    | some i =>
      obtain ⟨⟨y1,g1⟩,one,run⟩ := returned run
      obtain ⟨earlier,added⟩ := register_ran one
      obtain ⟨o,key,run⟩ := returned run
      cases o with
      | none =>
        have same : y1.equations = y.equations := by
          rcases added with same | ⟨_,_,_,_,found⟩
          · exact same
          · exact absurd rfl (found _ key)
        refine ih _ _ _ ⟨earlier.trans old.1,?_⟩ v run
        rw [same]
        exact old.2
      | some k =>
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        obtain ⟨l,level,run⟩ := returned run
        have here : ∃ l, s.levels.val[i.val]? = some l := by
          simp only [scope.Scopes.level,fetch,deref_val,bind_ok] at level
          cases h : s.levels.val[i.val]? <;> simp [h] at level ⊢
        have next : ∀ v, Seeded s {y1 with units := v} := by
          refine fun v => ⟨earlier.trans old.1,?_⟩
          rcases added with same | ⟨e,more,owner,reads,_⟩
          · dsimp only
            rw [same]
            exact old.2
          · intro e' he
            dsimp only at he
            rw [more] at he
            rcases List.mem_append.mp he with he | he
            · exact old.2 e' he
            · rw [List.mem_singleton.mp he,owner]
              exact ⟨reads,here⟩
        obtain ⟨⟨o,_⟩,_,run⟩ := returned run
        cases o with
        | none => exact ih _ _ _ (next _) v run
        | some _ =>
          obtain ⟨_,_,run⟩ := returned run
          exact ih _ _ _ (next _) v run

private theorem analyze_ran (old : Seeded s y)
    (run : signature.equations.System.analyze y g s f m = .ok (z,h,u)) : Seeded s z := by
  unfold signature.equations.System.analyze at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨b,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨⟨b,_⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨⟨z1,h1⟩,one,run⟩ := returned run
      cases Result.ok_injective run
      unfold signature.equations.System.declare at one
      obtain ⟨v,_,one⟩ := returned one
      obtain ⟨_,_,one⟩ := returned one
      obtain ⟨v1,_,one⟩ := returned one
      obtain ⟨order,_,one⟩ := returned one
      obtain ⟨it,_,one⟩ := returned one
      obtain ⟨⟨z2,h2⟩,two,one⟩ := returned one
      cases Result.ok_injective one
      have next := declare_loop_ran s f it {y with units := v1} g old _ two
      exact next
    · cases Result.ok_injective run
      exact old
  · cases Result.ok_injective run
    exact old

/-- Each equation gets an empty answer. -/
private theorem answers_ran : ∀ c : signature.Selection,
    c.answers.val.length ≤ c.system.equations.val.length →
    Returns (fun x => (Leaves.last x).system = c.system ∧ (Leaves.last x).plans = c.plans ∧
      (Leaves.last x).answers.val.length = c.system.equations.val.length)
      (signature.Selection.prepare_loop0 c) := by
  apply signature.Selection.prepare_loop0.fixpoint_induct
    (motive := fun loop => ∀ c : signature.Selection,
      c.answers.val.length ≤ c.system.equations.val.length →
      Returns (fun x => (Leaves.last x).system = c.system ∧ (Leaves.last x).plans = c.plans ∧
        (Leaves.last x).answers.val.length = c.system.equations.val.length) (loop c))
  · frame_admissible
  · intro loop ih c fit v run
    dsimp only at run
    split at run
    · rename_i low
      obtain ⟨w,push,run⟩ := returned run
      have more : w.val.length = c.answers.val.length + 1 := by
        rw [SourceSealing.push_ran push]; simp
      have below : c.answers.val.length < c.system.equations.val.length := low
      exact ih {c with answers := w} (by dsimp only; omega) v run
    · rename_i high
      have above : ¬ c.answers.val.length < c.system.equations.val.length := high
      cases Result.ok_injective run
      exact ⟨rfl,rfl,by show c.answers.val.length = _; omega⟩

private theorem prepare_ran (first : c.system.earlier = 0#usize)
    (fit : c.answers.val.length ≤ c.system.equations.val.length)
    (run : signature.Selection.prepare c = .ok d) : d.system = c.system ∧ d.plans = c.plans ∧
      d.answers.val.length = c.system.equations.val.length := by
  unfold signature.Selection.prepare at run
  obtain ⟨⟨z,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,x₁,x₂,x₃,x₄,x₅,x₆,x₇,x₈,x₉,y⟩,one,run⟩ := returned run
  obtain ⟨w,two,run⟩ := returned run
  obtain ⟨system,plans,size⟩ := answers_ran _ fit _ one
  cases Result.ok_injective run
  have system : (⟨v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈⟩ : signature.System) = c.system := system
  have plans : v₉ = c.plans := plans
  have none : v₃ = 0#usize := (congrArg signature.System.earlier system).trans first
  subst none
  rw [signature.Selection.prepare_loop1] at two
  simp at two
  exact ⟨system,two.symm.trans plans,size⟩

/-- The state in which the choice starts, and which the later phases keep. -/
structure Begun (s : scope.Scopes) (c : signature.Selection) : Prop where
  sound : Sound c.system
  located : ∀ e ∈ c.system.equations.val, ∃ l, s.levels.val[e.owner.val]? = some l
  answers : c.answers.val.length = c.system.equations.val.length
  plans : c.plans.val = []

theorem Begun.kept (old : Begun s c) (step : Kept c d) : Begun s d := by
  have size : d.system.equations.val.length = c.system.equations.val.length := by
    simpa using congrArg List.length step.system.owners
  refine ⟨step.system.reads old.sound,fun e he => ?_,by rw [step.answers,size,old.answers],
    by rw [step.plans,old.plans]⟩
  have owner : e.owner ∈ d.system.equations.val.map fun e => e.owner := List.mem_map_of_mem he
  rw [step.system.owners] at owner
  obtain ⟨x,hx,same⟩ := List.mem_map.mp owner
  rw [← same]
  exact old.located x hx

/-- **The start of an operation on an empty selection.** -/
theorem source_begun (equations : c.system.equations.val = []) (answers : c.answers.val = [])
    (plans : c.plans.val = []) (first : signature.Selection.reopen c g = .ok c1)
    (next : signature.equations.System.analyze c1.system g s f m = .ok (y,h,u))
    (last : signature.Selection.prepare {c1 with system := y} = .ok d) : Begun s d := by
  unfold signature.Selection.reopen signature.System.reopen at first
  obtain ⟨z,one,first⟩ := returned first
  obtain ⟨⟨_,_⟩,_,one⟩ := returned one
  obtain ⟨⟨_,_⟩,_,one⟩ := returned one
  obtain ⟨_,_,first⟩ := returned first
  cases Result.ok_injective one
  cases Result.ok_injective first
  have start := analyze_ran (s := s) ⟨UScalar.eq_of_val_eq (by simp [equations]),by simp [equations]⟩ next
  obtain ⟨system,same,size⟩ := prepare_ran (c := _) start.1 (by simp [answers]) last
  dsimp only at system same size
  refine ⟨?_,?_,by rw [size,system],by rw [same,plans]⟩
  · rw [system]
    intro e he r hr
    rw [(start.2 e he).1] at hr
    cases hr
  · rw [system]
    exact fun e he => (start.2 e he).2

/-- The empty selection has no equations, answers or plans. -/
theorem empty_selection (run : signature.Selection.empty = .ok c) :
    c.system.equations.val = [] ∧ c.answers.val = [] ∧ c.plans.val = [] := by
  unfold signature.Selection.empty signature.System.new at run
  obtain ⟨_,one,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective one
  cases Result.ok_injective run
  exact ⟨rfl,rfl,rfl⟩

end RustM4.Configured.SourceFinalPlans
