import Proofs.M4.SourceAnsweringStock
import Proofs.M4.SourceAnsweringTargets
import Proofs.M4.SourceAnsweringCalm

/-! One pass over the names of a level. Every name gets the resolution which
the scopes give now, and every stored answer is final. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve

variable {g : graph.Graph} {s : scope.Scopes} {W : World} {f x y : Facts} {c d : Changes}
  {i : graph.Instance} {w : graph.Name} {r : Resolution}

/-- The resolution of a name against the lookup of the scopes. -/
private theorem resolved {k : scope.Chain} (run : queries.Facts.resolve f g s i w k c = .ok (r,d)) :
    (k = .OpenHead → ∀ m, r = .Direct m ↔ m ≠ f.prelude.directive ∧ Sees s i w m) ∧
    (k = .Lexical → (r = .Pending ∨ r = .Missing ∨ r = .Parameter i ∨
      r = .Direct f.prelude.directive) → Grows f.prelude.directive s i w) := by
  unfold queries.Facts.resolve at run
  obtain ⟨o,select,run⟩ := returned run
  have found := found_iff.mp select
  have one : ∀ {c q}, Found s w c (some i) q → ∀ {p}, Found s w c (some i) p → q = p :=
    fun a _ b => Result.ok_injective ((found_iff.mpr a).symm.trans (found_iff.mpr b))
  cases o with
  | none =>
    obtain ⟨⟨p,c1⟩,_,run⟩ := returned run
    obtain ⟨b,chain,run⟩ := returned run
    refine ⟨?_,fun eq _ => ⟨none,eq ▸ found,.inl rfl⟩⟩
    rintro rfl m
    cases Result.ok_injective chain
    simp only [↓reduceIte] at run
    have empty : ¬Sees s i w m := by
      rintro ⟨o,hit⟩
      cases one found hit
    split at run <;> cases Result.ok_injective run <;> simp [empty]
  | some q =>
    cases q with
    | Parameter id p =>
      cases Result.ok_injective run
      refine ⟨?_,?_⟩
      · rintro rfl m
        have empty : ¬Sees s i w m := by
          rintro ⟨o,hit⟩
          cases one found hit
        simp [empty]
      · rintro rfl kind
        have same : id = i := by simpa using kind
        exact ⟨_,found,.inr (.inr ⟨p,by rw [same]⟩)⟩
    | Property o m =>
      obtain ⟨b,chain,run⟩ := returned run
      refine ⟨?_,?_⟩
      · rintro rfl q
        cases Result.ok_injective chain
        simp only [↓reduceIte] at run
        have seen : Sees s i w q ↔ q = m := by
          constructor
          · rintro ⟨o',hit⟩
            cases one found hit
            rfl
          · rintro rfl
            exact ⟨o,found⟩
        rw [seen]
        split at run
        next eq =>
          cases Result.ok_injective run
          constructor
          · intro no
            cases no
          · rintro ⟨other,rfl⟩
            exact (other eq).elim
        next ne =>
          cases Result.ok_injective run
          constructor
          · rintro ⟨⟩
            exact ⟨ne,rfl⟩
          · rintro ⟨_,rfl⟩
            rfl
      · rintro rfl kind
        cases Result.ok_injective chain
        simp only [Bool.false_eq_true,↓reduceIte] at run
        cases Result.ok_injective run
        have same : m = f.prelude.directive := by simpa using kind
        exact ⟨_,found,.inr (.inl ⟨o,by rw [same]⟩)⟩

/-- The resolution of one node, as in `Fresh`. -/
private def Apt (g : graph.Graph) (s : scope.Scopes) (W : World) (i : graph.Instance) (x : Facts)
    (n : graph.Node) : Prop :=
  ∀ e w site r, g.nodes.val[n.val]? = some e → e.term = .Read w →
    s.sites.val[n.val]? = some (some site) → x.references.val[n.val]? = some r →
    (site.in_open = true → ∀ m, r.resolution = .Direct m ↔ W.see i w m) ∧
    (site.in_open = false →
      (r.resolution = .Pending ∨ r.resolution = .Missing ∨ r.resolution = .Parameter i) →
      Grows x.prelude.directive s i w)

/-- The references of two facts agree in their opens. -/
def Unmoved (f x : Facts) : Prop :=
  ∀ n : Nat, (x.references.val[n]?).map (·.open) = (f.references.val[n]?).map (·.open)

/-- The state of one pass over the names of a level. -/
private structure Pass (g : graph.Graph) (s : scope.Scopes) (W : World) (i : graph.Instance)
    (f : Facts) (all xs : List graph.Node) (x : Facts) (c : Changes) : Prop where
  stores : Stores g s f x
  opens : Unmoved f x
  apt : ∀ n ∈ all, n ∈ xs ∨ Apt g s W i x n
  log : c.answers.val = []

private theorem Pass.skip {all xs n} (h : Pass g s W i f all (n::xs) x c)
    (here : Apt g s W i x n) : Pass g s W i f all xs x c := by
  refine ⟨h.stores,h.opens,fun m mem => ?_,h.log⟩
  rcases h.apt m mem with mem | apt
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact .inr here
    · exact .inl mem
  · exact .inr apt

private theorem Pass.write {all xs n q back v c'} (h : Pass g s W i f all (n::xs) x c)
    (run : Facts.at x n = .ok (q,back)) (clean : Clean g s f c')
    (keep : opens.Facts.keep (back {q with resolution := v}) c' = .ok (y,d))
    (here : ∀ e w site, g.nodes.val[n.val]? = some e → e.term = .Read w →
      s.sites.val[n.val]? = some (some site) →
      (site.in_open = true → ∀ m, v = .Direct m ↔ W.see i w m) ∧
      (site.in_open = false → (v = .Pending ∨ v = .Missing ∨ v = .Parameter i) →
        Grows f.prelude.directive s i w)) : Pass g s W i f all xs y d := by
  obtain ⟨read,shape⟩ := at_read run
  subst shape
  have stores : Stores g s f
      {x with references := RustM3.write x.references n {q with resolution := v}} := by
    obtain ⟨rs,t,rfl,rest⟩ := h.stores
    exact ⟨_,t,rfl,rest⟩
  obtain ⟨last,refs,empty⟩ := stores.keep clean keep
  have same : y.prelude = f.prelude := by
    obtain ⟨_,_,eq,_⟩ := last
    rw [eq]
  have old : x.prelude = f.prelude := by
    obtain ⟨_,_,eq,_⟩ := h.stores
    rw [eq]
  have inside : n.val < x.references.val.length := (List.getElem?_eq_some_iff.mp read).1
  have get : ∀ m : Nat, y.references.val[m]? =
      if m = n.val then some {q with resolution := v} else x.references.val[m]? := by
    intro m
    rw [refs,RustM3.write_val,List.getElem?_set]
    by_cases eq : n.val = m
    · simp [eq,eq ▸ inside]
    · simp [eq,Ne.symm eq]
  refine ⟨last,fun m => ?_,fun m mem => ?_,empty⟩
  · rw [← h.opens m,get]
    split
    next eq => rw [eq,read]; rfl
    next => rfl
  have known : m = n → Apt g s W i y m := by
    rintro rfl e w site r node term at_ ref
    rw [get,ite_eq_left rfl] at ref
    cases Option.some.inj ref
    rw [same]
    exact here e w site node term at_
  by_cases eq : m = n
  · exact .inr (known eq)
  rcases h.apt m mem with mem | apt
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact (eq rfl).elim
    · exact .inl mem
  · refine .inr fun e w site r node term at_ ref => ?_
    rw [get,ite_eq_right (fun same => eq (UScalar.eq_of_val_eq same))] at ref
    rw [same,← old]
    exact apt e w site r node term at_ ref

private theorem other {n : graph.Node} {e} (node : graph.Graph.expr g n = .ok e)
    (no : ∀ w, e.term ≠ .Read w) : Apt g s W i x n := by
  intro e' w site r read term
  cases Option.some.inj (((Admit.expr_iff g n e).mp node).symm.trans read)
  exact (no w term).elim

private theorem unplaced {n : graph.Node} (site : scope.Scopes.site s n = .ok none) :
    Apt g s W i x n := by
  intro e w o r _ _ at_
  cases Result.ok_injective ((site_iff.mpr at_).symm.trans site)

private theorem passing {all : List graph.Node} (ready : Ready g s f) (stocked : Stocked g s f)
    (same : world g s f = W) : ∀ it xs x c, Rest it xs → Pass g s W i f all xs x c →
      Returns (fun p => Pass g s W i f all [] p.1 p.2) (queries.Facts.reads_loop it x g s i c) := by
  apply queries.Facts.reads_loop.fixpoint_induct g s i
    (motive := fun loop => ∀ it xs x c, Rest it xs → Pass g s W i f all xs x c →
      Returns (fun p => Pass g s W i f all [] p.1 p.2) (loop it x c))
  · frame_admissible
  intro loop ih it xs x c rest h y run
  dsimp only at run
  obtain ⟨⟨o,it1⟩,next,run⟩ := returned run
  rcases next_rest rest next with ⟨rfl,rfl⟩ | ⟨n,ys,rfl,rfl,later⟩
  · cases Result.ok_injective run
    exact h
  obtain ⟨e,node,run⟩ := returned run
  have prelude_ : x.prelude = f.prelude := by
    obtain ⟨_,_,eq,_⟩ := h.stores
    rw [eq]
  split at run
  all_goals first
    | exact ih _ _ _ _ later (h.skip (other node (by
        rename_i eq
        intro w at_
        rw [eq] at at_
        cases at_))) _ run
    | rename_i w eq
      obtain ⟨o,site,run⟩ := returned run
      cases o with
      | none => exact ih _ _ _ _ later (h.skip (unplaced site)) _ run
      | some o =>
        obtain ⟨k,chain,run⟩ := returned run
        obtain ⟨⟨v,c1⟩,look,run⟩ := returned run
        obtain ⟨⟨x1,c2,v1,b⟩,first,run⟩ := returned run
        obtain ⟨⟨c3,v2⟩,second,run⟩ := returned run
        obtain ⟨⟨q,back⟩,at_,run⟩ := returned run
        obtain ⟨⟨x3,c4⟩,keep,run⟩ := returned run
        have walk := run
        have ready' := h.stores.ready ready
        have stocked' := h.stores.stocked stocked
        have clean1 : Clean g s x c1 := Clean.resolve ready' stocked' (.empty h.log) look
        have stay : x1 = x ∧ c2 = c1 ∧ v1 = v ∧ (b = true → v = .Direct x.prelude.directive) := by
          split at first
          all_goals first
            | (cases Result.ok_injective first; exact ⟨rfl,rfl,rfl,by simp⟩)
            | (obtain ⟨b1,test,first⟩ := returned first
               cases Result.ok_injective first
               refine ⟨rfl,rfl,rfl,?_⟩
               intro yes
               split at test
               next eq => rw [eq]
               next =>
                 cases Result.ok_injective test
                 cases yes)
        obtain ⟨rfl,rfl,rfl,special⟩ := stay
        have last : Clean g s x1 c3 ∧ (v2 = v1 ∨ b = true) := by
          split at second
          next yes =>
            obtain ⟨b1,_,second⟩ := returned second
            split at second
            · cases Result.ok_injective second
              exact ⟨clean1,.inl rfl⟩
            · obtain ⟨⟨r,c'⟩,more,second⟩ := returned second
              obtain ⟨_,_,second⟩ := returned second
              cases Result.ok_injective second
              exact ⟨clean1.opened ready' stocked' more,.inr yes⟩
          · cases Result.ok_injective second
            exact ⟨clean1,.inl rfl⟩
        obtain ⟨one,two⟩ := resolved look
        refine ih _ _ _ _ later (h.write at_ (h.stores.clean.mpr last.1) keep ?_) _ walk
        intro e' w' o' read term at'
        cases Option.some.inj (((Admit.expr_iff g n e).mp node).symm.trans read)
        cases Result.ok_injective ((site_iff.mpr at').symm.trans site)
        have named : w = w' := by injection eq.symm.trans term
        subst named
        rw [prelude_] at one two special
        refine ⟨fun yes m => ?_,fun no kind => ?_⟩
        · simp only [yes,↓reduceIte] at chain
          cases Result.ok_injective chain
          have exactly := one rfl
          rcases last.2 with eq | eq
          · rw [eq,← same]
            exact exactly m
          · exact (((exactly _).mp (special eq)).1 rfl).elim
        · simp only [no,Bool.false_eq_true,↓reduceIte] at chain
          cases Result.ok_injective chain
          refine two rfl ?_
          rcases last.2 with eq | eq
          · rw [eq] at kind
            rcases kind with kind | kind | kind <;> simp [kind]
          · exact .inr (.inr (.inr (special eq)))

/-- After the projection of a level its names have their present resolution,
its targets are as before, and every answer is final and stored. -/
theorem projection (ready : Ready g s f) (stocked : Stocked g s f) (same : world g s f = W)
    (log : c.answers.val = []) (run : queries.Facts.project f g s i c = .ok (x,d)) :
    ∃ y, Stores g s f y ∧ Unmoved f y ∧ Calm y x ∧ Fresh g s W x i ∧ d.answers.val = [] := by
  have empty := projected log _ run
  unfold queries.Facts.project at run
  obtain ⟨⟨y,c1⟩,first,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  have calm := calm_expressions run
  unfold queries.Facts.reads at first
  obtain ⟨l,level,first⟩ := returned first
  obtain ⟨it,start,first⟩ := returned first
  cases Result.ok_injective start
  have pass := passing (all := l.occurrences.val) ready stocked same _ _ _ _ (rest_start _)
    ⟨stocked.stores,fun _ => rfl,fun n mem => .inl (by simpa [deref_val] using mem),log⟩ _ first
  refine ⟨y,pass.stores,pass.opens,calm,?_,empty⟩
  refine Fresh.same ?_ calm.prelude fun n => ?_
  · intro l' level' n mem e w site r node term at_ ref
    cases Option.some.inj (level'.symm.trans (level_iff.mp level))
    rcases pass.apt n mem with no | apt
    · cases no
    · exact apt e w site r node term at_ ref
  · have both := congrArg (Option.map Prod.fst) (calm.refs n)
    simpa [Option.map_map,Function.comp_def] using both

end RustM4.Configured.SourceAnswering
