import Proofs.M4.SourceChoosingItems

/-! What closing a group adds to its parent, which names a walk finds, and
which names the owner of an equation already has. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {g h k a b : graph.Graph} {o u : Nat → Prop} {ps qs : List graph.Pattern} {m n M N : Nat}
  {p q : graph.Pattern} {c d : graph.Patterns} {v w : alloc.vec.Vec graph.Pattern} {ns : List Nat}
  {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map} {R : graph.Node → Prop}

private theorem lighter_walk {ps qs : List graph.Pattern} (same : List.Forall₂ Same ps qs) :
    ∀ {xs ys}, Patterns.Expansion a ps xs → Patterns.Expansion a qs ys → xs.length ≤ ys.length := by
  induction same with
  | nil => intro xs ys one _; cases one; exact Nat.zero_le _
  | cons eq _ ih =>
    intro xs ys one two
    cases one with
    | node here down rest =>
      cases two with
      | node there below across =>
        have tail := ih rest across
        simp only [List.length_cons,List.length_append]
        rcases eq with leaf | eq
        · rw [leaf] at here
          cases (show _ = [] from here)
          cases down
          simp only [List.length_nil]; omega
        · rw [eq] at here
          have := Patterns.Expansion.unique (Patterns.Expansion.node here down .empty) (.node there below .empty)
          have := congrArg List.length this
          simp only [List.length_cons,List.length_append,List.length_nil] at this
          omega

/-- A group that keeps every item walks at least as far as the original. -/
theorem lighter (same : List.Forall₂ Same ps qs) (x : Sure a o ps m) (y : Sure a o qs n) : m ≤ n := by
  obtain ⟨xs,one,rfl⟩ := x.here
  obtain ⟨ys,two,rfl⟩ := y.here
  exact lighter_walk same one two

theorem singleton_runs (s : Slice graph.Pattern) :
    signature.shapes.singleton s ⦃ o => ∀ v, o = some v → s.val = [v] ⦄ := by
  unfold signature.shapes.singleton
  dsimp only
  split
  · rename_i one
    have size : s.val.length = 1 := by simpa using congrArg UScalar.val one
    step with fetched as ⟨o,at'⟩
    cases o with
    | none => exact returns rfl (by simp)
    | some x =>
      dsimp only
      step with collecting_runs as ⟨b⟩
      split
      · exact returns rfl (by simp)
      · refine returns rfl fun v eq => ?_
        cases eq
        obtain ⟨y,eq⟩ := List.length_eq_one_iff.mp size
        rw [eq] at at' ⊢
        simpa using at'.symm
  · exact returns rfl (by simp)

/-- Closing a group adds nothing or one pattern to the parent. The walk of
that pattern has at most one step more than the walk of the kept list. -/
theorem closing_runs (down : Patterns.child p = some d) (first : a.patterns.val[d.val]? = some v)
    (read : a.patterns.val[c.val]? = some w) (old : ¬o d.val) (out : ¬o c.val)
    (below : Sure a o v.val m) (walk : Sure a o w.val n) (names : Listed ns w.val)
    (place : Host.Bounds.Located p.written) :
    signature.shapes.close a p c ⦃ r => ∀ q, r = some q →
      Listed ns [q] ∧ ∃ k, k ≤ n + 1 ∧ Sure a o [q] k ⦄ := by
  have low := (List.getElem?_eq_some_iff.mp read).1
  have group : ∀ {q : graph.Pattern} {d v m}, Patterns.child q = some d → Host.Bounds.Located q.written →
      ¬o d.val → a.patterns.val[d.val]? = some v → Sure a o v.val m → m ≤ n →
      Listed ns [q] ∧ ∃ k, k ≤ n + 1 ∧ Sure a o [q] k := by
    intro q d v m eq there free at' walk few
    refine ⟨fun r mem => ?_,m+1,by omega,walk.group eq free at'⟩
    rw [List.mem_singleton.mp mem]
    exact ⟨fun x bound => (by rw [child_spells eq] at bound; cases bound),there⟩
  unfold signature.shapes.close
  step with items_low low as ⟨items,x,found,content⟩
  cases Option.some.inj (read.symm.trans found)
  step with emptiness as ⟨empty⟩
  split
  · exact returns rfl (by simp)
  · step with unchanged_runs down first read as ⟨same,ok⟩
    split
    · refine returns rfl fun q eq => ?_
      cases eq
      exact group down place old first below (lighter (ok ‹_›) below walk)
    · have new : ∀ {k : graph.PatternKind} {r : graph.Pattern}, r.kind = k →
          (k = .Sequence c ∨ k = .List c ∨ k = .Unpack c) → Patterns.child r = some c := by
        intro k r eq cases'
        unfold Patterns.child
        rw [eq]
        rcases cases' with rfl | rfl | rfl <;> rfl
      cases kind : p.kind
      case Sequence =>
        simp only [bind_ok,uncurry_apply_pair,ite_true]
        step with singleton_runs as ⟨one,single⟩
        cases one with
        | none =>
          refine returns rfl fun q eq => ?_
          cases eq
          exact group (new rfl (.inl rfl)) trivial out read walk le_rfl
        | some x =>
          refine returns rfl fun q eq => ?_
          cases eq
          have alone := single _ rfl
          rw [content] at alone
          rw [alone] at names walk
          exact ⟨names,n,by omega,walk⟩
      case List =>
        simp only [bind_ok,uncurry_apply_pair,Bool.false_eq_true,ite_false]
        refine returns rfl fun q eq => ?_
        cases eq
        exact group (new rfl (.inr (.inl rfl))) trivial out read walk le_rfl
      case Unpack =>
        simp only [bind_ok,uncurry_apply_pair,Bool.false_eq_true,ite_false]
        refine returns rfl fun q eq => ?_
        cases eq
        exact group (new rfl (.inr (.inr rfl))) trivial out read walk le_rfl
      all_goals exact absurd down (by simp [Patterns.child,kind])

/-- A walk binds the names of the lists that it opens. -/
theorem walked (all : ∀ v ∈ a.patterns.val, Listed ns v.val) {xs : List graph.Pattern}
    (e : Patterns.Expansion a ps xs) (top : Listed ns ps) : Listed ns xs := by
  induction e with
  | empty => exact top
  | node here _ _ below rest =>
    intro r mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact top _ List.mem_cons_self
    · rcases List.mem_append.mp mem with hit | hit
      · refine below ?_ r hit
        unfold Patterns.Contents at here
        split at here
        · subst here; exact fun _ no => absurd no List.not_mem_nil
        · obtain ⟨v,read,rfl⟩ := here
          exact all v (List.mem_of_getElem? read)
      · exact rest (fun s h => top s (List.mem_cons_of_mem _ h)) r hit

private theorem names_loop {K : Nat} (room : K < Usize.max) : ∀ (xs : List graph.Pattern)
    (z : walk.PatternWalk) t ws, Patterns.Ready a z xs → Listed ns xs → Pool (· ∈ ns) t ws K →
      signature.shapes.names_loop a t z ⦃ u => ∃ zs, Pool (· ∈ ns) u zs K ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro z t ws ready _ pool
    obtain ⟨_,next,_⟩ := Patterns.advance ready
    rw [signature.shapes.names_loop.eq_def,next,bind_ok]
    exact returns rfl ⟨ws,pool⟩
  | cons p xs ih =>
    intro z t ws ready names pool
    obtain ⟨e,next,rest⟩ := Patterns.advance ready
    rw [signature.shapes.names_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair,List.head?_cons]
    have later : Listed ns xs := fun r mem => names r (List.mem_cons_of_mem _ mem)
    cases kind : p.kind
    case Bind b =>
      dsimp only
      have known := ((names p List.mem_cons_self).1 b.name (by simp [spelled,kind])).1
      step with pool.insert room (x := b.name) known as ⟨fresh,u,ok⟩
      cases fresh
      · exact ih e u ws rest later (by simpa using ok)
      · exact ih e u _ rest later (by simpa using ok.2)
    all_goals exact ih e t ws rest later pool

/-- The names of a stored list, as a table that later merges extend. -/
theorem names_runs (read : a.patterns.val[c.val]? = some v) {xs : List graph.Pattern}
    (walk : Patterns.Expansion a v.val xs) (all : ∀ v ∈ a.patterns.val, Listed ns v.val)
    (room : ns.length < Usize.max) :
    signature.shapes.names a c ⦃ t => ∃ ws, Pool (· ∈ ns) t ws ns.length ⦄ := by
  unfold signature.shapes.names
  step with Pool.fresh (· ∈ ns) ns (fun _ h => h) as ⟨t,pool⟩
  obtain ⟨z,start,ready⟩ := Patterns.start read walk
  rw [start,bind_ok]
  exact names_loop room xs z t ns ready (walked all walk (all v (List.mem_of_getElem? read))) pool

private theorem copy_loop : ∀ (xs : List graph.Pattern) (it : core.slice.iter.Iter graph.Pattern)
    (out : alloc.vec.Vec graph.Pattern), Rest it xs → out.val.length + xs.length ≤ Usize.max →
      signature.shapes.copy_own_loop it out ⦃ z => z.val = out.val ++ xs ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it out rest _
    rw [signature.shapes.copy_own_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl (by simp)
  | cons x xs ih =>
    intro it out rest size
    simp only [List.length_cons] at size
    obtain ⟨j,next,after⟩ := more rest
    obtain ⟨z,run,eq⟩ := RustM2.push out x (by omega)
    rw [signature.shapes.copy_own_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    rw [run,bind_ok]
    refine WP.spec_mono (ih j z after (by rw [eq]; simp; omega)) fun r same => ?_
    rw [same,eq]; simp

theorem copy_runs (read : a.patterns.val[c.val]? = some v) :
    signature.shapes.copy_own a c ⦃ z => z.val = v.val ⦄ := by
  unfold signature.shapes.copy_own
  step with items_low (List.getElem?_eq_some_iff.mp read).1 as ⟨s,x,found,eq⟩
  cases Option.some.inj (read.symm.trans found)
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  refine WP.spec_mono (copy_loop v.val _ _ (by rw [← eq]; exact RustM2.rest_start s) (by simp)) ?_
  intro z same
  simpa using same

/-- Whether the owner's surroundings bind a name. -/
theorem forwardable_runs (w : World g s f t R) {i : graph.Instance} (low : i.val < g.bodies.val.length)
    (x : graph.Name) : signature.System.forwardable s i x ⦃ _o => True ⦄ := by
  obtain ⟨o,run⟩ := w.visible i x low
  rw [scope.Scopes.select,scope.Scopes.select_loop.eq_def] at run
  obtain ⟨_,here,_⟩ := returned run
  unfold scope.Scopes.here at here
  obtain ⟨_,_,here⟩ := returned here
  obtain ⟨_,_,here⟩ := returned here
  obtain ⟨y,member,_⟩ := returned here
  obtain ⟨l,read⟩ : ∃ l, s.levels.val[i.val]? = some l := ⟨_,List.getElem?_eq_getElem (by rw [w.levels]; exact low)⟩
  unfold signature.System.forwardable
  rw [member,bind_ok]
  dsimp only
  split
  · rw [(SourceScheduledTables.level_iff ..).mpr read,bind_ok]
    split
    · exact returns rfl trivial
    · rename_i j eq
      step with select_low w (w.parents l (List.mem_of_getElem? read) j eq) as ⟨r⟩
      cases r with
      | none => exact returns rfl trivial
      | some d => cases d <;> exact returns rfl trivial
  · exact returns rfl trivial

end RustM4.Configured.SourceChoosing
