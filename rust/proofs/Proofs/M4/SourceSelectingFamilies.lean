import Proofs.M4.SourceSelectingBase
import Proofs.M4.SourceChoosingItems

/-! The flat signature of a clause family. Every clause votes with the names of
its list, and the names that win become one new list. -/

namespace RustM4.Configured.SourceSelecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing

variable {g h : graph.Graph} {y : signature.System} {L N k n : Nat}

/-- The items of a stored list. -/
def items (g : graph.Graph) (ps : graph.Patterns) : Nat :=
  ((g.patterns.val[ps.val]?).map fun v => v.val.length).getD 0

/-- The lists of the clauses of a body, each once. -/
def ballots (a : graph.Algorithm) : List graph.Patterns := (a.arms.val.map fun z => z.patterns).dedup

/-- The items in the lists of the clauses of a body. A list that several clauses share counts once. -/
def voters (g : graph.Graph) (a : graph.Algorithm) : Nat := ((ballots a).map (items g)).sum

/-- A vote is an item of a stored list. -/
private def Voter (g : graph.Graph) (p : graph.Pattern) : Prop := ∃ v ∈ g.patterns.val, p ∈ v.val

/-- The place `q` of a list is counted: the table knows its name there. -/
private def Held (g : graph.Graph) (i : scope.Index Unit) (q : graph.Patterns × Usize) : Prop :=
  ∃ v p n x, g.patterns.val[q.1.val]? = some v ∧ v.val[q.2.val]? = some p ∧
    signature.equations.ordinary p = .ok (some n) ∧ Entry i q.2 n x

/-- The votes so far. Each entry of the table stands for its own place in a list of `hs`. -/
private structure Polled (g : graph.Graph) (hs : List graph.Patterns) (k : Nat)
    (v : alloc.vec.Vec (Option graph.Pattern)) (w : alloc.vec.Vec (alloc.vec.Vec graph.Name))
    (i : scope.Index Unit) : Prop where
  table : Aligned i
  seen : ∃ qs : List (graph.Patterns × Usize), qs.Nodup ∧ qs.length = i.entries.val.length ∧
    ∀ q ∈ qs, q.1 ∈ hs ∧ Held g i q
  votes : ∀ p, some p ∈ v.val → Voter g p
  names : ∀ x ∈ w.val, x.val.length ≤ i.entries.val.length
  size : v.val.length = k

/-- The places of duplicate-free lists are at most their items. -/
private theorem places_few {hs : List graph.Patterns} {qs : List (graph.Patterns × Usize)} (once : qs.Nodup)
    (inside : ∀ q ∈ qs, q.1 ∈ hs ∧ q.2.val < items g q.1) : qs.length ≤ (hs.map (items g)).sum := by
  have all : (qs.map fun q => (q.1,q.2.val)).Nodup := once.map fun a b eq => by
    obtain ⟨one,two⟩ := Prod.mk.inj eq
    exact Prod.ext one (UScalar.eq_of_val_eq two)
  have sub : (qs.map fun q => (q.1,q.2.val)) ⊆ hs.flatMap fun h => (List.range (items g h)).map fun j => (h,j) := by
    intro x mem
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    obtain ⟨one,two⟩ := inside q hq
    exact List.mem_flatMap.mpr ⟨q.1,one,List.mem_map.mpr ⟨q.2.val,List.mem_range.mpr two,rfl⟩⟩
  have := (List.subperm_of_subset all sub).length_le
  rw [List.length_map,List.length_flatMap] at this
  simpa using this

private theorem Polled.few {hs v w i} (x : Polled g hs k v w i) : i.entries.val.length ≤ (hs.map (items g)).sum := by
  obtain ⟨qs,once,count,all⟩ := x.seen
  rw [←count]
  refine places_few once fun q mem => ⟨(all q mem).1,?_⟩
  obtain ⟨_,v,_,_,_,read,item,_⟩ := all q mem
  simp only [items,read,Option.map_some,Option.getD_some]
  exact (List.getElem?_eq_some_iff.mp item).1

private theorem ordinary_runs (p : graph.Pattern) : signature.equations.ordinary p ⦃ _o => True ⦄ := by
  unfold signature.equations.ordinary
  cases p.kind with
  | Bind b =>
    dsimp only
    split
    · exact returns rfl trivial
    · refine via (fun _ => True) (by cases b.mode <;> exact returns rfl trivial) fun _ _ => ?_
      split <;> exact returns rfl trivial
  | _ => exact returns rfl trivial

private theorem record_loop_runs {hs : List graph.Patterns} {arm : graph.Patterns} (named : arm ∈ hs)
    (room : (hs.map (items g)).sum < Usize.max) {u : alloc.vec.Vec graph.Pattern}
    (stored : g.patterns.val[arm.val]? = some u) :
    ∀ (xs : List graph.Pattern) (it : Cursor graph.Pattern) (v : alloc.vec.Vec (Option graph.Pattern))
      (w : alloc.vec.Vec (alloc.vec.Vec graph.Name)) (i : scope.Index Unit), Rest it.iter xs →
      it.count.val + xs.length ≤ Usize.max → u.val.drop it.count.val = xs → Polled g hs k v w i →
      signature.equations.Ballot.record_loop it v w i ⦃ v' w' i' => Polled g hs k v' w' i' ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it v w i rest _ _ polled
    rw [signature.equations.Ballot.record_loop.eq_def,last rest,bind_ok]
    exact returns rfl polled
  | cons p xs ih =>
    intro it v w i rest count drop polled
    obtain ⟨j,next,tail,step'⟩ := advance rest count
    simp only [List.length_cons] at count
    have here : u.val[it.count.val]? = some p := by
      have := congrArg (fun l => l[0]?) drop
      simpa using this
    have onward : ∀ v' w' i', Polled g hs k v' w' i' → signature.equations.Ballot.record_loop j v' w' i'
        ⦃ v' w' i' => Polled g hs k v' w' i' ⦄ := fun v' w' i' ok =>
      ih j v' w' i' tail (by omega) (by rw [step',←List.tail_drop,drop]; rfl) ok
    rw [signature.equations.Ballot.record_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨o,spoken,_⟩ := finishes (ordinary_runs p)
    rw [spoken,bind_ok]
    cases o with
    | none => exact onward v w i polled
    | some word =>
      have few := polled.few
      obtain ⟨fresh,i',run,table,flag,change⟩ := Ownership.insert polled.table it.count word () (by omega)
      simp only [run,bind_ok,uncurry_apply_pair]
      cases fresh with
      | false =>
        have same : i' = i := change
        rw [same]
        exact onward v w i polled
      | true =>
        obtain ⟨longer,entries⟩ := (change : i'.entries.val = i.entries.val ++ [()] ∧ ∀ a b y, Entry i' a b y ↔ _)
        have unknown := flag.mp rfl
        have count' : i'.entries.val.length = i.entries.val.length + 1 := by rw [longer]; simp
        have seen : ∃ qs : List (graph.Patterns × Usize), qs.Nodup ∧ qs.length = i'.entries.val.length ∧
            ∀ q ∈ qs, q.1 ∈ hs ∧ Held g i' q := by
          obtain ⟨qs,once,count,all⟩ := polled.seen
          refine ⟨(arm,it.count)::qs,List.nodup_cons.mpr ⟨fun mem => ?_,once⟩,by simp [count,count'],?_⟩
          · obtain ⟨_,v1,p1,n1,x1,read,item,said,entry⟩ := all _ mem
            cases Option.some.inj (read.symm.trans stored)
            cases Option.some.inj (item.symm.trans here)
            cases Option.some.inj (Result.ok_injective (said.symm.trans spoken))
            exact unknown ⟨x1,entry⟩
          · intro q mem
            rcases List.mem_cons.mp mem with rfl | old
            · exact ⟨named,u,p,word,(),stored,here,spoken,(entries _ _ _).mpr (.inr ⟨rfl,rfl,rfl⟩)⟩
            · obtain ⟨one,v1,p1,n1,x1,read,item,said,entry⟩ := all q old
              exact ⟨one,v1,p1,n1,x1,read,item,said,(entries _ _ _).mpr (.inl entry)⟩
        have names : ∀ x ∈ w.val, x.val.length ≤ i'.entries.val.length := fun x h => by
          have := polled.names x h; omega
        simp only [ite_true,lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held]
        cases slot : v.val[it.count.val]? with
        | none =>
          simp only [RustM3.Slots.untouched]
          exact onward v w i' ⟨table,seen,polled.votes,names,polled.size⟩
        | some vote =>
          dsimp only
          cases slot' : w.val[it.count.val]? with
          | none =>
            simp only [RustM3.Slots.untouched]
            refine onward _ w i' ⟨table,seen,?_,names,by rw [edited_size]; exact polled.size⟩
            have all := written_all (v := v) (i := it.count) (x := vote) (P := fun z => ∀ p, z = some p → Voter g p)
              (fun z h p eq => polled.votes p (eq ▸ h)) (fun p eq => polled.votes p (eq ▸ List.mem_of_getElem? slot))
            exact fun p h => all _ h p rfl
          | some few' =>
            have short := polled.names few' (List.mem_of_getElem? slot')
            obtain ⟨names1,push,grown⟩ := RustM2.push few' word (by omega)
            dsimp only
            refine via (fun z => ∀ p, z = some p → Voter g p) ?_ fun vote' ok => ?_
            · cases vote with
              | none =>
                exact returns rfl fun q eq => by
                  cases eq; exact ⟨u,List.mem_of_getElem? stored,List.mem_of_getElem? here⟩
              | some q => exact returns rfl fun p eq => polled.votes p (eq ▸ List.mem_of_getElem? slot)
            simp only [push,bind_ok]
            refine onward _ _ i' ⟨table,seen,?_,?_,by rw [edited_size]; exact polled.size⟩
            · have all := written_all (v := v) (i := it.count) (x := vote')
                (P := fun z => ∀ p, z = some p → Voter g p) (fun z h p eq => polled.votes p (eq ▸ h)) ok
              exact fun p h => all _ h p rfl
            · exact written_all (v := w) (i := it.count) (x := names1)
                (P := fun z => z.val.length ≤ i'.entries.val.length) names (by rw [grown]; simp; omega)

private theorem record_runs {hs : List graph.Patterns} {e : signature.equations.Ballot} {arm : graph.Patterns}
    (named : arm ∈ hs) (room : (hs.map (items g)).sum < Usize.max) (low : arm.val < g.patterns.val.length)
    (polled : Polled g hs k e.votes e.conflicts e.seen) : signature.equations.Ballot.record e g arm
      ⦃ e' => Polled g hs k e'.votes e'.conflicts e'.seen ⦄ := by
  unfold signature.equations.Ballot.record
  step with items_low low as ⟨xs,v,read,eq⟩
  split
  · split <;> exact returns rfl polled
  · simp only [core.slice.Slice.iter,bind_ok,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default]
    step with record_loop_runs named room read xs.val ⟨⟨xs,0⟩,0#usize⟩ e.votes e.conflicts e.seen
      (by simpa using rest_start xs) (by have := xs.property; simp) (by simp [eq]) polled as ⟨v',w',i',ok⟩
    exact ok

/-- The next clause votes, unless the family is invalid already. -/
private theorem arms_runs {a : graph.Algorithm} {id : graph.Instance} (body : graph.Graph.body g id = .ok a)
    (stored : ∀ z ∈ a.arms.val, z.patterns.val < g.patterns.val.length) (room : voters g a < Usize.max)
    (F : signature.equations.Ballot → Usize → Result signature.equations.Ballot)
    (eq : ∀ e i, F e i = do
      let a ← graph.Graph.body g id
      let s := alloc.vec.Vec.deref a.arms
      let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice graph.Arm) s i
      match o with
      | none => Result.ok e
      | some arm =>
        let b := core.option.Option.is_none e.invalid
        let e1 ← if b then signature.equations.Ballot.record e g arm.patterns else Result.ok e
        let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
        F e1 i1) :
    ∀ (xs : List graph.Arm) (i : Usize) (e : signature.equations.Ballot), a.arms.val.drop i.val = xs →
      Polled g (ballots a) k e.votes e.conflicts e.seen →
      F e i ⦃ e' => Polled g (ballots a) k e'.votes e'.conflicts e'.seen ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro i e rest polled
    have out : a.arms.val[i.val]? = none := by
      rw [List.getElem?_eq_none_iff]
      have := congrArg List.length rest
      simp only [List.length_drop,List.length_nil] at this
      omega
    rw [eq,body]
    simp only [bind_ok,deref_val,fetch,out]
    exact returns rfl polled
  | cons z xs ih =>
    intro i e rest polled
    have at_i : a.arms.val[i.val]? = some z := by
      have := congrArg (fun l => l[0]?) rest
      simpa using this
    have less : i.val < a.arms.val.length := (List.getElem?_eq_some_iff.mp at_i).1
    have next := follows i less a.arms.property
    have mem := List.mem_of_getElem? at_i
    rw [eq,body]
    simp only [bind_ok,deref_val,fetch,at_i]
    refine via (fun e' => Polled g (ballots a) k e'.votes e'.conflicts e'.seen) ?_ fun e' ok => ?_
    · split
      · exact record_runs (List.mem_dedup.mpr (List.mem_map.mpr ⟨z,mem,rfl⟩)) room (stored z mem) polled
      · exact returns rfl polled
    · simp only [lift,bind_ok]
      exact ih (core.num.Usize.saturating_add i 1#usize) e' (by rw [next,←List.tail_drop,rest]; rfl) ok

private theorem slots_runs : ∀ (xs : List graph.Pattern) (it : Iter graph.Pattern)
    (v : alloc.vec.Vec (Option graph.Pattern)) (w : alloc.vec.Vec (alloc.vec.Vec graph.Name)), Rest it xs →
      (∀ x ∈ v.val, x = none) → (∀ x ∈ w.val, x.val = []) → v.val.length + xs.length ≤ Usize.max →
      w.val.length = v.val.length → signature.equations.ballots_loop1 it v w ⦃ v' w' => (∀ x ∈ v'.val, x = none) ∧
        (∀ x ∈ w'.val, x.val = []) ∧ v'.val.length = v.val.length + xs.length ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it v w rest one two _ _
    rw [signature.equations.ballots_loop1.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨one,two,rfl⟩
  | cons p xs ih =>
    intro it v w rest one two room same
    obtain ⟨j,next,tail⟩ := more rest
    simp only [List.length_cons] at room ⊢
    obtain ⟨v1,push,grown⟩ := RustM2.push v none (by omega)
    obtain ⟨w1,push',grown'⟩ := RustM2.push w (alloc.vec.Vec.new graph.Name) (by omega)
    rw [signature.equations.ballots_loop1.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair,push,push',bind_ok]
    refine WP.spec_mono (ih j v1 w1 tail ?_ ?_ (by rw [grown]; simp; omega) (by rw [grown,grown']; simp [same])) ?_
    · intro x mem
      rw [grown,List.mem_append,List.mem_singleton] at mem
      exact mem.elim (one x) id
    · intro x mem
      rw [grown',List.mem_append,List.mem_singleton] at mem
      exact mem.elim (two x) fun eq => by rw [eq]; rfl
    · rintro ⟨v2,w2⟩ ⟨a,b,c⟩
      exact ⟨a,b,by rw [c,grown]; simp; omega⟩

/-- All clauses have voted. The first clause fixes the number of places. -/
private theorem ballots_runs {a : graph.Algorithm} {id : graph.Instance} (body : graph.Graph.body g id = .ok a)
    (stored : ∀ z ∈ a.arms.val, z.patterns.val < g.patterns.val.length) (room : voters g a < Usize.max) :
    signature.equations.ballots g id ⦃ e => ∃ k, Polled g (ballots a) k e.votes e.conflicts e.seen ∧
      (k = 0 ∨ ∃ v ∈ g.patterns.val, k = v.val.length) ⦄ := by
  obtain ⟨i,start,table,empty,_⟩ := Ownership.empty Unit
  unfold signature.equations.ballots
  rw [start,body]
  simp only [bind_ok,deref_val,fetch]
  cases first : a.arms.val[(0#usize : Usize).val]? with
  | none =>
    have fresh : Polled g (ballots a) 0 (alloc.vec.Vec.new (Option graph.Pattern))
        (alloc.vec.Vec.new (alloc.vec.Vec graph.Name)) i :=
      ⟨table,⟨[],by simp,by rw [empty]; rfl,by simp⟩,by simp,by simp,by simp⟩
    refine WP.spec_mono (arms_runs body stored room (signature.equations.ballots_loop0 g id)
      (fun e i => signature.equations.ballots_loop0.eq_def g id e i) a.arms.val 0#usize _ (by simp) fresh) ?_
    exact fun e ok => ⟨0,ok,.inl rfl⟩
  | some head =>
    dsimp only
    step with items_low (stored head (List.mem_of_getElem? first)) as ⟨xs,v,read,eq⟩
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    step with slots_runs xs.val ⟨xs,0⟩ (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (by simpa using rest_start xs)
      (by simp) (by simp) (by have := xs.property; simp) rfl as ⟨v',w',one,two,size⟩
    have fresh : Polled g (ballots a) v.val.length v' w' i :=
      ⟨table,⟨[],by simp,by rw [empty]; rfl,by simp⟩,fun p h => (by cases one _ h),
        fun x h => (by rw [two x h]; simp),by rw [size,eq]; simp⟩
    refine WP.spec_mono (arms_runs body stored room (signature.equations.ballots_loop2 g id)
      (fun e i => signature.equations.ballots_loop2.eq_def g id e i) a.arms.val 0#usize ⟨v',w',i,none⟩ (by simp) fresh) ?_
    exact fun e ok => ⟨_,ok,.inr ⟨v,List.mem_of_getElem? read,rfl⟩⟩

private theorem words_runs : ∀ (xs : List graph.Name) (it : Iter graph.Name) (v : alloc.vec.Vec graph.Name),
    Rest it xs → v.val.length + xs.length ≤ Usize.max →
      signature.equations.Ballot.problem_loop0_loop0 it v ⦃ _v => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it v rest _
    rw [signature.equations.Ballot.problem_loop0_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl trivial
  | cons x xs ih =>
    intro it v rest room
    obtain ⟨j,next,tail⟩ := more rest
    simp only [List.length_cons] at room
    obtain ⟨w,push,grown⟩ := RustM2.push v x (by omega)
    rw [signature.equations.Ballot.problem_loop0_loop0.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair,push,bind_ok]
    exact ih j w tail (by rw [grown]; simp; omega)

/-- At most one conflict is noted for a family. -/
def Noted (y z : signature.System) : Prop :=
  z = {y with conflicts := z.conflicts} ∧ z.conflicts.val.length ≤ y.conflicts.val.length + 1

private theorem problem_runs (e : signature.equations.Ballot) (room : y.conflicts.val.length < Usize.max) :
    signature.equations.Ballot.problem e y ⦃ _o z => Noted y z ⦄ := by
  have loop : ∀ (xs : List (alloc.vec.Vec graph.Name)) (it : Cursor (alloc.vec.Vec graph.Name)), Rest it.iter xs →
      it.count.val + xs.length ≤ Usize.max → signature.equations.Ballot.problem_loop0 it y ⦃ _o z => Noted y z ⦄ := by
    intro xs
    induction xs with
    | nil =>
      intro it rest _
      rw [signature.equations.Ballot.problem_loop0.eq_def,last rest,bind_ok]
      exact returns rfl ⟨rfl,by omega⟩
    | cons x xs ih =>
      intro it rest count
      obtain ⟨j,next,tail,step'⟩ := advance rest count
      simp only [List.length_cons] at count
      rw [signature.equations.Ballot.problem_loop0.eq_def,next,bind_ok]
      simp only [uncurry_apply_pair]
      refine via (fun _ => True) (returns rfl trivial) fun b _ => ?_
      split
      · exact returns rfl ⟨rfl,by omega⟩
      · split
        · simp only [core.slice.Slice.iter,bind_ok]
          step with words_runs x.val ⟨alloc.vec.Vec.deref x,0⟩ (alloc.vec.Vec.new graph.Name)
            (by simpa using rest_start (alloc.vec.Vec.deref x)) (by have := x.property; simp) as ⟨w⟩
          obtain ⟨v,push,grown⟩ := RustM2.push y.conflicts w room
          simp only [push,bind_ok]
          exact returns rfl ⟨rfl,by rw [grown]; simp⟩
        · exact ih j tail (by omega)
  unfold signature.equations.Ballot.problem
  simp only [core.slice.Slice.iter,bind_ok,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  exact loop e.conflicts.val _ (by simpa using rest_start (alloc.vec.Vec.deref e.conflicts))
    (by have := e.conflicts.property; simp)

/-- A family adds at most one list, and its signature names a stored list. -/
structure Enlisted (g : graph.Graph) (L N : Nat) (x : signature.Signature) (h : graph.Graph) : Prop where
  adds : Adds g h
  shelf : Shelf h L N
  count : h.patterns.val.length ≤ g.patterns.val.length + 1
  known : ∀ z, x = .Known z → ∃ p, z = .External p ∧ p.val < h.patterns.val.length

private theorem Enlisted.none' (shelf : Shelf g L N) (x : signature.InvalidFamily) : Enlisted g L N (.Family x) g :=
  ⟨.refl g,shelf,by omega,fun z eq => by cases eq⟩

private theorem longer {ps xs : List graph.Pattern} (e : Patterns.Expansion g ps xs) : ps.length ≤ xs.length := by
  induction e with
  | empty => simp
  | node _ _ _ _ ih => simp only [List.length_cons,List.length_append]; omega

private theorem flat : ∀ ps : List graph.Pattern, (∀ p ∈ ps, Patterns.child p = none) → Patterns.Expansion g ps ps
  | [], _ => .empty
  | p::ps, leaf => by
    have := flat ps fun q h => leaf q (by simp [h])
    have one : Patterns.Contents g (Patterns.child p) [] := by rw [leaf p (by simp)]; constructor
    exact .node (below := []) one .empty this

/-- The names of a new list. -/
private def Won (ns : List Nat) (p : graph.Pattern) : Prop := Patterns.child p = none ∧
  (∀ x, spelled p = some x → x.val ∈ ns ∧ x.val + 1 < Usize.max) ∧ p.written = none

private theorem laid_enlists (shelf : Shelf g L N) {ns : List Nat} (size : ns.length ≤ N)
    (words : ∀ x ∈ ns, x < g.names.words.val.length) (listed : ∀ v ∈ g.patterns.val, Listed ns v.val)
    {out : alloc.vec.Vec graph.Pattern} (won : ∀ p ∈ out.val, Won ns p) (few : out.val.length ≤ L)
    {id : graph.Patterns} (laid : Laid g out id h) : Enlisted g L N (.Known (.External id)) h := by
  obtain ⟨w,grown,twins⟩ := laid.added
  have adds : Adds g h := ⟨laid.program,by rw [grown]; exact List.prefix_append _ _⟩
  have same : w.val.length = out.val.length := twins.length_eq.symm
  have new : ∀ q ∈ w.val, Patterns.child q = none := by
    intro q mem
    obtain ⟨i,low,eq⟩ := List.getElem_of_mem mem
    have twin := twins.get (i := i) (by omega) low
    have one := won _ (List.getElem_mem (show i < out.val.length by omega))
    simp only [List.get_eq_getElem] at twin
    rw [eq] at twin
    rw [←twin.1]
    exact one.1
  have spells : Listed ns w.val := Listed.twin
    (fun p mem => ⟨(won p mem).2.1,by rw [(won p mem).2.2]; trivial⟩) twins
  refine ⟨adds,⟨fun v mem => ?_,ns,size,fun x mem => ?_,fun v mem => ?_⟩,by rw [grown]; simp,fun z eq => ?_⟩
  · rw [grown,List.mem_append,List.mem_singleton] at mem
    rcases mem with old | rfl
    · obtain ⟨xs,walk,less⟩ := shelf.finite v old
      exact ⟨xs,adds.expansion walk,less⟩
    · exact ⟨_,flat _ new,by omega⟩
  · have := words x mem
    rw [laid.program]
    exact this
  · rw [grown,List.mem_append,List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact listed v old
    · exact spells
  · cases eq
    exact ⟨id,rfl,by rw [laid.place,grown]; simp⟩

private theorem result_loop_runs (shelf : Shelf g L N) {ns : List Nat} (size : ns.length ≤ N)
    (words : ∀ x ∈ ns, x < g.names.words.val.length) (listed : ∀ v ∈ g.patterns.val, Listed ns v.val)
    (room : g.patterns.val.length < Usize.max) : ∀ (xs : List (Option graph.Pattern)) (it : Cursor (Option graph.Pattern))
      (t : scope.Index Usize) (out : alloc.vec.Vec graph.Pattern), Rest it.iter xs → it.count.val + xs.length ≤ Usize.max →
      (∀ p, some p ∈ xs → Voter g p) → Aligned t → t.entries.val.length ≤ it.count.val → (∀ p ∈ out.val, Won ns p) →
      out.val.length ≤ it.count.val → it.count.val + xs.length ≤ L →
      signature.equations.Ballot.result_loop it g t out ⦃ x h => Enlisted g L N x h ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it t out rest _ _ _ _ won few most
    rw [signature.equations.Ballot.result_loop.eq_def,last rest,bind_ok]
    simp only [uncurry_apply_pair]
    step with signature_runs g out room as ⟨id,h,laid⟩
    simp only [List.length_nil] at most
    exact laid_enlists shelf size words listed won (by omega) laid
  | cons x xs ih =>
    intro it t out rest count votes table seen won few most
    obtain ⟨j,next,tail,step'⟩ := advance rest count
    simp only [List.length_cons] at count most
    have onward : ∀ (t : scope.Index Usize) (out : alloc.vec.Vec graph.Pattern), Aligned t →
        t.entries.val.length ≤ it.count.val + 1 → (∀ p ∈ out.val, Won ns p) → out.val.length ≤ it.count.val + 1 →
        signature.equations.Ballot.result_loop j g t out ⦃ x h => Enlisted g L N x h ⦄ :=
      fun t out a b c d => ih j t out tail (by omega) (fun p h => votes p (by simp [h])) a (by omega) c (by omega) (by omega)
    rw [signature.equations.Ballot.result_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    cases x with
    | none => exact onward t out table (by omega) won (by omega)
    | some p =>
      obtain ⟨v,stored,item⟩ := votes p (by simp)
      have names := (listed v stored p item).1
      dsimp only
      cases kind : p.kind with
      | Bind b =>
        dsimp only
        step with looked table b.name 0#usize as ⟨o⟩
        cases o with
        | some j => exact returns rfl (.none' shelf _)
        | none =>
          dsimp only
          step with noted table b.name 0#usize it.count (by omega) as ⟨new,t',table',size'⟩
          obtain ⟨out',push,grown⟩ := RustM2.push out (⟨.Bind {b with record := .New, marker := none},none,none⟩ : graph.Pattern)
            (by omega)
          rw [push,bind_ok]
          refine onward t' out' table' (by omega) (fun q mem => ?_) (by rw [grown]; simp; omega)
          rw [grown,List.mem_append,List.mem_singleton] at mem
          rcases mem with old | rfl
          · exact won q old
          · refine ⟨rfl,fun x eq => names x ?_,rfl⟩
            simpa [spelled,kind] using eq
      | _ => exact onward t out table (by omega) won (by omega)

/-- **The signature of a clause family.** -/
theorem family_runs (shelf : Shelf g L N) {a : graph.Algorithm} {id : graph.Instance}
    (body : graph.Graph.body g id = .ok a) (stored : ∀ z ∈ a.arms.val, z.patterns.val < g.patterns.val.length)
    (votes : voters g a < Usize.max) (room : g.patterns.val.length < Usize.max)
    (space : y.conflicts.val.length < Usize.max) :
    signature.equations.family g y id ⦃ x h z => Enlisted g L N x h ∧ Noted y z ⦄ := by
  unfold signature.equations.family
  step with ballots_runs body stored votes as ⟨e,k,polled,size⟩
  have few : e.votes.val.length ≤ L := by
    rw [polled.size]
    rcases size with zero | ⟨v,mem,eq⟩
    · omega
    · obtain ⟨xs,walk,less⟩ := shelf.finite v mem
      have := longer walk
      omega
  unfold signature.equations.Ballot.result
  cases e.invalid with
  | some x => exact returns rfl ⟨.none' shelf x,rfl,by omega⟩
  | none =>
    dsimp only
    step with problem_runs e space as ⟨o,z,note⟩
    cases o with
    | some x => exact returns rfl ⟨.none' shelf x,note⟩
    | none =>
      obtain ⟨ns,count,words,listed⟩ := shelf.names
      obtain ⟨t,start,table,empty,_⟩ := Ownership.empty Usize
      dsimp only
      rw [start,bind_ok]
      simp only [core.slice.Slice.iter,bind_ok,core.iter.traits.iterator.Iterator.enumerate.trait_default,
        core.iter.traits.iterator.Iterator.enumerate.default]
      step with result_loop_runs shelf count words listed room e.votes.val ⟨⟨alloc.vec.Vec.deref e.votes,0⟩,0#usize⟩ t
        (alloc.vec.Vec.new graph.Pattern) (by simpa using rest_start (alloc.vec.Vec.deref e.votes))
        (by have := e.votes.property; simp) polled.votes table (by rw [empty]; simp) (by simp) (by simp)
        (by simpa using few) as ⟨x,h,out⟩
      exact ⟨out,note⟩

end RustM4.Configured.SourceSelecting
