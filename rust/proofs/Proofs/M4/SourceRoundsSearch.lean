import Proofs.M4.SourceRoundsClassify
import Proofs.M4.AdvanceSearch

/-! The search over the classes of a domain. A trial has one place for each
link. The open places of a trial and the trials below it are never more than
the links, so the stack stays small. Every trial spends work, which ends all
three loops. -/

namespace RustM4.Configured.SourceRounds

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {R : graph.Node → Prop} {y : signature.System} {M N P : Nat} {r : signature.rounds.Reading}
  {m : budget.Meter} {d : signature.components.Domain} {k : Key} {ks : Slice Key}

/-- The waiting trials fit `n` links, and the stack has a place for each. -/
private def Waits (n : Nat) (x : signature.search.Frontier) : Prop :=
  ∃ xs, RustM4.Stack x.stack xs ∧ Support.shape n xs

private theorem assign_loop_runs (a : signature.search.Assignment) : ∀ (xs : List Key) (it : Cursor Key)
    (r : signature.rounds.Reading), Rest it.iter xs → it.count.val + xs.length ≤ Usize.max → Cells g y r →
    signature.search.Assignment.install_loop it a r ⦃ q => Cells g y q ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it r rest count c
    rw [signature.search.Assignment.install_loop.eq_def,last rest,bind_ok]
    exact returns rfl c
  | cons k xs ih =>
    intro it r rest count c
    obtain ⟨it',next,rest',step⟩ := advance rest count
    simp only [List.length_cons] at count
    rw [signature.search.Assignment.install_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair,fetch,deref_val,bind_ok]
    cases a.values.val[it.count.val]? with
    | none => exact ih it' r rest' (by omega) c
    | some o =>
      dsimp only
      step with reading_fix_runs c k o as ⟨q,c1⟩
      exact ih it' q rest' (by omega) c1

/-- A trial sets the classes of the links. -/
private theorem assign_runs (c : Cells g y r) (a : signature.search.Assignment) (ks : Slice Key) :
    signature.search.Assignment.install a ks r ⦃ q => Cells g y q ⦄ := by
  unfold signature.search.Assignment.install
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  exact assign_loop_runs a ks.val ⟨⟨ks,0⟩,0#usize⟩ r (rest_start ks) (by simp) c

/-- A frontier starts with one trial. -/
private theorem begin_runs (a : signature.search.Assignment) (before : Option signature.search.Assignment) :
    signature.search.Frontier.new a before ⦃ x => Waits a.values.val.length x ⦄ := by
  obtain ⟨x,run,blank⟩ := RustM4.Stack.fresh signature.search.Assignment
  obtain ⟨z,push,stack⟩ := blank.push a (by have := RustM2.room; simp only [List.length_nil]; omega)
  exact returns (x := {before,stack := z}) (by unfold signature.search.Frontier.new; simp [run,push])
    ⟨[a],stack,Support.start_shape rfl⟩

/-- A decision replaces a trial by at most two trials with fewer open places. -/
private theorem decide_runs {x : signature.search.Frontier} {a : signature.search.Assignment}
    {xs : List signature.search.Assignment} (stack : RustM4.Stack x.stack xs)
    (form : Support.shape ks.val.length (a::xs)) (low : ∀ k ∈ ks.val, k.val < r.cells.val.length)
    (small : ks.val.length + 2 ≤ Usize.max) :
    signature.search.Frontier.decide x ks r a ⦃ o z => Waits ks.val.length z ∧
      ∀ b, o = some b → b.values.val.length = ks.val.length ⦄ := by
  by_cases live : ∀ b, x.before = some b → signature.search.Assignment.refuted a ks r b = .ok false
  · obtain ⟨o,z,work,run,_,stack',_,two,same,_,less,_⟩ := Support.frontier stack form.1.symm low
      (by have := form.2.1; omega) live
    refine returns run ⟨⟨_,stack',Support.preserves_shape form two
      (fun b h => same b (List.mem_append_right _ h)) less⟩,?_⟩
    intro b eq
    exact (same b (by simp [eq])).trans form.1
  · push Not at live
    obtain ⟨b,before,dead⟩ := live
    rw [Support.disproved_test low] at dead
    have bad : Support.disproved a b r 0 ks.val = true := by
      by_contra no
      exact dead (by rw [Bool.not_eq_true _ |>.mp no])
    exact returns (x := (none,x))
      (by simp [signature.search.Frontier.decide,before,Support.disproved_test low,bad])
      ⟨⟨xs,stack,form.2.2⟩,by simp⟩

private theorem trial_loop_runs (compose : Composing) (compare : Comparing) (dom : Domained y d)
    (low : ∀ k ∈ d.links.val, k.val < y.equations.val.length) (small : d.links.val.length + 2 ≤ Usize.max)
    (width : Usize) : ∀ (n : Nat) (g : graph.Graph) (m : budget.Meter) (r : signature.rounds.Reading)
      (x : signature.search.Frontier), spare m = n → Live g s f t R y M N P m r →
      Waits d.links.val.length x →
      signature.search.Domain.step_loop x d.positions d.keys d.links g s y r m width ⦃ o h q u z =>
        Solved M N P y g m h q u ∧ Waits d.links.val.length z ∧ ∀ a, o = some a →
          a.values.val.length = d.links.val.length ∧ spare u < spare m ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro g m r x size ok ⟨xs,stack,form⟩
    rw [signature.search.Domain.step_loop.eq_def]
    cases xs with
    | nil =>
      have run : signature.search.Frontier.pop x = .ok (none,x) := by
        simp [signature.search.Frontier.pop,stack.nil]
      rw [run,bind_ok]
      exact returns rfl ⟨ok.stays (.refl m) ok.cells,⟨[],stack,form⟩,by simp⟩
    | cons a xs =>
      obtain ⟨x1,run,_,stack1⟩ := Support.pop stack
      have rest : Waits d.links.val.length x1 := ⟨xs,stack1,form.2.2⟩
      rw [run,bind_ok]
      simp only [uncurry_apply_pair,lift,bind_ok]
      step with charge_runs m (n := core.num.Usize.saturating_add width 1#usize)
        (by rw [SourceReachedSettlement.Agreed.one_more]; have := RustM2.room; omega) as ⟨b,m1,later,paid⟩
      split
      · rename_i yes
        obtain ⟨_,less⟩ := paid yes
        step with assign_runs ok.cells a (alloc.vec.Vec.deref d.links) as ⟨r1,c1⟩
        have start := ok.stays later c1
        step with classify_runs compose compare (ok.next start) dom as ⟨r2,g2,m2,solved⟩
        have next := start.trans solved
        have less2 := lt_of_le_of_lt (spare_le solved.later) less
        cases m2.failure with
        | some e => exact returns rfl ⟨next,rest,by simp⟩
        | none =>
          simp only [Option.isSome_none,Bool.false_eq_true,ite_false]
          step with decide_runs (ks := alloc.vec.Vec.deref d.links) (r := r2) stack1 (by simpa using form)
            (by rw [solved.cells.cells]; simpa using low) (by simpa using small) as ⟨o,x2,waits,full⟩
          simp only [deref_val] at waits full
          cases o with
          | none =>
            refine WP.spec_mono (ih (spare m2) (size ▸ less2) g2 m2 r2 x2 rfl (ok.next next) waits) ?_
            rintro ⟨o,h,q,u,z⟩ ⟨solved',waits',done⟩
            exact ⟨next.trans solved',waits',fun a eq => ⟨(done a eq).1,(done a eq).2.trans less2⟩⟩
          | some b => exact returns rfl ⟨next,waits,fun a eq => ⟨full a eq,less2⟩⟩
      · exact returns rfl ⟨ok.stays later ok.cells,rest,by simp⟩

/-- The next complete trial has spent work. -/
private theorem trial_runs (compose : Composing) (compare : Comparing) (ok : Live g s f t R y M N P m r)
    (dom : Domained y d) (low : ∀ k ∈ d.links.val, k.val < y.equations.val.length)
    (small : d.links.val.length + 2 ≤ Usize.max) {x : signature.search.Frontier}
    (waits : Waits d.links.val.length x) :
    signature.search.Domain.step d g s y r m x ⦃ o h q u z =>
      Solved M N P y g m h q u ∧ Waits d.links.val.length z ∧ ∀ a, o = some a →
        a.values.val.length = d.links.val.length ∧ spare u < spare m ⦄ := by
  unfold signature.search.Domain.step
  simp only [lift,bind_ok]
  exact trial_loop_runs compose compare dom low small _ _ g m r x rfl ok waits

private theorem counter_loop_runs (c : Cells g y r) (a b : signature.search.Assignment) :
    ∀ (xs : List Key) (it : Cursor Key) (gone : Bool), Rest it.iter xs →
      it.count.val + xs.length ≤ Usize.max → (∀ k ∈ xs, k.val < y.equations.val.length) →
      signature.search.Assignment.counterfactual_loop it a r b gone ⦃ _ => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it gone rest count low
    rw [signature.search.Assignment.counterfactual_loop.eq_def,last rest,bind_ok]
    dsimp only
    split <;> exact returns rfl trivial
  | cons k xs ih =>
    intro it gone rest count low
    obtain ⟨it',next,rest',step⟩ := advance rest count
    simp only [List.length_cons] at count
    have onward := fun gone => ih it' gone rest' (by omega) fun k h => low k (by simp [h])
    rw [signature.search.Assignment.counterfactual_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair,Support.lost_at,bind_ok]
    split
    · step with reading_get_runs c (low k (by simp)) as ⟨o,_⟩
      cases o with
      | none => exact returns rfl trivial
      | some x => exact onward true
    · exact onward gone

/-- What a smaller trial says about a class. -/
private theorem counter_runs (c : Cells g y r) (all : ∀ k ∈ ks.val, k.val < y.equations.val.length)
    (a b : signature.search.Assignment) :
    signature.search.Assignment.counterfactual a ks r b ⦃ _ => True ⦄ := by
  unfold signature.search.Assignment.counterfactual
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  exact counter_loop_runs c a b ks.val ⟨⟨ks,0⟩,0#usize⟩ false (rest_start ks) (by simp) all

private theorem support_loop_runs (compose : Composing) (compare : Comparing) (dom : Domained y d)
    (low : ∀ k ∈ d.links.val, k.val < y.equations.val.length) (small : d.links.val.length + 2 ≤ Usize.max)
    (a : signature.search.Assignment) : ∀ (n : Nat) (g : graph.Graph) (m : budget.Meter)
      (r : signature.rounds.Reading) (x : signature.search.Frontier) (v : signature.search.Ground),
      spare m = n → Live g s f t R y M N P m r → Waits d.links.val.length x →
      signature.search.Domain.support_loop x d g s y r m a v ⦃ _ h q u => Solved M N P y g m h q u ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g m r x v size ok waits
    rw [signature.search.Domain.support_loop.eq_def]
    step with trial_runs compose compare ok dom low small waits as ⟨o,g1,r1,m1,x1,solved,waits1,found⟩
    cases o with
    | none => exact returns rfl solved
    | some b =>
      have onward : ∀ v, signature.search.Domain.support_loop x1 d g1 s y r1 m1 a v
          ⦃ _ h q u => Solved M N P y g m h q u ⦄ := fun v =>
        WP.spec_mono (ih (spare m1) (size ▸ (found b rfl).2) g1 m1 r1 x1 v rfl (ok.next solved) waits1)
          fun _ h => solved.trans h
      dsimp only
      step with counter_runs (ks := alloc.vec.Vec.deref d.links) solved.cells (by simpa using low) b a as ⟨e⟩
      cases e with
      | Grounded => exact onward v
      | Undetermined => exact onward _
      | Unsupported => exact returns rfl solved

/-- The search below a complete trial comes to an end. -/
private theorem support_runs (compose : Composing) (compare : Comparing) (ok : Live g s f t R y M N P m r)
    (dom : Domained y d) (low : ∀ k ∈ d.links.val, k.val < y.equations.val.length)
    (small : d.links.val.length + 2 ≤ Usize.max) {a : signature.search.Assignment}
    (full : a.values.val.length = d.links.val.length) :
    signature.search.Domain.support d g s y r m a ⦃ _ h q u => Solved M N P y g m h q u ⦄ := by
  obtain ⟨b,reduce,size,_⟩ := Support.reduced a
  unfold signature.search.Domain.support
  simp only [reduce,Support.copied,bind_ok]
  step with begin_runs b (some a) as ⟨x,waits⟩
  rw [size,full] at waits
  exact support_loop_runs compose compare dom low small a _ g m r x _ rfl ok waits

private theorem calculated_loop_runs (c : Cells g y r) : ∀ (xs : List Key) (it : Iter Key), Rest it xs →
    (∀ k ∈ xs, k.val < y.equations.val.length) →
    signature.search.Domain.all_calculated_loop it r ⦃ _ => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it rest low
    rw [signature.search.Domain.all_calculated_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl trivial
  | cons k xs ih =>
    intro it rest low
    obtain ⟨it',next,rest'⟩ := more rest
    rw [signature.search.Domain.all_calculated_loop.eq_def,next,bind_ok]
    step with reading_get_runs c (low k (by simp)) as ⟨o,_⟩
    cases o with
    | none => exact returns rfl trivial
    | some a => exact ih it' rest' fun k h => low k (by simp [h])

/-- Whether every equation of a domain has an answer. -/
private theorem calculated_runs (c : Cells g y r) (dom : Domained y d) :
    signature.search.Domain.all_calculated d r ⦃ _ => True ⦄ := by
  unfold signature.search.Domain.all_calculated
  simp only [core.slice.Slice.iter,bind_ok]
  exact calculated_loop_runs c d.keys.val ⟨alloc.vec.Vec.deref d.keys,0⟩
    (by simpa using rest_start (alloc.vec.Vec.deref d.keys)) dom.low

/-- A rule keeps its old answers or takes the new ones. -/
private theorem rule_runs {z : signature.search.Rule} (old : Stocked g z.chosen.val) (e : signature.search.Ground)
    {v : alloc.vec.Vec (Option signature.Answer)} (new : Stocked g v.val) :
    signature.search.Rule.record z e v ⦃ z => Stocked g z.chosen.val ⦄ := by
  unfold signature.search.Rule.record
  cases e with
  | Grounded =>
    simp only [lift,bind_ok]
    exact returns rfl new
  | Undetermined => exact returns rfl old
  | Unsupported => exact returns rfl old

private theorem enumerate_loop_runs (compose : Composing) (compare : Comparing) (dom : Domained y d)
    (low : ∀ k ∈ d.links.val, k.val < y.equations.val.length) (small : d.links.val.length + 2 ≤ Usize.max) :
    ∀ (n : Nat) (g : graph.Graph) (m : budget.Meter) (r : signature.rounds.Reading)
      (x : signature.search.Frontier) (z : signature.search.Rule), spare m = n →
      Live g s f t R y M N P m r → Waits d.links.val.length x → Stocked g z.chosen.val →
      signature.search.Domain.enumerate_loop x d.positions d.keys d.links g s y r m z ⦃ h q u z =>
        Solved M N P y g m h q u ∧ Stocked h z.chosen.val ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g m r x z size ok waits old
    rw [signature.search.Domain.enumerate_loop.eq_def]
    step with trial_runs compose compare ok dom low small waits as ⟨o,g1,r1,m1,x1,solved,waits1,found⟩
    have old1 := old.adds solved.adds
    cases o with
    | none => exact returns rfl ⟨solved,old1⟩
    | some a =>
      obtain ⟨full,less⟩ := found a rfl
      dsimp only
      step with calculated_runs solved.cells dom as ⟨b⟩
      split
      · step with reading_snapshot_runs (ks := alloc.vec.Vec.deref d.keys) solved.cells
          (by simpa using dom.low) as ⟨v,_,new⟩
        step with support_runs compose compare (ok.next solved) dom low small full as ⟨e,g2,r2,m2,solved2⟩
        have next := solved.trans solved2
        step with rule_runs (old1.adds solved2.adds) e (Stocked.adds new solved2.adds) as ⟨z1,old2⟩
        split
        · exact returns rfl ⟨next,old2⟩
        · refine WP.spec_mono (ih (spare m2) (size ▸ lt_of_le_of_lt (spare_le solved2.later) less) g2 m2 r2 x1
            z1 rfl (ok.next next) waits1 old2) ?_
          rintro ⟨h,q,u,z⟩ ⟨solved',old'⟩
          exact ⟨next.trans solved',old'⟩
      · refine WP.spec_mono (ih (spare m1) (size ▸ less) g1 m1 r1 x1 {z with meaningless := true} rfl
          (ok.next solved) waits1 old1) ?_
        rintro ⟨h,q,u,z⟩ ⟨solved',old'⟩
        exact ⟨solved.trans solved',old'⟩

/-- The search for a grounded assignment comes to an end. -/
private theorem enumerate_runs (compose : Composing) (compare : Comparing) (ok : Live g s f t R y M N P m r)
    (dom : Domained y d) (low : ∀ k ∈ d.links.val, k.val < y.equations.val.length)
    (small : d.links.val.length + 2 ≤ Usize.max) {z : signature.search.Rule} (old : Stocked g z.chosen.val) :
    signature.search.Domain.enumerate d g s y r m z ⦃ h q u z =>
      Solved M N P y g m h q u ∧ Stocked h z.chosen.val ⦄ := by
  obtain ⟨a,start,blank,_⟩ := Support.initial (alloc.vec.Vec.deref d.links)
  have size : a.values.val.length = d.links.val.length := by rw [blank]; simp
  unfold signature.search.Domain.enumerate
  simp only [start,bind_ok]
  step with begin_runs a none as ⟨x,waits⟩
  rw [size] at waits
  exact enumerate_loop_runs compose compare dom low small _ g m r x z rfl ok waits old

/-- The solution of a domain returns, and its chosen answers are stored. -/
theorem solve_runs (compose : Composing) (compare : Comparing) (ok : Live g s f t R y M N P m r)
    (dom : Domained y d) (links : d.links.val.Sublist d.keys.val) :
    signature.search.Domain.solve d g s y r m ⦃ v h q u =>
      Solved M N P y g m h q u ∧ ∀ a, some a ∈ v.chosen.val → Shelved h a ⦄ := by
  have few := domain_few dom
  have less := links.length_le
  have keys := ok.room.keys
  have top := RustM2.room
  have blank : Stocked g (alloc.vec.Vec.new (Option signature.Answer)).val := by intro a mem; simp at mem
  unfold signature.search.Domain.solve signature.search.Rule.new
  rw [bind_ok]
  step with enumerate_runs compose compare ok dom (fun k h => dom.low k (links.subset h)) (by omega)
    (z := ⟨0#usize,false,false,false,alloc.vec.Vec.new _⟩) blank as ⟨h,q,u,z,solved,chosen⟩
  refine via (fun _ => True) ?_ ?_
  · unfold signature.search.Rule.failure
    repeat' first | split | exact returns rfl trivial
  · intro o _
    split <;> exact returns rfl ⟨solved,chosen⟩

end RustM4.Configured.SourceRounds
