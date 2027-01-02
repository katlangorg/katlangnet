import Proofs.M4.SourceReplayingRound

/-! The rounds of a recursive group. Each round pays for its members, so the rounds end. After a
clean end the tables know every callee of the group. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing
open SourceScheduledRewriting (Titled)

variable {o g h a b : graph.Graph} {L M N H P E n c d B z e : Nat} {ns : List Nat} {S V W : catalog.Key → Prop} {l : graph.Patterns}
  {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map} {R : graph.Node → Prop} {cs : alloc.vec.Vec Bool}
  {p q : signature.replay.Replay} {y : signature.System} {m u : budget.Meter} {k : signature.Key}

theorem clean_iff (o : Option budget.Stop) : core.option.Option.is_none o = true ↔ o = none := by
  cases o <;> simp

theorem step_runs (world : World o s f t R) (titled : Titled t o) (fit : Fit o y) (scale : Scale o y L M N H P E B)
    (stand : Standing o y cs M N H P E B ns p g m z e) (ks : Slice signature.Key)
    (low : ∀ k ∈ ks.val, k.val < y.equations.val.length) :
    katlang_kernel.signature.replay.Replay.step p g s t y ks m ⦃ out q h u =>
      Standing o y cs M N H P E B ns q h u z e ∧ Went t y cs p g m q h u ∧ (∀ a ∈ out.val, Shelved h a) ∧
      (u.failure = none → (∀ a ∈ out.val, Joint h N H a.patterns) ∧ out.val.length = ks.val.length ∧
        (∀ k ∈ ks.val, Ready t h y cs (Has q.lists.views) k) ∧
        (ks.val ≠ [] → u.max_work.val - u.work.val < m.max_work.val - m.work.val)) ⦄ := by
  unfold katlang_kernel.signature.replay.Replay.step
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  refine WP.spec_mono (step_loop world titled fit scale ks.val _ p g m _ (rest_start ks) low stand (by simp)
    (by simp) (by simp)) ?_
  rintro ⟨out,q,h,u⟩ ⟨stand',went,good,_,known⟩
  exact ⟨stand',went,good,fun clear => by simpa using known clear⟩

/-- The answer of the body `k` has the property `J`. -/
def Shows (p : signature.replay.Replay) (J : signature.Answer → Prop) (k : signature.Key) : Prop :=
  ∀ a, p.cells.val[k.val]? = some a → J a

/-- The answer `x` of the body `k` takes the place of another one. -/
structure Put (p : signature.replay.Replay) (k : signature.Key) (x : signature.Answer) (q : signature.replay.Replay) : Prop where
  frame : q = {p with cells := q.cells}
  count : q.cells.val.length = p.cells.val.length
  all : ∀ z ∈ q.cells.val, z ∈ p.cells.val ∨ z = x
  shows : ∀ J : signature.Answer → Prop, J x → Shows q J k ∧ ∀ i, Shows p J i → Shows q J i

theorem set_runs (p : signature.replay.Replay) (k : signature.Key) (x : signature.Answer) :
    signature.replay.Replay.set p k x ⦃ q => Put p k x q ⦄ := by
  unfold signature.replay.Replay.set
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held]
  cases read : p.cells.val[k.val]? with
  | none =>
    refine returns rfl ?_
    simp only [RustM3.Slots.untouched]
    exact ⟨rfl,rfl,fun z hit => .inl hit,fun J _ => ⟨fun a hit => by (rw [read] at hit; cases hit),fun _ e => e⟩⟩
  | some _ =>
    have low := (List.getElem?_eq_some_iff.mp read).1
    have at' : ∀ i : Nat, (RustM3.write p.cells k x).val[i]? = if k.val = i then some x else p.cells.val[i]? := by
      intro i
      rw [RustM3.write_val,List.getElem?_set]
      by_cases eq : k.val = i
      · rw [ite_eq_left eq,ite_eq_left eq,ite_eq_left low]
      · rw [ite_eq_right eq,ite_eq_right eq]
    refine returns rfl ⟨rfl,edited_size _ _ _,written_all (fun z hit => .inl hit) (.inr rfl),fun J good => ⟨fun a hit => ?_,fun i old a hit => ?_⟩⟩
    · have := (at' k.val).symm.trans hit
      rw [ite_eq_left rfl] at this
      cases this
      exact good
    · have := (at' i.val).symm.trans hit
      by_cases eq : k.val = i.val
      · rw [ite_eq_left eq] at this
        cases this
        exact good
      · rw [ite_eq_right eq] at this
        exact old a this

/-- An answer with stored lists replaces another one. -/
theorem put_runs (e : Celled g y p) (k : signature.Key) {x : signature.Answer} (good : Shelved g x) :
    signature.replay.Replay.set p k x ⦃ q => Celled g y q ∧ Put p k x q ⦄ := by
  refine WP.spec_mono (set_runs p k x) ?_
  intro q put
  exact ⟨⟨put.count.trans e.count,fun z hit => (put.all z hit).elim (e.stored z) fun eq => eq ▸ good⟩,put⟩

theorem Standing.stored (stand : Standing o y cs M N H P E B ns p g m z e) (e' : Celled g y q)
    (frame : q = {p with cells := q.cells}) (neat : m.failure = none → ∀ a ∈ q.cells.val, Brief g B a.patterns) :
    Standing o y cs M N H P E B ns q g m z e :=
  ⟨stand.adds,stand.home,e',by rw [frame]; exact stand.classes,stand.lists,stand.clean,by rw [frame]; exact stand.tables,
    stand.limit,neat⟩

theorem Went.stored (frame : q = {p with cells := q.cells}) : Went t y cs p g m q g m :=
  ⟨.refl g,.refl m,by rw [frame],by rw [frame],fun _ h => by rw [frame]; exact h⟩

private theorem store_loop (shelf : Shelf g M N) (small : M < Usize.max) {next : Slice signature.Answer}
    (good : ∀ a ∈ next.val, Shelved g a) :
    ∀ (ks : List signature.Key) (it : Cursor signature.Key) (p : signature.replay.Replay) (b : Bool), Rest it.iter ks →
      it.count.val + ks.length ≤ Usize.max → (∀ k ∈ ks, k.val < y.equations.val.length) → Celled g y p →
      signature.replay.Replay.store_loop it p g next b ⦃ c q => Celled g y q ∧ q = {p with cells := q.cells} ∧
        (ks = [] → c = b) ∧ ∀ J : signature.Answer → Prop, (∀ a ∈ next.val, J a) → (∀ i, Shows p J i → Shows q J i) ∧
          (it.count.val + ks.length ≤ next.val.length → ∀ k ∈ ks, Shows q J k) ∧
          ((∀ a ∈ p.cells.val, J a) → ∀ a ∈ q.cells.val, J a) ⦄ := by
  intro ks
  induction ks with
  | nil =>
    intro it p b rest _ _ cells
    rw [signature.replay.Replay.store_loop.eq_def,last rest,bind_ok]
    simp only [uncurry_apply_pair]
    exact returns rfl ⟨cells,rfl,fun _ => rfl,fun _ _ => ⟨fun _ e => e,by simp,fun e => e⟩⟩
  | cons k ks ih =>
    intro it p b rest room low cells
    have here := low k List.mem_cons_self
    have below : ∀ k ∈ ks, k.val < y.equations.val.length := fun k mem => low k (List.mem_cons_of_mem _ mem)
    obtain ⟨j,turn,rest',count⟩ := advance rest room
    simp only [List.length_cons] at room
    rw [signature.replay.Replay.store_loop.eq_def,turn,bind_ok]
    simp only [uncurry_apply_pair,RustM4.fetch,bind_ok]
    cases read : next.val[it.count.val]? with
    | none =>
      refine WP.spec_mono (ih j p b rest' (by omega) below cells) ?_
      rintro ⟨c,q⟩ ⟨one,two,_,three⟩
      refine ⟨one,two,fun no => (nomatch no),fun J each => ⟨(three J each).1,fun long => ?_,(three J each).2.2⟩⟩
      have := List.getElem?_eq_none_iff.mp read
      simp only [List.length_cons] at long
      omega
    | some x =>
      have fine := good x (List.mem_of_getElem? read)
      dsimp only
      step with cell_runs cells here as ⟨w,_,stored⟩
      step with comparing g M N w x shelf small stored.2 fine.2 as ⟨same⟩
      refine WP.spec_bind (show _ ⦃ _b => True ⦄ by split <;> exact returns rfl trivial) ?_
      intro b1 _
      step with put_runs cells k fine as ⟨p1,cells1,put⟩
      refine WP.spec_mono (ih j p1 b1 rest' (by omega) below cells1) ?_
      rintro ⟨c,q⟩ ⟨one,two,_,three⟩
      refine ⟨one,by rw [two,put.frame],fun no => (nomatch no),fun J each => ?_⟩
      obtain ⟨here',old⟩ := put.shows J (each x (List.mem_of_getElem? read))
      obtain ⟨keep,all,both⟩ := three J each
      refine ⟨fun i e => keep i (old i e),fun long i mem => ?_,fun old => both fun z hit =>
        (put.all z hit).elim (old z) fun eq => eq ▸ each x (List.mem_of_getElem? read)⟩
      simp only [List.length_cons] at long
      rcases List.mem_cons.mp mem with rfl | mem
      · exact keep _ here'
      · exact all (by omega) i mem

theorem store_runs (stand : Standing o y cs M N H P E B ns p g m z e) (small : M < Usize.max) (ks : Slice signature.Key)
    (low : ∀ k ∈ ks.val, k.val < y.equations.val.length) {next : Slice signature.Answer}
    (good : ∀ a ∈ next.val, Shelved g a) (brief : m.failure = none → ∀ a ∈ next.val, Brief g B a.patterns) :
    signature.replay.Replay.store p g ks next ⦃ c q => Standing o y cs M N H P E B ns q g m z e ∧
      Went t y cs p g m q g m ∧ q.lists = p.lists ∧ (ks.val = [] → c = true) ∧ ∀ J : signature.Answer → Prop,
        (∀ a ∈ next.val, J a) → next.val.length = ks.val.length → ∀ k ∈ ks.val, Shows q J k ⦄ := by
  unfold signature.replay.Replay.store
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  refine WP.spec_mono (store_loop stand.home.shelf small good ks.val _ p true (rest_start ks) (by simp) low
    stand.cells) ?_
  rintro ⟨c,q⟩ ⟨cells,frame,none',all⟩
  exact ⟨stand.stored cells frame fun clear => (all (fun a => Brief g B a.patterns) (brief clear)).2.2 (stand.neat clear),
    .stored frame,by rw [frame],none',fun J each long => (all J each).2.1 (by
    show (0#usize).val + _ ≤ _
    have zero : (0#usize).val = 0 := rfl
    omega)⟩

/-- The rounds end, clean or at a limit. -/
private theorem settle_loop (world : World o s f t R) (titled : Titled t o) (fit : Fit o y) (scale : Scale o y L M N H P E B)
    (ks : Slice signature.Key) (low : ∀ k ∈ ks.val, k.val < y.equations.val.length) :
    ∀ (w : Nat) (p : signature.replay.Replay) (g : graph.Graph) (m : budget.Meter),
      m.max_work.val - m.work.val = w → Standing o y cs M N H P E B ns p g m z e →
      katlang_kernel.signature.replay.Replay.settle_loop p g s t y ks m false ⦃ q h u =>
        Standing o y cs M N H P E B ns q h u z e ∧ Went t y cs p g m q h u ∧
        (u.failure = none → ∀ k ∈ ks.val, Ready t h y cs (Has q.lists.views) k ∧
          Shows q (fun a => Joint h N H a.patterns) k) ⦄ := by
  have far := scale.walk
  have wide := scale.wide
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  intro p g m size stand
  rw [katlang_kernel.signature.replay.Replay.settle_loop.eq_def]
  simp only [Bool.false_eq_true,ite_false]
  by_cases clear : m.failure = none
  case neg =>
    rw [ite_eq_right fun yes => clear ((clean_iff _).mp yes)]
    exact returns rfl ⟨stand,.refl ..,fun yes => absurd yes clear⟩
  case pos =>
    rw [ite_eq_left ((clean_iff _).mpr clear)]
    refine WP.spec_bind (step_runs world titled fit scale stand ks low) ?_
    rintro ⟨next,p1,g1,m1⟩ ⟨stand1,went1,good,known⟩
    simp only [uncurry_apply_pair] at stand1 went1 good known ⊢
    by_cases clear1 : m1.failure = none
    case neg =>
      have no := fun yes => clear1 ((clean_iff _).mp yes)
      rw [ite_eq_right no,katlang_kernel.signature.replay.Replay.settle_loop.eq_def]
      simp only [Bool.false_eq_true,ite_false]
      rw [ite_eq_right no]
      exact returns rfl ⟨stand1,went1,fun yes => absurd yes clear1⟩
    case pos =>
      obtain ⟨joints,total,ready,less⟩ := known clear1
      rw [ite_eq_left ((clean_iff _).mpr clear1)]
      have d : (alloc.vec.Vec.deref next).val = next.val := Slice.from_val _ _
      have cap := stand1.clean clear1
      have brief := scale.brief
      refine WP.spec_bind (store_runs (t := t) stand1 (by omega) ks low (by rw [d]; exact good)
        (fun _ => by rw [d]; exact fun a hit => (joints a hit).brief (by omega))) ?_
      rintro ⟨c,p2⟩ ⟨stand2,went2,lists,none',shown⟩
      simp only [uncurry_apply_pair] at stand2 went2 lists none' shown ⊢
      cases c
      · have some' : ks.val ≠ [] := fun eq => nomatch none' eq
        refine WP.spec_mono (ih _ (by have := less some'; omega) p2 g1 m1 rfl stand2) ?_
        rintro ⟨q,h,u⟩ ⟨stand3,went3,known3⟩
        exact ⟨stand3,(went1.trans went2).trans went3,known3⟩
      · rw [katlang_kernel.signature.replay.Replay.settle_loop.eq_def]
        simp only [ite_true]
        exact returns rfl ⟨stand2,went1.trans went2,fun _ k hit => ⟨by rw [lists]; exact ready k hit,
          shown _ (by rw [d]; exact joints) (by rw [d]; exact total) k hit⟩⟩

theorem settle_runs (world : World o s f t R) (titled : Titled t o) (fit : Fit o y) (scale : Scale o y L M N H P E B)
    (stand : Standing o y cs M N H P E B ns p g m z e) (ks : Slice signature.Key)
    (low : ∀ k ∈ ks.val, k.val < y.equations.val.length) :
    katlang_kernel.signature.replay.Replay.settle p g s t y ks m ⦃ q h u =>
      Standing o y cs M N H P E B ns q h u z e ∧ Went t y cs p g m q h u ∧
      (u.failure = none → ∀ k ∈ ks.val, Ready t h y cs (Has q.lists.views) k ∧
        Shows q (fun a => Joint h N H a.patterns) k) ⦄ :=
  settle_loop world titled fit scale ks low _ p g m rfl stand

end RustM4.Configured.SourceReplaying
