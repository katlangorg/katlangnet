import Proofs.M4.SourceReachedSettlementSets

/-! How an agreement round follows a path. A head brings at most one body
that nobody paid for, or one for every level on the way up. Every further
body enters a set after its read was granted. -/

namespace RustM4.Configured.SourceReachedSettlement.Agreed

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open katlang_kernel.«structure».solve (Changes)

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {b d a n k : Nat}
  {x : «structure».agreement.Cover} {i : graph.Instance} {key : graph.Name} {c : Changes}

/-- The three sets of one level fit the program. -/
def Three (b : Nat) (v : «structure».agreement.Alternatives) : Prop :=
  Fits b v.direct ∧ Fits b v.ordinary ∧ Fits b v.opens

/-- Every set of a cover fits the program. -/
def Covers (b : Nat) (x : «structure».agreement.Cover) : Prop := ∀ v ∈ x.levels.val, Three b v

theorem place_runs (q : Ground g s d) (low : i.val < g.bodies.val.length) :
    scope.Scopes.place s i ⦃ _o => True ⦄ := by
  unfold scope.Scopes.place
  step with level_runs q low as ⟨l⟩
  split
  · step with sub_runs as ⟨u⟩
    step with sub_runs as ⟨v⟩
  · ends trivial

theorem seat_runs (q : Ground g s d) (cover : Covers b x) (low : i.val < g.bodies.val.length) :
    «structure».agreement.Cover.at x s i ⦃ o => ∀ v, o = some v → Three b v ⦄ := by
  unfold «structure».agreement.Cover.at
  step with place_runs q low as ⟨o⟩
  cases o with
  | none => ends (by simp)
  | some k =>
    simp only [fetch,deref_val]
    exact returns rfl fun v hit => cover v (List.mem_of_getElem? hit)

/-- A granted offer lists stored members and pays for all of them. -/
def Offer (g : graph.Graph) (a n k : Nat) (c : Changes)
    (o : Option (alloc.vec.Vec graph.Member)) (z : Changes) : Prop :=
  Owed g a n z k ∧ c.reads.val ≤ z.reads.val ∧ ∀ v, o = some v →
    (∀ m ∈ v.val, m.val < g.members.val.length) ∧ Owed g a n z (k + v.val.length) ∧
      c.reads.val < z.reads.val ∧ z.reads.val ≤ a

private theorem Offer.denied {z : Changes} (kept : Owed g a n z k)
    (grow : c.reads.val ≤ z.reads.val) : Offer g a n k c none z := ⟨kept,grow,by simp⟩

private theorem Offer.granted {z : Changes} {v : alloc.vec.Vec graph.Member}
    (kept : Owed g a n z k) (grow : c.reads.val ≤ z.reads.val)
    (ok : ∀ m ∈ v.val, m.val < g.members.val.length) (paid : Owed g a n z (k + v.val.length))
    (more : c.reads.val < z.reads.val) (top : z.reads.val ≤ a) :
    Offer g a n k c (some v) z := ⟨kept,grow,by rintro _ ⟨⟩; exact ⟨ok,paid,more,top⟩⟩

private theorem found_loop (q : Ground g s d) (h : Held g f) (inside : i.val < g.bodies.val.length)
    (low : key.val < g.names.words.val.length) (last : Usize) : ∀ r (j : Usize)
    (v : alloc.vec.Vec graph.Member), last.val ≤ j.val + r → v.val.length ≤ j.val →
    j.val ≤ last.val → (∀ m ∈ v.val, m.val < g.members.val.length) →
    «structure».opens.Facts.offered_loop f g s i key last v j ⦃ z =>
      (∀ m ∈ z.val, m.val < g.members.val.length) ∧ z.val.length ≤ last.val ⦄ := by
  intro r
  induction r with
  | zero =>
    intro j v done size fits ok
    rw [«structure».opens.Facts.offered_loop.eq_def,ite_eq_right (show ¬ j < last by scalar_tac)]
    exact returns rfl ⟨ok,by omega⟩
  | succ r ih =>
    intro j v left size fits ok
    rw [«structure».opens.Facts.offered_loop.eq_def]
    split
    case isFalse => exact returns rfl ⟨ok,by omega⟩
    case isTrue more =>
    have more : j.val < last.val := more
    have high : last.val ≤ Usize.max := by scalar_tac
    step with candidate_runs h inside low as ⟨o⟩
    refine via (fun z : alloc.vec.Vec graph.Member => (∀ m ∈ z.val, m.val < g.members.val.length) ∧
      z.val.length ≤ v.val.length + 1) ?_ (fun z good => ?_)
    · cases o with
      | none => ends ⟨ok,Nat.le_succ _⟩
      | some body =>
        step with exported_runs q h as ⟨m,stored⟩
        cases m with
        | none => ends ⟨ok,Nat.le_succ _⟩
        | some m =>
          obtain ⟨u,push,eq⟩ := RustM2.push v m (by omega)
          refine returns push ⟨?_,by simp [eq]⟩
          simp only [eq,List.mem_append,List.mem_singleton]
          rintro y (hit|rfl)
          · exact ok y hit
          · exact stored _ rfl
    · step with SourceScheduledSettlement.add_runs as ⟨u,eq⟩
      have next := one_more j
      rw [← eq] at next
      exact ih u z (by omega) (by omega) (by omega) good.1

theorem found_runs (q : Ground g s d) (h : Held g f) (inside : i.val < g.bodies.val.length)
    (low : key.val < g.names.words.val.length) (owed : Owed g a n c k) (tight : a < Usize.max) :
    «structure».opens.Facts.offered f g s i key c ⦃ o z => Offer g a n k c o z ⦄ := by
  unfold «structure».opens.Facts.offered
  step with breadth_runs h inside low as ⟨last⟩
  step with SourceScheduledSettlement.add_runs as ⟨u,eq⟩
  have next := one_more last
  rw [← eq] at next
  step with reserve_runs owed tight u as ⟨yes,z,kept,grow,paid⟩
  split
  · next yes =>
    obtain ⟨paid,sum,top⟩ := paid yes
    step with found_loop q h inside low last last.val 0#usize (alloc.vec.Vec.new graph.Member)
      (by simp) (by simp) (by simp) (by simp) as ⟨v,ok,size⟩
    exact Offer.granted kept grow ok (paid.fewer (by omega)) (by omega) top
  · ends Offer.denied kept grow

private theorem ids_loop (q : Ground g s d) (h : Held g f) : ∀ (xs : List graph.Instance)
    (it : Iter graph.Instance) (v : alloc.vec.Vec graph.Member), Rest it xs →
    v.val.length + xs.length ≤ Usize.max → (∀ m ∈ v.val, m.val < g.members.val.length) →
    «structure».agreement.Set.offered_loop1 it g s f.prelude f.summaries f.references f.settled
      f.candidates f.absent f.branch_names f.recovered f.offered f.offers f.spreads key v ⦃ z =>
      (∀ m ∈ z.val, m.val < g.members.val.length) ∧ z.val.length ≤ v.val.length + xs.length ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it v pending _ ok
    rw [«structure».agreement.Set.offered_loop1.eq_def,exhausted pending,bind_ok]
    exact returns rfl ⟨ok,le_rfl⟩
  | cons i xs ih =>
    intro it v pending room ok
    simp only [List.length_cons] at room
    obtain ⟨next,get,later⟩ := RustM2.more pending
    rw [«structure».agreement.Set.offered_loop1.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    refine via _ (exported_runs q h i key) (fun o stored => ?_)
    cases o with
    | none =>
      obtain ⟨u,run,good,size⟩ := finishes (ih next v later (by omega) ok)
      exact returns run ⟨good,by simp only [List.length_cons]; omega⟩
    | some m =>
      obtain ⟨u,push,eq⟩ := RustM2.push v m (by omega)
      simp only [push,bind_ok]
      obtain ⟨u',run,good,size⟩ := finishes (ih next u later
        (by simp only [eq,List.length_append,List.length_singleton]; omega) (by
          simp only [eq,List.mem_append,List.mem_singleton]
          rintro y (hit|rfl)
          · exact ok y hit
          · exact stored _ rfl))
      refine returns run ⟨good,?_⟩
      simp only [eq,List.length_append,List.length_singleton] at size
      simp only [List.length_cons]
      omega

private theorem words_loop (q : Ground g s d) (h : Held g f) {t : scope.Index Unit}
    (keys : Aligned t) : ∀ (xs : List graph.Instance)
    (it : Iter graph.Instance) (v : alloc.vec.Vec graph.Member), Rest it xs →
    v.val.length + xs.length ≤ Usize.max → (∀ m ∈ v.val, m.val < g.members.val.length) →
    «structure».agreement.Set.offered_loop0 it t g s f.prelude f.summaries f.references f.settled
      f.candidates f.absent f.branch_names f.recovered f.offered f.offers f.spreads key v ⦃ z =>
      (∀ m ∈ z.val, m.val < g.members.val.length) ∧ z.val.length ≤ v.val.length + xs.length ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it v pending _ ok
    rw [«structure».agreement.Set.offered_loop0.eq_def,exhausted pending,bind_ok]
    exact returns rfl ⟨ok,le_rfl⟩
  | cons i xs ih =>
    intro it v pending room ok
    simp only [List.length_cons] at room
    obtain ⟨next,get,later⟩ := RustM2.more pending
    have skip : ∀ {m}, m = «structure».agreement.Set.offered_loop0 next t g s f.prelude f.summaries
        f.references f.settled f.candidates f.absent f.branch_names f.recovered f.offered f.offers
        f.spreads key v → m ⦃ z => (∀ m ∈ z.val, m.val < g.members.val.length) ∧
          z.val.length ≤ v.val.length + (i :: xs).length ⦄ := by
      rintro _ rfl
      obtain ⟨u,run,good,size⟩ := finishes (ih next v later (by omega) ok)
      exact returns run ⟨good,by simp only [List.length_cons]; omega⟩
    rw [«structure».agreement.Set.offered_loop0.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    refine via _ (index_runs keys i 0#usize) (fun o _ => ?_)
    split
    case isFalse => exact skip rfl
    refine via _ (exported_runs q h i key) (fun o stored => ?_)
    cases o with
    | none => exact skip rfl
    | some m =>
      obtain ⟨u,push,eq⟩ := RustM2.push v m (by omega)
      simp only [push,bind_ok]
      obtain ⟨u',run,good,size⟩ := finishes (ih next u later
        (by simp only [eq,List.length_append,List.length_singleton]; omega) (by
          simp only [eq,List.mem_append,List.mem_singleton]
          rintro y (hit|rfl)
          · exact ok y hit
          · exact stored _ rfl))
      refine returns run ⟨good,?_⟩
      simp only [eq,List.length_append,List.length_singleton] at size
      simp only [List.length_cons]
      omega

theorem listed_runs (q : Ground g s d) (h : Held g f) {y : «structure».agreement.Set}
    (fits : Fits b y) (low : key.val < g.names.words.val.length) (owed : Owed g a n c k)
    (tight : a < Usize.max) :
    «structure».agreement.Set.offered y g s f key c ⦃ o z => Offer g a n k c o z ⦄ := by
  unfold «structure».agreement.Set.offered
  step with declaring_runs h low as ⟨v⟩
  have high : v.val.length ≤ Usize.max := v.property
  have wide : y.ids.val.length ≤ Usize.max := y.ids.property
  split
  · step with SourceScheduledSettlement.add_runs as ⟨u,eq⟩
    have next := one_more (Slice.len v)
    rw [← eq] at next
    have len : (Slice.len v).val = v.val.length := Slice.len_val v
    step with reserve_runs owed tight u as ⟨yes,z,kept,grow,paid⟩
    split
    · next yes =>
      obtain ⟨paid,sum,top⟩ := paid yes
      have start : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter v =
          .ok ⟨v,0⟩ := rfl
      rw [start,bind_ok]
      step with words_loop q h fits.keys v.val _ (alloc.vec.Vec.new graph.Member) (rest_start v)
        (by simp) (by simp) as ⟨w,ok,size⟩
      have size : w.val.length ≤ v.val.length := by simpa using size
      exact Offer.granted kept grow ok (paid.fewer (by omega)) (by omega) top
    · ends Offer.denied kept grow
  · step with SourceScheduledSettlement.add_runs as ⟨u,eq⟩
    have next := one_more (alloc.vec.Vec.len y.ids)
    rw [← eq] at next
    have len : (alloc.vec.Vec.len y.ids).val = y.ids.val.length := alloc.vec.Vec.len_val y.ids
    step with reserve_runs owed tight u as ⟨yes,z,kept,grow,paid⟩
    split
    · next yes =>
      obtain ⟨paid,sum,top⟩ := paid yes
      step with iter_runs as ⟨it,rest⟩
      step with ids_loop q h y.ids.val it (alloc.vec.Vec.new graph.Member) rest
        (by simp) (by simp) as ⟨w,ok,size⟩
      have size : w.val.length ≤ y.ids.val.length := by simpa using size
      exact Offer.granted kept grow ok (paid.fewer (by omega)) (by omega) top
    · ends Offer.denied kept grow

theorem offered_runs (q : Ground g s d) (h : Held g f) (cover : Covers b x)
    (inside : i.val < g.bodies.val.length) (low : key.val < g.names.words.val.length)
    (owed : Owed g a n c k) (tight : a < Usize.max) :
    «structure».agreement.Cover.offered x g s f i key c ⦃ o z => Offer g a n k c o z ⦄ := by
  unfold «structure».agreement.Cover.offered
  step with seat_runs q cover inside as ⟨o,ok⟩
  cases o with
  | none => exact found_runs q h inside low owed tight
  | some v => exact listed_runs q h (ok v rfl).2.2 low owed tight

/-- The nearest binding of a name brings at most one body. -/
theorem named_runs (q : Ground g s d) (few : g.bodies.val.length < Usize.max)
    (inside : i.val < g.bodies.val.length) (key : graph.Name)
    (path : «structure».agreement.Path) : «structure».agreement.binding g s i key path ⦃ z =>
      Fits g.bodies.val.length z ∧ z.ids.val.length ≤ 1 ⦄ := by
  unfold «structure».agreement.binding
  step with empty_runs g.bodies.val.length as ⟨y,fits,none_⟩
  refine via (fun _ : scope.Chain => True) ?_ (fun chain _ => ?_)
  · cases path <;> ends trivial
  unfold scope.Scopes.select
  step with select_runs q (q.climb i inside) as ⟨o,ok⟩
  cases o with
  | none => ends ⟨fits,by simp [none_]⟩
  | some o =>
    cases o with
    | Parameter _ _ => ends ⟨fits.same rfl rfl,by simp [none_]⟩
    | Property _ m =>
      step with property_runs q ok as ⟨p,low⟩
      step with join_runs fits few low as ⟨z,good,size⟩
      exact ⟨good,by simpa [none_] using size⟩

private theorem uncertain_loop (q : Ground g s d) (h : Held g f)
    (few : g.bodies.val.length < Usize.max) (cover : Covers g.bodies.val.length x)
    (low : key.val < g.names.words.val.length) (tight : a < Usize.max) {j : Nat}
    {o : Option graph.Instance} (up : Climb s j o) : ∀ (n : Nat) (c : Changes)
    (r : «structure».agreement.Set), Owed g a n c (r.ids.val.length + k) →
    Fits g.bodies.val.length r → a + (n + j) ≤ Usize.max →
    «structure».agreement.Cover.uncertain_loop o x g s f i key c r ⦃ z w =>
      Fits g.bodies.val.length z ∧ Owed g a (n+j) w (z.ids.val.length + k) ⦄ := by
  induction up with
  | top =>
    intro n c r owed fits _
    rw [«structure».agreement.Cover.uncertain_loop.eq_def]
    exact returns rfl ⟨fits,owed.wider (Nat.le_add_right ..)⟩
  | @up j e l read rest ih =>
    intro n c r owed fits room
    have inside : e.val < g.bodies.val.length :=
      q.levels ▸ (List.getElem?_eq_some_iff.mp read).choose
    have parent := (SourceScheduledTables.level_iff (s := s) (i := e) l).mpr read
    rw [«structure».agreement.Cover.uncertain_loop.eq_def]
    refine via (fun p : «structure».Facts × graph.Name × «structure».agreement.Set =>
      p.1 = f ∧ p.2.1 = key ∧ p.2.2.ids = r.ids ∧ p.2.2.seen = r.seen) ?_ ?_
    · split
      · refine via _ (index_runs h.candidates e key) (fun o _ => ?_)
        dsimp only
        refine via (fun y : «structure».agreement.Set => y.ids = r.ids ∧ y.seen = r.seen) ?_
          (fun y same => ?_)
        · split
          · refine via (fun _ : Bool => True) ?_ (fun _ _ => ?_)
            · unfold scope.Scopes.impl.excluded
              exact via _ (index_runs q.excluded e key) (fun _ _ => returns rfl trivial)
            · split
              · ends ⟨rfl,rfl⟩
              · step with runtime_runs as ⟨_,y,ids,seen⟩
                exact ⟨ids,seen⟩
          · ends ⟨rfl,rfl⟩
        · ends ⟨rfl,rfl,same⟩
      · ends ⟨rfl,rfl,rfl,rfl⟩
    · rintro ⟨_,_,y⟩ ⟨rfl,rfl,ids,seen⟩
      simp only [uncurry_apply_pair]
      have good := fits.same ids seen
      have held : Owed g a (n+1) c (y.ids.val.length + k + 1) := by
        rw [ids]
        exact owed.free 1
      step with hold_runs held (by omega) inside as ⟨u,wait,_⟩
      step with offered_runs q h cover inside low wait tight as ⟨o,w,offer⟩
      obtain ⟨kept,_,paid⟩ := offer
      refine via (fun z : «structure».agreement.Set => Fits g.bodies.val.length z ∧
        Owed g a (n+1) w (z.ids.val.length + k)) ?_ (fun z next => ?_)
      · cases o with
        | none => ends ⟨good,kept⟩
        | some v =>
          obtain ⟨stored,paid,_⟩ := paid v rfl
          step with provided_runs q few good (alloc.vec.Vec.deref v)
            (by simpa only [deref_val] using stored) as ⟨z,fine,size⟩
          rw [deref_val] at size
          exact ⟨fine,paid.fewer (by omega)⟩
      · rw [parent,bind_ok]
        obtain ⟨⟨z',w'⟩,run,fine,last⟩ := finishes (ih (n+1) w z next.2 next.1 (by omega))
        exact returns run ⟨fine,last.wider (by omega)⟩

theorem uncertain_runs (q : Ground g s d) (h : Held g f)
    (few : g.bodies.val.length < Usize.max) (cover : Covers g.bodies.val.length x)
    (inside : i.val < g.bodies.val.length) (low : key.val < g.names.words.val.length)
    (tight : a < Usize.max) (owed : Owed g a n c k) (room : a + (n + (d+1)) ≤ Usize.max) :
    «structure».agreement.Cover.uncertain x g s f i key c ⦃ z w =>
      Fits g.bodies.val.length z ∧ Owed g a (n+(d+1)) w (z.ids.val.length + k) ⦄ := by
  unfold «structure».agreement.Cover.uncertain
  step with named_runs q few inside key as ⟨r,fits,size⟩
  have done : Fits g.bodies.val.length r ∧ Owed g a (n+(d+1)) c (r.ids.val.length + k) :=
    ⟨fits,((owed.free 1).fewer (by omega)).wider (by omega)⟩
  have flag : alloc.vec.Vec.is_empty r.ids = .ok (decide (r.ids.val.length = 0)) := by
    simp [alloc.vec.Vec.is_empty]
  rw [flag,bind_ok]
  split
  · next none_ =>
    have none_ : r.ids.val.length = 0 := of_decide_eq_true none_
    split
    · ends done
    · obtain ⟨⟨z,w⟩,run,fine,last⟩ := finishes (uncertain_loop (i := i) (k := k) q h few cover low
        tight (q.climb i inside) n c r (by rw [none_]; exact owed.fewer (by omega)) fits (by omega))
      exact returns run ⟨fine,last.wider (by omega)⟩
  · ends done

end RustM4.Configured.SourceReachedSettlement.Agreed
