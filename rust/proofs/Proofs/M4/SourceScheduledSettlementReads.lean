import Proofs.M4.SourceScheduledSettlementNames

/-! Resolve every occurrence of one level, then project the receivers of
its expressions. One occurrence costs at most two waits more than the
number of levels above it. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
  {c : «structure».solve.Changes} {past : Nat × Nat} {d k cap top : Nat}

/-- Facts and changes after a pass that leaves `k` in reserve. -/
def Kept (g : graph.Graph) (past : Nat × Nat) (cap top k : Nat) (f : «structure».Facts)
    (c : «structure».solve.Changes) : Prop := Held g f ∧ Fuel g past cap top f c k

theorem Kept.weaken {j : Nat} (h : Kept g past cap top k f c) (le : j ≤ k) : Kept g past cap top j f c :=
  ⟨h.1,h.2.weaken le⟩

private theorem saturated (n : Usize) :
    (core.num.Usize.saturating_add n 1#usize).val = min Usize.max (n.val+1) := by
  have one : (1#usize : Usize).val = 1 := rfl
  rcases Nat.lt_or_ge Usize.max (n.val+1) with over | room
  · simp only [core.num.Usize.saturating_add,UScalar.saturating_add,UScalar.val,UScalar.max,
      BitVec.toNat_ofNat]
    simp only [Usize.max,Usize.numBits,UScalar.val] at over ⊢
    have one : (1#usize : Usize).bv.toNat = 1 := one
    rw [one,min_eq_left (by omega),Nat.mod_eq_of_lt (by omega)]
  · rw [RustM3.add_val _ _ (by omega),one,min_eq_right room]

private theorem keep_loop {b : Nat} (c : «structure».solve.Changes)
    (stored : ∀ a ∈ c.answers.val, Lent g a.found) : ∀ r (i : Usize) (e : Usize)
    (f : «structure».Facts), Held g f → c.answers.val.length ≤ i.val + r →
    f.offers.answers.entries.val.length + (c.answers.val.length - i.val) + k ≤ Usize.max →
    f.offers.answers.entries.val.length ≤ b + e.val →
    ∃ u e' j, «structure».opens.Facts.keep_loop f {c with kept := e} i =
      .ok (u,c.changed,c.dependencies,c.reads,c.allowance,c.answers,e',j) ∧ Held g u ∧
      u.offers.answers.entries.val.length + k ≤ Usize.max ∧
      u.offers.provided = f.offers.provided ∧ (j = 0#usize → c.answers.val.length = 0) ∧
      u.offers.answers.entries.val.length ≤ b + e'.val ∧ e.val ≤ e'.val := by
  intro r
  induction r with
  | zero =>
    intro i e f h done room few
    refine ⟨f,e,i,?_,h,by omega,rfl,?_,few,le_rfl⟩
    · rw [«structure».opens.Facts.keep_loop.eq_def]
      simp only [fetch,deref_val,bind_ok,List.getElem?_eq_none (by omega : c.answers.val.length ≤ i.val)]
    · rintro rfl
      have : (0#usize : Usize).val = 0 := rfl
      omega
  | succ r ih =>
    intro i e f h left room few
    rcases Nat.lt_or_ge i.val c.answers.val.length with low | high
    · have read := List.getElem?_eq_getElem low
      obtain ⟨fresh,u,run,ok,_,change⟩ := Ownership.insert h.answers (c.answers.val[i.val]).level
        (c.answers.val[i.val]).name (c.answers.val[i.val]).found (by omega)
      have next : (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := by
        rw [RustM3.add_val _ _ (by
          have := c.answers.property
          have : (1#usize : Usize).val = 1 := rfl
          omega)]
        rfl
      have size : u.entries.val.length ≤ f.offers.answers.entries.val.length + 1 := by
        cases fresh <;> simp_all
      have held : Held g {f with offers := {f.offers with answers := u}} := by
        refine {h with answers := ok, answered := ?_}
        intro x hit
        cases fresh with
        | false =>
          simp only [Bool.false_eq_true,↓reduceIte] at change
          subst u
          exact h.answered x hit
        | true =>
          simp only [↓reduceIte] at change
          rw [show ({f with offers := {f.offers with answers := u}} : «structure».Facts).offers.answers = u
            from rfl,change.1,List.mem_append,List.mem_singleton] at hit
          rcases hit with old | rfl
          · exact h.answered x old
          · exact stored _ (List.getElem_mem low)
      have count : u.entries.val.length ≤
          b + (if fresh then core.num.Usize.saturating_add e 1#usize else e).val ∧
          e.val ≤ (if fresh then core.num.Usize.saturating_add e 1#usize else e).val := by
        have full : u.entries.val.length ≤ Usize.max := u.entries.property
        have high : e.val ≤ Usize.max := by scalar_tac
        cases fresh with
        | false =>
          simp only [Bool.false_eq_true,↓reduceIte] at change ⊢
          rw [change]
          exact ⟨few,le_rfl⟩
        | true =>
          simp only [↓reduceIte]
          rw [saturated]
          rcases min_choice Usize.max (e.val+1) with same | same <;> rw [same] <;>
            constructor <;> omega
      obtain ⟨z,e',j,rest,good,fits,wide,zero,still,more⟩ := ih (core.num.Usize.saturating_add i 1#usize)
        (if fresh then core.num.Usize.saturating_add e 1#usize else e) _ held (by omega)
        (by change u.entries.val.length + _ + k ≤ _; omega) count.1
      refine ⟨z,e',j,?_,good,fits,wide,zero,still,count.2.trans more⟩
      rw [«structure».opens.Facts.keep_loop.eq_def]
      simp only [fetch,deref_val,bind_ok,read,run,lift]
      cases fresh <;> simpa using rest
    · refine ⟨f,e,i,?_,h,by omega,rfl,?_,few,le_rfl⟩
      · rw [«structure».opens.Facts.keep_loop.eq_def]
        simp only [fetch,deref_val,bind_ok,List.getElem?_eq_none high]
      · rintro rfl
        have : (0#usize : Usize).val = 0 := rfl
        omega

/-- Kept answers move to the shared table and leave the change record. -/
theorem keep_runs (h : Held g f) (fuel : Fuel g past cap top f c k) :
    «structure».opens.Facts.keep f c ⦃ u z => Kept g past cap top k u z ∧ z.answers.val.length = 0 ⦄ := by
  obtain ⟨u,e,j,run,held,room,wide,zero,still,more⟩ := keep_loop (g := g) (k := k) c fuel.found
    c.answers.val.length 0#usize c.kept f h (by omega)
    (by have : (0#usize : Usize).val = 0 := rfl; have := fuel.saved; omega) fuel.account
  have grown := fuel.grown.trans more
  have go : «structure».opens.Facts.keep_loop f c 0#usize =
      .ok (u,c.changed,c.dependencies,c.reads,c.allowance,c.answers,e,j) := run
  have left : k ≤ cap := (Nat.le_add_left ..).trans fuel.carried
  unfold «structure».opens.Facts.keep
  rw [go,bind_ok]
  simp only [uncurry_apply_pair]
  split
  · ends ⟨⟨held,fuel.waits,fuel.low,by simpa using room,by simpa using left,
      by simp,by rw [wide]; exact fuel.offered,still,grown⟩,by simp⟩
  · next same =>
    have none := zero (by
      have : j.val = 0 := by simpa using same
      scalar_tac)
    ends ⟨⟨held,fuel.waits,fuel.low,by simp only [none]; omega,fuel.carried,fuel.found,
      by rw [wide]; exact fuel.offered,still,grown⟩,none⟩

/-- A stored binding shows the surface of its body. -/
theorem binding_seen (q : Ground g s d) (h : Held g f) {r : «structure».Resolution}
    (ok : Selected g r) (fuel : Fuel g past cap top f c (k+1)) :
    «structure».queries.receiver_of_binding g f r c ⦃ v z => Spaced g v ∧ Fuel g past cap top f z k ⦄ := by
  have all := fuel.weaken (Nat.le_succ k)
  unfold «structure».queries.receiver_of_binding
  cases r
  case Direct m =>
    step with property_runs q ok as ⟨p,low⟩
    step with summary_runs h low as ⟨x,_,good⟩
    exact observe_runs fuel low good.surface
  case Opened i m =>
    step with property_runs q ok as ⟨p,low⟩
    step with summary_runs h low as ⟨x,_,good⟩
    exact observe_runs fuel low good.surface
  all_goals ends ⟨trivial,all⟩

theorem navigated_runs (q : Ground g s d) (h : Held g f) {r : «structure».Route}
    (ok : Routed g r) (fuel : Fuel g past cap top f c (k+1)) :
    «structure».queries.Facts.navigated f g r c ⦃ v z => Spaced g v ∧ Fuel g past cap top f z k ⦄ := by
  have all := fuel.weaken (Nat.le_succ k)
  unfold «structure».queries.Facts.navigated
  cases r
  case Declared m =>
    step with property_runs q ok as ⟨p,low⟩
    step with summary_runs h low as ⟨x,_,good⟩
    exact observe_runs fuel low good.surface
  case Intrinsic m i => cases m <;> ends ⟨trivial,all⟩
  case Extension m => cases m <;> ends ⟨trivial,all⟩
  all_goals ends ⟨trivial,all⟩

theorem missed_runs (f : «structure».Facts) (n : graph.Name) (m : «structure».Miss) :
    «structure».queries.Facts.miss_route f n m ⦃ r => Routed g r ⦄ := by
  unfold «structure».queries.Facts.miss_route «structure».Facts.intrinsic
  refine via (fun _ => True) ?_ (fun o _ => ?_)
  · dsimp only
    repeat' first | ends trivial | split
  · cases o <;> ends trivial

theorem dot_runs (q : Ground g s d) (h : Held g f) (v : «structure».Namespace) (n : graph.Name) :
    «structure».queries.Facts.dot f s v n ⦃ r => Routed g r ⦄ := by
  unfold «structure».queries.Facts.dot
  cases v
  case Known i =>
    step with member_runs q as ⟨o,low⟩
    cases o with
    | some m => ends (low m rfl)
    | none =>
      unfold «structure».Facts.branch_member
      step with index_runs h.branches as ⟨e⟩
      cases e with
      | some _ => ends trivial
      | none =>
        simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte]
        exact missed_runs f n .Always
  case Runtime => exact missed_runs f n .May
  case Value => exact missed_runs f n .Always
  all_goals ends trivial

theorem member_of (r : «structure».Resolution) (ok : Selected g r) :
    «structure».Resolution.member r ⦃ o => ∀ m, o = some m → m.val < g.members.val.length ⦄ := by
  unfold «structure».Resolution.member
  cases r
  case Direct m => ends (by rintro x ⟨⟩; exact ok)
  case Opened i m => ends (by rintro x ⟨⟩; exact ok)
  all_goals ends (by simp)

theorem path_runs (q : Ground g s d) (h : Held g f) {n : graph.Node} (at_ : Written g n) :
    «structure».queries.Facts.written_path f g s n ⦃ o => Within g o ⦄ := by
  unfold «structure».queries.Facts.written_path
  step with expr_runs at_ as ⟨e,_,sound⟩
  cases t : e.term <;> rw [t] at sound <;> try ends trivial
  case Read k =>
    step with reference_runs h at_ as ⟨r,_,good⟩
    step with member_of _ good.resolution as ⟨o,low⟩
    cases o with
    | none => ends trivial
    | some m =>
      step with property_runs q (low m rfl) as ⟨p,inside⟩
      ends inside
  case Grace m a b =>
    step with reference_runs h sound as ⟨r,_,good⟩
    ends good.written
  case Block i => ends sound
  case Dot m k x o e =>
    cases o with
    | some _ => ends trivial
    | none =>
      step with reference_runs h sound.1 as ⟨r,_,good⟩
      cases w : r.written with
      | none => ends trivial
      | some i =>
        step with member_runs q as ⟨o,low⟩
        cases o with
        | none => ends trivial
        | some m =>
          step with property_runs q (low m rfl) as ⟨p,inside⟩
          ends inside

/-- One expression stores its route, its receiver and its written path. -/
theorem expression_runs (q : Ground g s d) (h : Held g f) {n : graph.Node} (at_ : Written g n)
    (fuel : Fuel g past cap top f c (k+1)) :
    «structure».queries.Facts.expression f g s n c ⦃ u z => Kept g past cap top k u z ⦄ := by
  have all := fuel.weaken (Nat.le_succ k)
  unfold «structure».queries.Facts.expression
  step with expr_runs at_ as ⟨e,_,sound⟩
  refine via (fun r => Kept g past cap top k r.1 r.2.1 ∧ Spaced g r.2.2) ?_ ?_
  · cases t : e.term <;> rw [t] at sound <;> try ends ⟨⟨h,all⟩,trivial⟩
    case Read k =>
      step with reference_runs h at_ as ⟨r,_,good⟩
      step with binding_seen q h good.resolution fuel as ⟨v,z,ok,left⟩
      ends ⟨⟨h,left⟩,ok⟩
    case Grace m a b =>
      step with reference_runs h sound as ⟨r,_,good⟩
      ends ⟨⟨h,all⟩,good.receiver⟩
    case Block i => ends ⟨⟨h,all⟩,sound⟩
    case Dot m k x o e =>
      step with reference_runs h sound.1 as ⟨r,_,good⟩
      step with dot_runs q h as ⟨via_,routed⟩
      step with at_runs h at_ as ⟨y,back,_,ref,put⟩
      obtain ⟨held,same⟩ := put {y with route := via_} {ref with route := routed}
      cases o with
      | some _ => ends ⟨⟨held,all.move same⟩,trivial⟩
      | none =>
        simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte]
        step with navigated_runs q held routed (fuel.move same) as ⟨v,z,ok,left⟩
        ends ⟨⟨held,left⟩,ok⟩
  · rintro ⟨u,z,v⟩ ⟨⟨held,left⟩,ok⟩
    dsimp only at held left ok ⊢
    step with at_runs held at_ as ⟨y,back,_,ref,put⟩
    obtain ⟨one,same⟩ := put {y with receiver := v} {ref with receiver := ok}
    step with path_runs q one at_ as ⟨o,low⟩
    step with at_runs one at_ as ⟨y',back',_,ref',put'⟩
    obtain ⟨two,last⟩ := put' {y' with written := o} {ref' with written := low}
    ends ⟨two,left.move (last.trans same)⟩

end RustM4.Configured.SourceScheduledSettlement
