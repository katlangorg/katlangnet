import Proofs.M4.SourceAnsweringRefine
import Proofs.M4.SourceAnsweringWork

/-! A cover that closes with a clean meter is closed. Every body either waits
in the queue, or its sets hold what it finds, and it reads each body that the
last refinement asked. In the end nobody waits. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».agreement
open katlang_kernel.«structure».solve (Changes Queue)

variable {g : graph.Graph} {s : scope.Scopes} {f : Facts} {cover next : Cover}
  {i b : graph.Instance} {c d : Changes} {q w : Queue} {m u : budget.Meter}

private theorem at_iff {alt : Alternatives} : Cover.at cover s b = .ok (some alt) ↔
    ∃ k, scope.Scopes.place s b = .ok (some k) ∧ cover.levels.val[k.val]? = some alt := by
  unfold Cover.at
  constructor
  · intro run
    obtain ⟨o,seat,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run
    | some k => exact ⟨k,seat,item_read run⟩
  · rintro ⟨k,seat,read⟩
    rw [seat,bind_ok]
    simp [fetch,read]

/-- The charge for a round was granted, so the round stayed within its allowance. -/
private theorem paid {n : Usize} (left : budget.Meter.unspent m = .ok n) (same : c.allowance = n)
    (run : solve.Changes.certify c m = .ok (true,u)) : Fit c := by
  unfold solve.Changes.certify at run
  obtain ⟨t,add,run⟩ := returned run
  cases Result.ok_injective add
  unfold budget.Meter.spend at run
  obtain ⟨t,sub,run⟩ := returned run
  cases Result.ok_injective sub
  obtain ⟨v,step,run⟩ := returned run
  have last := Result.ok_injective run
  simp only [Prod.mk.injEq] at last
  obtain ⟨flag,rfl⟩ := last
  have least : c.reads.val ≤ (core.num.Usize.saturating_add c.reads 1#usize).val :=
    (reserving (c := c) (k := 1#usize) (by
      rw [solve.Changes.reserve,lift,bind_ok,solve.Changes.within,bind_ok])).1.reads
  unfold budget.Meter.unspent at left
  cases failed : m.failure with
  | some _ =>
    exfalso
    split at step
    · unfold budget.Meter.stop at step
      simp only [failed] at step
      cases Result.ok_injective step
      simp [failed] at flag
    · obtain ⟨t,add,step⟩ := returned step
      cases Result.ok_injective add
      cases at_ : m.cancel_at <;> simp only [at_] at step
      · cases Result.ok_injective step
        simp [failed] at flag
      · split at step
        · unfold budget.Meter.stop at step
          simp only [failed] at step
          cases Result.ok_injective step
          simp at flag
        · cases Result.ok_injective step
          simp [failed] at flag
  | none =>
    simp only [failed] at left
    cases Result.ok_injective left
    split at step
    · unfold budget.Meter.stop at step
      simp only [failed] at step
      cases Result.ok_injective step
      simp at flag
    next small =>
      have small : ¬ (core.num.Usize.saturating_add c.reads 1#usize).val >
        (core.num.Usize.saturating_sub m.max_work m.work).val := small
      unfold Fit
      rw [same]
      omega

private theorem unpaid (run : solve.Changes.certify c m = .ok (false,u)) : u.failure ≠ none := by
  unfold solve.Changes.certify at run
  obtain ⟨_,_,run⟩ := returned run
  unfold budget.Meter.spend at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨v,_,run⟩ := returned run
  have last := Result.ok_injective run
  simp only [Prod.mk.injEq] at last
  obtain ⟨flag,rfl⟩ := last
  intro clean
  simp [clean] at flag

private theorem halted {why : budget.Stop} (run : budget.Meter.stop m why = .ok u) :
    u.failure ≠ none := by
  unfold budget.Meter.stop at run
  dsimp only at run
  split at run <;> cases Result.ok_injective run
  · simp
  next no =>
    intro clean
    simp [clean] at no

/-- The state of a cover between two refinements. -/
private structure Closing (g : graph.Graph) (s : scope.Scopes) (f : Facts) (cover : Cover)
    (q : Queue) : Prop where
  size : cover.levels.val.length = s.order.val.length
  good : ∀ (k : Nat) alt, cover.levels.val[k]? = some alt → Good alt.direct ∧ Good alt.opens
  known : ∀ b k, Known f b k → Dir cover s f b k
  poss : ∀ b k, Dir cover s f b k → Poss f b k
  desk : Desk s q
  queued : Queued s q
  done : ∀ b, Seat s b → Due q b ∨ (∀ t, Target g b t → ∃ r, f.references.val[t.val]? = some r) ∧
    ∃ deps, (∀ x ∈ deps, x ≠ b → Seat s x → Entry q.registered x b ()) ∧
      ∀ alt, Cover.at cover s b = .ok (some alt) → Tight g s f (Dir cover s f) b deps alt

private theorem Closing.seated (h : Closing g s f cover q) (seats : Seats s) (seat : Seat s b) :
    ∃ alt, Cover.at cover s b = .ok (some alt) := by
  obtain ⟨k,at_⟩ := seat
  have low : k.val < cover.levels.val.length := by
    rw [h.size]
    exact (List.getElem?_eq_some_iff.mp (seats b k at_)).1
  exact ⟨_,at_iff.mpr ⟨k,at_,List.getElem?_eq_getElem low⟩⟩

/-- A refinement changes the sets at one seat. -/
private theorem elsewhere {k : Usize} {new : Alternatives} (seats : Seats s)
    (seat : scope.Scopes.place s i = .ok (some k))
    (levels : next.levels = RustM3.write cover.levels k new) (other : b ≠ i) (alt : Alternatives) :
    Cover.at next s b = .ok (some alt) ↔ Cover.at cover s b = .ok (some alt) := by
  rw [at_iff,at_iff]
  refine exists_congr fun j => and_congr_right fun at_ => ?_
  rw [levels,RustM3.write_val,List.getElem?_set_ne]
  intro same
  have one := seats b j at_
  rw [← same,seats i k seat] at one
  exact other (Option.some.inj one).symm

private theorem here_ {k : Usize} {alt new : Alternatives}
    (seat : scope.Scopes.place s i = .ok (some k)) (read : cover.levels.val[k.val]? = some alt)
    (levels : next.levels = RustM3.write cover.levels k new) :
    Cover.at next s i = .ok (some new) := by
  refine at_iff.mpr ⟨k,seat,?_⟩
  rw [levels,RustM3.write_val,List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1]

private theorem dir_here {k : graph.Instance} {alt : Alternatives}
    (at_ : Cover.at cover s b = .ok (some alt)) : Dir cover s f b k ↔ k ∈ alt.direct.ids.val := by
  constructor
  · rintro (⟨alt',other,hit⟩ | ⟨none_,_⟩)
    · cases Result.ok_injective (other.symm.trans at_)
      exact hit
    · exact (none_ alt at_).elim
  · exact fun hit => .inl ⟨alt,at_,hit⟩

private theorem dir_same (same : ∀ alt, Cover.at next s b = .ok (some alt) ↔
    Cover.at cover s b = .ok (some alt)) (k : graph.Instance) :
    Dir next s f b k ↔ Dir cover s f b k := by
  simp only [Dir,same]
  refine or_congr Iff.rfl (and_congr_left fun _ => ?_)
  exact forall_congr' fun alt => not_congr (same alt)

private theorem moved {D E : graph.Instance → graph.Instance → Prop} {deps : List graph.Instance}
    {alt : Alternatives} (h : Tight g s f D b deps alt) (same : ∀ x ∈ deps, ∀ k, E x k → D x k) :
    Tight g s f E b deps alt :=
  ⟨fun F less => h.row F fun x mem k hit => same x mem k (less x mem k hit),
    fun F less => h.targets F fun x mem k hit => same x mem k (less x mem k hit)⟩

private theorem Closing.step {id : graph.Instance} {queue1 queue2 : Queue} {room1 : budget.Meter}
    {grown : Bool} {left : Usize} {m1 : budget.Meter}
    (h : Closing g s f cover q) (seats : Seats s) (aligned : Aligned s.properties)
    (table : Aligned f.offered)
    (sums : ∀ b : graph.Instance, Seat s b → ∃ a, f.summaries.val[b.val]? = some a)
    (bare : ∀ (b : graph.Instance) a, f.summaries.val[b.val]? = some a → a.direct = .Pending →
      a.transparent = true ∧ a.has_input = false)
    (pop : Queue.next q s = .ok (some id,queue1)) (rest : budget.Meter.unspent m = .ok left)
    (begun : solve.Changes.new left = .ok c)
    (run : Cover.refine cover g s f id c = .ok (grown,next,d))
    (paying : solve.Changes.certify d m = .ok (true,m1))
    (subscribed : Queue.subscribe queue1 s id d u = .ok (queue2,room1))
    (clean : room1.failure = none) :
    (grown = false → Closing g s f next queue2) ∧
      ∀ queue3, grown = true → Queue.changed queue2 s id = .ok queue3 →
        Closing g s f next queue3 := by
  obtain ⟨desk1,left1,keys1,_⟩ := (h.desk.next pop).2 id rfl
  obtain ⟨queued1,seat⟩ := h.queued.next pop
  have seat := seat id rfl
  obtain ⟨desk2,due2,keys2,own2⟩ := desk1.subscribe seats subscribed clean
  have queued2 := queued1.subscribe subscribed
  obtain ⟨alt,at_⟩ := h.seated seats seat
  obtain ⟨k,place,read⟩ := at_iff.mp at_
  obtain ⟨onward,refs,new,levels,good1,good2,more,same,stays,tight⟩ :=
    refined aligned table (bare id) place read (h.good _ _ read) run
  have fit : Fit d := by
    refine paid rest ?_ paying
    rw [solve.Changes.new] at begun
    cases Result.ok_injective begun
    exact onward.allowance
  have tight := tight fit
  have here := here_ place read levels
  have far : ∀ b, b ≠ id → ∀ alt, Cover.at next s b = .ok (some alt) ↔
      Cover.at cover s b = .ok (some alt) := fun b other => elsewhere seats place levels other
  have size : next.levels.val.length = s.order.val.length := by
    rw [levels,RustM3.write_val,List.length_set]
    exact h.size
  have good : ∀ (j : Nat) alt, next.levels.val[j]? = some alt →
      Good alt.direct ∧ Good alt.opens := by
    intro j alt' hit
    rw [levels,RustM3.write_val,List.getElem?_set] at hit
    split at hit
    · split at hit
      · cases Option.some.inj hit
        exact ⟨good1,good2⟩
      · cases hit
    · exact h.good j alt' hit
  have known : ∀ b k, Known f b k → Dir next s f b k := by
    intro b k hit
    have one := h.known b k hit
    by_cases eq : b = id
    · subst eq
      exact (dir_here here).mpr (more k ((dir_here at_).mp one))
    · exact (dir_same (far b eq) k).mpr one
  have poss : ∀ b k, Dir next s f b k → Poss f b k := by
    intro b k hit
    by_cases eq : b = id
    · subst eq
      obtain ⟨a,sum⟩ := sums b seat
      by_cases pending : a.direct = .Pending
      · exact ⟨a,sum,.inr pending⟩
      · exact h.poss b k ((dir_here at_).mpr (stays a sum pending k ((dir_here here).mp hit)))
    · exact h.poss b k ((dir_same (far b eq) k).mp hit)
  have old : ∀ b, Seat s b → b ≠ id → ∀ w : Queue,
      (∀ b, Due queue2 b → Due w b) → (∀ a b, Entry queue2.registered a b () →
        Entry w.registered a b ()) → (grown = true → ∀ b, Entry queue2.registered id b () →
        Seat s b → Due w b) →
      Due w b ∨ (∀ t, Target g b t → ∃ r, f.references.val[t.val]? = some r) ∧
      ∃ deps, (∀ x ∈ deps, x ≠ b → Seat s x → Entry w.registered x b ()) ∧
        ∀ alt, Cover.at next s b = .ok (some alt) → Tight g s f (Dir next s f) b deps alt := by
    intro b sb other w due keys woken
    rcases h.done b sb with hit | ⟨read,deps,listed,all⟩
    · exact .inl (due b (due2 b ((left1 b hit).resolve_left other)))
    have listed : ∀ x ∈ deps, x ≠ b → Seat s x → Entry queue2.registered x b () :=
      fun x mem ne sx => keys2 x b (keys1 ▸ listed x mem ne sx)
    have rest : (∀ x ∈ deps, ∀ k, Dir next s f x k → Dir cover s f x k) →
        ∀ alt, Cover.at next s b = .ok (some alt) → Tight g s f (Dir next s f) b deps alt :=
      fun less alt hit => moved (all alt ((far b other alt).mp hit)) less
    cases size_ : grown with
    | false =>
      refine .inr ⟨read,deps,fun x mem ne sx => keys x b (listed x mem ne sx),rest ?_⟩
      intro x _ k hit
      by_cases eq : x = id
      · rw [eq] at hit ⊢
        rw [dir_here here,same size_] at hit
        exact (dir_here at_).mpr hit
      · exact (dir_same (far x eq) k).mp hit
    | true =>
      by_cases mem : id ∈ deps
      · exact .inl (woken size_ b (listed id mem other.symm seat) sb)
      · refine .inr ⟨read,deps,fun x mem ne sx => keys x b (listed x mem ne sx),rest ?_⟩
        intro x hit' k hit
        exact (dir_same (far x fun eq => mem (eq ▸ hit')) k).mp hit
  constructor
  · intro still
    refine ⟨size,good,known,poss,desk2,queued2,fun b sb => ?_⟩
    by_cases eq : b = id
    · subst eq
      refine .inr ⟨refs,d.dependencies.val,own2,fun alt' hit => ?_⟩
      cases Result.ok_injective (hit.symm.trans here)
      refine moved tight fun x _ k hit => ?_
      by_cases eq : x = b
      · rw [eq] at hit ⊢
        rw [dir_here here,same still] at hit
        exact (dir_here at_).mpr hit
      · exact (dir_same (far x eq) k).mp hit
    · exact old b sb eq queue2 (fun _ h => h) (fun _ _ h => h)
        (fun yes => nomatch still.symm.trans yes)
  · intro queue3 grew change
    obtain ⟨desk3,mine,due3,woken,keys3,_⟩ := desk2.changed seats change
    refine ⟨size,good,known,poss,desk3,queued2.changed change,fun b sb => ?_⟩
    by_cases eq : b = id
    · subst eq
      exact .inl (mine seat)
    · exact old b sb eq queue3 due3 (fun _ _ h => keys3 ▸ h) (fun _ => woken seat)

private theorem closing (seats : Seats s) (aligned : Aligned s.properties)
    (table : Aligned f.offered)
    (sums : ∀ b : graph.Instance, Seat s b → ∃ a, f.summaries.val[b.val]? = some a)
    (bare : ∀ (b : graph.Instance) a, f.summaries.val[b.val]? = some a → a.direct = .Pending →
      a.transparent = true ∧ a.has_input = false) :
    ∀ cover m q u, Closing g s f cover q →
      Returns (fun p => p.2.failure = none → ∃ q, Closing g s f p.1 q ∧ ∀ b, ¬Due q b)
        (Cover.close_loop s cover g f m q u) := by
  apply Cover.close_loop.fixpoint_induct s g f
    (motive := fun loop => ∀ cover m q u, Closing g s f cover q →
      Returns (fun p => p.2.failure = none → ∃ q, Closing g s f p.1 q ∧ ∀ b, ¬Due q b)
        (loop cover m q u))
  · frame_admissible
  intro loop ih cover m q u h p run
  dsimp only at run
  obtain ⟨⟨o,queue1⟩,pop,run⟩ := returned run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact fun _ => ⟨q,h,(h.desk.next pop).1 rfl⟩
  | some id =>
    obtain ⟨left,rest,run⟩ := returned run
    obtain ⟨c,begun,run⟩ := returned run
    obtain ⟨⟨grown,next,d⟩,refine_,run⟩ := returned run
    obtain ⟨⟨yes,m1⟩,paying,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    next paid_ =>
      rw [paid_] at paying
      obtain ⟨⟨queue2,room1⟩,subscribed,run⟩ := returned run
      simp only [uncurry_apply_pair] at run
      split at run
      · obtain ⟨m2,stop,run⟩ := returned run
        cases Result.ok_injective run
        exact fun clean => (halted stop clean).elim
      next flag =>
        have clean : room1.failure = none := by
          cases eq : room1.failure <;> simp_all
        obtain ⟨one,two⟩ := h.step seats aligned table sums bare pop rest begun refine_ paying
          subscribed clean
        split at run
        next grew =>
          obtain ⟨queue3,change,run⟩ := returned run
          exact ih next m1 queue3 room1 (two queue3 grew change) p run
        next still => exact ih next m1 queue2 room1 (one (by simpa using still)) p run
    next owed =>
      rw [show yes = false by simpa using owed] at paying
      cases Result.ok_injective run
      exact fun clean => (unpaid paying clean).elim

/-- The first sets of a body hold its direct namespace. -/
private def Begins (f : Facts) (b : graph.Instance) (alt : Alternatives) : Prop :=
  ∃ a, f.summaries.val[b.val]? = some a ∧ Good alt.direct ∧ Good alt.opens ∧
    ∀ c, c ∈ alt.direct.ids.val ↔ a.direct = .Known c

private theorem begins : ∀ it (levels : alloc.vec.Vec Alternatives), ∀ xs old, Rest it xs →
    List.Forall₂ (Begins f) old levels.val →
    Returns (fun out => List.Forall₂ (Begins f) (old ++ xs) out.val)
      (Cover.new_loop it f levels) := by
  apply Cover.new_loop.fixpoint_induct f
    (motive := fun loop => ∀ it (levels : alloc.vec.Vec Alternatives), ∀ xs old, Rest it xs →
      List.Forall₂ (Begins f) old levels.val →
      Returns (fun out => List.Forall₂ (Begins f) (old ++ xs) out.val) (loop it levels))
  · frame_admissible
  intro loop ih it levels xs old rest all out run
  dsimp only at run
  obtain ⟨⟨o,j⟩,step,run⟩ := returned run
  rcases next_rest rest step with ⟨none_,eq⟩ | ⟨a,ys,some_,eq,later⟩
  · subst none_ eq
    cases Result.ok_injective run
    simpa using all
  subst some_ eq
  obtain ⟨sum,read,run⟩ := returned run
  obtain ⟨direct,first,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨opens,third,run⟩ := returned run
  obtain ⟨levels1,push,run⟩ := returned run
  have last := ih j levels1 ys (old ++ [a]) later (by
    rw [appended push]
    exact List.rel_append all (.cons ⟨sum,summary_iff.mp read,(good_base first).1,
      (good_empty third).1,(good_base first).2⟩ .nil)) out run
  simpa using last

/-- The facts that a finished cover leaves. -/
structure Shut (g : graph.Graph) (s : scope.Scopes) (f : Facts) (cover : Cover) : Prop where
  seated : ∀ b, Seat s b → ∃ alt, Cover.at cover s b = .ok (some alt)
  known : ∀ b k, Known f b k → Dir cover s f b k
  poss : ∀ b k, Dir cover s f b k → Poss f b k
  rows : ∀ b : graph.Instance, Seat s b → ∀ a r c, f.summaries.val[b.val]? = some a →
    a.direct = .Pending → a.row = some r →
    Reach g (world g s f) true false (Dir cover s f) b r c → Dir cover s f b c
  opens : ∀ b alt, Cover.at cover s b = .ok (some alt) → Good alt.opens ∧
    ∀ t, Target g b t → (∃ r, f.references.val[t.val]? = some r) ∧
      ∀ k, Names g s f (Dir cover s f) b t k → k ∈ alt.opens.ids.val

/-- A cover that closes with a clean meter is closed. -/
theorem closed_cover (seats : Seats s) (aligned : Aligned s.properties)
    (table : Aligned f.offered)
    (bare : ∀ (b : graph.Instance) a, f.summaries.val[b.val]? = some a → a.direct = .Pending →
      a.transparent = true ∧ a.has_input = false)
    (begun : Cover.new s f = .ok cover) (run : Cover.close cover g s f m = .ok (next,u))
    (clean : u.failure = none) : Shut g s f next := by
  have all : List.Forall₂ (Begins f) s.order.val cover.levels.val := by
    unfold Cover.new at begun
    obtain ⟨it,start,begun⟩ := returned begun
    cases Result.ok_injective start
    obtain ⟨levels,loop,begun⟩ := returned begun
    cases Result.ok_injective begun
    have last := begins (f := f) _ _ _ [] (rest_start (alloc.vec.Vec.deref s.order)) .nil
      levels loop
    simpa using last
  have size := all.length_eq
  have each : ∀ b k alt, scope.Scopes.place s b = .ok (some k) →
      cover.levels.val[k.val]? = some alt → Begins f b alt := by
    intro b k alt at_ read
    have here := seats b k at_
    obtain ⟨low,eq⟩ := List.getElem?_eq_some_iff.mp here
    obtain ⟨low',eq'⟩ := List.getElem?_eq_some_iff.mp read
    have last := (List.forall₂_iff_get.mp all).2 k.val low low'
    simp only [List.get_eq_getElem,eq,eq'] at last
    exact last
  have sums : ∀ b : graph.Instance, Seat s b → ∃ a, f.summaries.val[b.val]? = some a := by
    rintro b ⟨k,at_⟩
    have low : k.val < cover.levels.val.length := by
      rw [← size]
      exact (List.getElem?_eq_some_iff.mp (seats b k at_)).1
    obtain ⟨a,sum,_⟩ := each b k _ at_ (List.getElem?_eq_getElem low)
    exact ⟨a,sum⟩
  unfold Cover.close at run
  obtain ⟨q,enqueue,run⟩ := returned run
  obtain ⟨room,_,run⟩ := returned run
  obtain ⟨desk,queued,due⟩ := desk_new seats enqueue
  have first : Closing g s f cover q := by
    refine ⟨size.symm,?_,?_,?_,desk,queued,fun b seat => .inl (due b seat)⟩
    · intro k alt read
      obtain ⟨low',eq'⟩ := List.getElem?_eq_some_iff.mp read
      have low : k < s.order.val.length := by omega
      obtain ⟨_,_,one,two,_⟩ := (List.forall₂_iff_get.mp all).2 k low low'
      simp only [List.get_eq_getElem,eq'] at one two
      exact ⟨one,two⟩
    · intro b k known
      by_cases hit : ∃ alt, Cover.at cover s b = .ok (some alt)
      · obtain ⟨alt,at_⟩ := hit
        obtain ⟨p,seat,read⟩ := at_iff.mp at_
        obtain ⟨a,sum,_,_,same⟩ := each b p alt seat read
        obtain ⟨a',sum',is⟩ := known
        cases Option.some.inj (sum'.symm.trans sum)
        exact .inl ⟨alt,at_,(same k).mpr is⟩
      · exact .inr ⟨fun alt at_ => hit ⟨alt,at_⟩,known⟩
    · rintro b k (⟨alt,at_,hit⟩ | ⟨_,known⟩)
      · obtain ⟨p,seat,read⟩ := at_iff.mp at_
        obtain ⟨a,sum,_,_,same⟩ := each b p alt seat read
        exact ⟨a,sum,.inl ((same k).mp hit)⟩
      · exact known.poss
  obtain ⟨q,last,idle⟩ := closing seats aligned table sums bare _ _ _ _ first _ run clean
  have done : ∀ b, Seat s b → (∀ t, Target g b t → ∃ r, f.references.val[t.val]? = some r) ∧
      ∀ alt, Cover.at next s b = .ok (some alt) → ∃ deps, Tight g s f (Dir next s f) b deps alt :=
    fun b seat => (last.done b seat).elim (fun due => (idle b due).elim)
      fun ⟨refs,deps,_,all⟩ => ⟨refs,fun alt at_ => ⟨deps,all alt at_⟩⟩
  refine ⟨fun b seat => last.seated seats seat,last.known,last.poss,?_,?_⟩
  · intro b seat a r c sum pending row path
    obtain ⟨alt,at_⟩ := last.seated seats seat
    obtain ⟨deps,tight⟩ := (done b seat).2 alt at_
    exact (dir_here at_).mpr (tight.row _ (fun _ _ _ hit => hit) a r sum pending row c path)
  · intro b alt at_
    obtain ⟨k,seat,read⟩ := at_iff.mp at_
    obtain ⟨refs,all⟩ := done b ⟨k,seat⟩
    obtain ⟨deps,tight⟩ := all alt at_
    exact ⟨(last.good _ _ read).2,fun t mem => ⟨refs t mem,
      tight.targets _ (fun _ _ _ hit => hit) t mem⟩⟩

/-- A name that nobody in the cover offers stays excluded. -/
theorem Shut.covered {W : World} {alt : Alternatives} {n : Usize}
    (h : Shut g s f cover) (same : world g s f = W)
    (opened : Opened g s W f) (mem : i ∈ s.order.val)
    (at_ : Cover.at cover s i = .ok (some alt))
    (none_ : ∀ b ∈ alt.opens.ids.val, ∀ m, ¬W.has true b n m) : Covered g s W f i n := by
  subst same
  refine ⟨Dir cover s f,fun b c known => .inl (h.known b c known),
    fun b seat a r c sum pending row path => h.rows b seat a r c sum pending row path,?_⟩
  intro t k target path
  apply none_
  obtain ⟨⟨r,read⟩,all⟩ := (h.opens i alt at_).2 t target
  refine all k ⟨r,read,?_⟩
  by_cases pending : r.open = .Pending
  · exact .inr ⟨pending,path.more (fun _ => rfl) fun _ _ hit => hit⟩
  · exact .inl (opened i mem t target r read pending k (path.more id h.poss))

end RustM4.Configured.SourceAnswering
